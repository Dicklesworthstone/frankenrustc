//! Compares types without regions to patterns: to the headers of `impl`s, and to types that the program wrote down.
//!
//! Type checking has found that every clause holds that is asked about here, if regions do not count. So it is enough to
//! find the one bound or `impl` that fits. In frc, type checking remembers which one it chose.
//!
//! Bounds of the item come first, then those of associated types, then `impl`s. That is the order in
//! `rustc_next_trait_solver/src/solve/trait_goals.rs` and `rustc_next_trait_solver/src/solve/assembly/mod.rs` at 6f5af70d5
//! (MIT or Apache-2.0).

use std::ops::ControlFlow;
use std::rc::Rc;

use frc_custody::body::{Plan, STATIC, Slot};
use rustc_attr_ir::lang_items::LangItem;
use rustc_hir::def_id::DefId;
use rustc_middle::ty::fast_reject::{DeepRejectCtxt, TreatParams, simplify_type};
use rustc_middle::ty::{
    self, Ty, TyCtxt, TypeFlags, TypeFoldable, TypeSuperVisitable, TypeVisitable, TypeVisitableExt, TypeVisitor, Upcast,
};

use super::{Args, Names, Normal, REGIONS, Spelled, Web, count, hidden, rename, take};
use crate::plans::{Result, Root, says_same};

/// What decides about a clause.
enum Choice<'tcx> {
    /// A bound of the function around.
    Given,
    /// An `impl`, what its parameters stand for, and what stands in the slots of that.
    Impl(DefId, ty::GenericArgs<'tcx>, Vec<Slot>),
    /// The signature of a function or closure. This is its result.
    Signature(Spelled<'tcx>),
}

/// What gaps stand for, as far as that is known.
type Found<'tcx> = Vec<Option<(ty::GenericArg<'tcx>, Vec<Slot>)>>;

/// An `impl` that fits, what its parameters stand for, and the slots that have to be the same region.
type Fit<'tcx> = (DefId, Found<'tcx>, Vec<(Slot, Slot)>);

/// Whether a part of an `impl` needs one of its parameters that is not known yet.
struct Unknown<'a, 'tcx>(&'a Found<'tcx>);

impl<'tcx> TypeVisitor<TyCtxt<'tcx>> for Unknown<'_, 'tcx> {
    type Result = ControlFlow<()>;

    fn visit_region(&mut self, region: ty::Region<'tcx>) -> ControlFlow<()> {
        match region.kind() {
            ty::ReEarlyParam(param) if self.0[param.index as usize].is_none() => ControlFlow::Break(()),
            _ => ControlFlow::Continue(()),
        }
    }

    fn visit_ty(&mut self, ty: Ty<'tcx>) -> ControlFlow<()> {
        match ty.kind() {
            ty::Param(param) if self.0[param.index as usize].is_none() => ControlFlow::Break(()),
            _ => ty.super_visit_with(self),
        }
    }

    fn visit_const(&mut self, value: ty::Const<'tcx>) -> ControlFlow<()> {
        match value.kind() {
            ty::ConstKind::Param(param) if self.0[param.index as usize].is_none() => ControlFlow::Break(()),
            _ => value.super_visit_with(self),
        }
    }
}

/// What stands for something else in a pattern.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Gaps {
    /// The parameters of an `impl`.
    Parameters,
    /// What the program left open in a type that it wrote down.
    Open,
}

struct Matcher<'a, 'p, 'tcx> {
    root: &'a Root<'p, 'tcx>,
    gaps: Gaps,
    found: Found<'tcx>,
    /// Slots that have to be the same region.
    same: Vec<(Slot, Slot)>,
}

impl<'tcx> Matcher<'_, '_, 'tcx> {
    fn gap(&self, pattern: ty::GenericArg<'tcx>) -> Option<usize> {
        let is_open = self.gaps == Gaps::Open;
        match pattern.kind() {
            ty::GenericArgKind::Lifetime(region) => match region.kind() {
                ty::ReEarlyParam(param) if !is_open => Some(param.index as usize),
                ty::ReBound(ty::BoundVarIndexKind::Canonical, bound) if is_open => Some(bound.var.as_usize()),
                _ => None,
            },
            ty::GenericArgKind::Type(ty) => match ty.kind() {
                ty::Param(param) if !is_open => Some(param.index as usize),
                ty::Bound(ty::BoundVarIndexKind::Canonical, bound) if is_open => Some(bound.var.as_usize()),
                _ => None,
            },
            ty::GenericArgKind::Const(value) => match value.kind() {
                ty::ConstKind::Param(param) if !is_open => Some(param.index as usize),
                ty::ConstKind::Bound(ty::BoundVarIndexKind::Canonical, bound) if is_open => Some(bound.var.as_usize()),
                _ => None,
            },
        }
    }

    /// Whether an erased type with these slots fits a pattern. An error says that this cannot be decided here.
    fn fits(&mut self, pattern: ty::GenericArg<'tcx>, of: ty::GenericArg<'tcx>, slots: &[Slot]) -> Result<bool> {
        if let Some(n) = self.gap(pattern) {
            return Ok(match &self.found[n] {
                None => {
                    self.found[n] = Some((of, slots.to_vec()));
                    true
                }
                Some((known, own)) => {
                    self.same.extend(own.iter().copied().zip(slots.iter().copied()));
                    *known == of
                }
            });
        }
        match (pattern.kind(), of.kind()) {
            (ty::GenericArgKind::Lifetime(region), ty::GenericArgKind::Lifetime(_)) => {
                let (Some(&slot), Some(named)) = (slots.first(), self.root.named(region)) else {
                    return Err("a region from behind a `for` in a pattern".into());
                };
                self.same.push((slot, named));
                Ok(true)
            }
            (ty::GenericArgKind::Type(pattern), ty::GenericArgKind::Type(of)) => self.type_fits(pattern, of, slots),
            (ty::GenericArgKind::Const(pattern), ty::GenericArgKind::Const(of)) if pattern == of => Ok(true),
            (ty::GenericArgKind::Const(pattern), ty::GenericArgKind::Const(of)) => match (pattern.kind(), of.kind()) {
                (ty::ConstKind::Value(_), ty::ConstKind::Value(_)) => Ok(false),
                _ => Err("a constant in a pattern that has to be computed".into()),
            },
            _ => Ok(false),
        }
    }

    fn all_fit(
        &mut self,
        patterns: ty::GenericArgs<'tcx>,
        of: ty::GenericArgs<'tcx>,
        slots: &mut &[Slot],
    ) -> Result<bool> {
        for (pattern, of) in patterns.iter().zip(of) {
            if !self.fits(pattern, of, take(slots, of))? {
                return Ok(false);
            }
        }
        Ok(patterns.len() == of.len())
    }

    fn type_fits(&mut self, pattern: Ty<'tcx>, of: Ty<'tcx>, slots: &[Slot]) -> Result<bool> {
        let mut rest = slots;
        match (pattern.kind(), of.kind()) {
            (ty::Alias(..), _) => Err("an associated type in a pattern".into()),
            (ty::Adt(one, patterns), ty::Adt(other, args)) => {
                Ok(one.did() == other.did() && self.all_fit(patterns, args, &mut rest)?)
            }
            (ty::Ref(own, pattern, one), ty::Ref(region, to, other)) => {
                let fits = one == other && self.fits(own.into(), region.into(), take(&mut rest, region))?;
                Ok(fits && self.type_fits_or_gap(pattern, to, rest)?)
            }
            (ty::RawPtr(pattern, one), ty::RawPtr(to, other)) => {
                Ok(one == other && self.type_fits_or_gap(pattern, to, slots)?)
            }
            (ty::Slice(pattern), ty::Slice(to)) => self.type_fits_or_gap(pattern, to, slots),
            (ty::Array(pattern, one), ty::Array(to, other)) => {
                let own = take(&mut rest, to);
                Ok(self.type_fits_or_gap(pattern, to, own)? && self.fits(one.into(), other.into(), rest)?)
            }
            (ty::Tuple(patterns), ty::Tuple(parts)) => {
                if patterns.len() != parts.len() {
                    return Ok(false);
                }
                for (pattern, part) in patterns.iter().zip(parts) {
                    let own = take(&mut rest, part);
                    if !self.type_fits_or_gap(pattern, part, own)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            (ty::FnDef(one, patterns), ty::FnDef(other, args)) => {
                Ok(one == other && self.all_fit(patterns.skip_binder(), args.skip_binder(), &mut rest)?)
            }
            (ty::FnPtr(..), ty::FnPtr(..))
            | (ty::Dynamic(..), ty::Dynamic(..))
            | (ty::Closure(..), ty::Closure(..))
            | (ty::Pat(..), ty::Pat(..)) => {
                let is_closed =
                    slots.is_empty() && !pattern.has_type_flags(TypeFlags::HAS_PARAM | TypeFlags::HAS_ALIAS | REGIONS);
                if !is_closed || pattern.has_type_flags(TypeFlags::HAS_CANONICAL_BOUND) {
                    return Err("a rare type in a pattern".into());
                }
                Ok(self.root.erased(pattern) == of)
            }
            _ => Ok(pattern == of),
        }
    }

    fn type_fits_or_gap(&mut self, pattern: Ty<'tcx>, of: Ty<'tcx>, slots: &[Slot]) -> Result<bool> {
        self.fits(pattern.into(), of.into(), slots)
    }
}

impl<'tcx> Web<'tcx> {
    fn equate(&mut self, same: impl IntoIterator<Item = (Slot, Slot)>) {
        for (one, other) in same {
            if one != other {
                self.outlives.extend([(one, other), (other, one)]);
            }
        }
    }
}

/// Whether the compiler decides about the trait for types like this one, without an `impl`.
fn is_built_in(tcx: TyCtxt<'_>, item: DefId, of: Ty<'_>) -> bool {
    use LangItem as Item;
    if tcx.trait_is_auto(item) {
        return true;
    }
    let is_function = matches!(of.kind(), ty::FnDef(..) | ty::FnPtr(..) | ty::Closure(..) | ty::CoroutineClosure(..));
    match tcx.as_lang_item(item) {
        Some(Item::Copy | Item::Clone | Item::TrivialClone) => is_function || matches!(of.kind(), ty::Tuple(_)),
        Some(Item::Fn | Item::FnMut | Item::FnOnce) => is_function,
        Some(Item::AsyncFn | Item::AsyncFnMut | Item::AsyncFnOnce | Item::AsyncFnKindHelper) => true,
        Some(Item::Sized | Item::MetaSized | Item::PointeeSized | Item::Unsize | Item::Destruct | Item::Tuple) => true,
        Some(Item::DiscriminantKind | Item::PointeeTrait | Item::TransmuteTrait | Item::Field) => true,
        Some(Item::FnPtrTrait | Item::FnAddrTrait | Item::FnStaticTrait) => true,
        Some(Item::BikeshedGuaranteedNoDrop | Item::TryAsDyn) => true,
        _ => false,
    }
}

impl<'tcx> Root<'_, 'tcx> {
    /// Finds out why a clause about a trait holds, whose regions stand in the slots.
    fn choose(&mut self, web: &mut Web<'tcx>, goal: ty::TraitRef<'tcx>, slots: &[Slot]) -> Result<Choice<'tcx>> {
        let tcx = self.tcx;
        let of = goal.self_ty();
        if let Some(bounds) = self.given().traits.get(&goal.def_id)
            && let Some((_, own)) = self.only_given(web, bounds, |bound| bound.args, goal.args)?
        {
            if !goal.has_param() {
                return Err("a bound without parameters".into());
            }
            web.equate(own.into_iter().zip(slots.iter().copied()));
            return Ok(Choice::Given);
        }
        if let ty::Alias(_, alias) = of.kind()
            && self.is_promised(web, alias, goal, slots)?
        {
            return Ok(Choice::Given);
        }
        if matches!(of.kind(), ty::Param(_) | ty::Alias(..)) && of.has_param() {
            return Err("a bound that is not there".into());
        }
        if matches!(tcx.as_lang_item(goal.def_id), Some(LangItem::Fn | LangItem::FnMut | LangItem::FnOnce))
            && matches!(of.kind(), ty::FnDef(..) | ty::FnPtr(..) | ty::Closure(..))
        {
            return self.called(web, goal, slots).map(Choice::Signature);
        }
        if is_built_in(tcx, goal.def_id, of) {
            return Err(format!("a trait of the compiler: {}", tcx.item_name(goal.def_id)));
        }
        if matches!(of.kind(), ty::Dynamic(..) | ty::Alias(..) | ty::Coroutine(..)) {
            return Err("a type that has a trait without an `impl`".into());
        }
        let mut fits = self.fitting(goal, slots)?;
        if fits.len() > 1 {
            let mut kept = Vec::new();
            for fit in fits {
                if self.can_apply(&fit, 3) {
                    kept.push(fit);
                }
            }
            fits = kept;
        }
        if fits.len() > 1 {
            return Err("several `impl`s that fit".into());
        }
        let (item, mut found, same) = fits.pop().ok_or("no `impl` that fits")?;
        if tcx.impl_polarity(item) != ty::ImplPolarity::Positive {
            return Err("an `impl` that says no".into());
        }
        web.equate(same);
        self.complete(web, item, &mut found)?;
        let mut slots = Vec::new();
        let mut args = Vec::with_capacity(found.len());
        for one in found {
            let (arg, own) = one.ok_or("a parameter that only an associated type decides")?;
            args.push(arg);
            slots.extend(own);
        }
        Ok(Choice::Impl(item, tcx.mk_args(&args), slots))
    }

    /// Finds the parameters of an `impl` that do not stand in its header, only in what an associated type has to be, as
    /// `T` in `F: FnOnce() -> T`.
    fn complete(&mut self, web: &mut Web<'tcx>, item: DefId, found: &mut Found<'tcx>) -> Result<()> {
        if found.iter().all(Option::is_some) {
            return Ok(());
        }
        let tcx = self.tcx;
        let own = ty::GenericArgs::identity_for_item(tcx, item);
        let bounds = self.bounds_of(item);
        let mut open: Vec<_> = bounds.others.iter().filter_map(|clause| clause.as_projection_clause()).collect();
        while found.iter().any(Option::is_none) {
            let is_next = |bound: &ty::Binder<'tcx, ty::ProjectionClause<'tcx>>| {
                let bound = bound.skip_binder();
                bound.projection_term.args.visit_with(&mut Unknown(found)).is_continue()
                    && bound.term.visit_with(&mut Unknown(found)).is_break()
            };
            let next = open.iter().position(is_next).ok_or("a parameter that only an associated type decides")?;
            let bound = open.swap_remove(next);
            let ty::AliasTermKind::ProjectionTy { def_id } = bound.skip_binder().projection_term.kind else {
                return Err("an associated constant".into());
            };
            // Nobody looks at the arguments that are still missing.
            let mut slots = Vec::new();
            let args = found.iter().zip(own).map(|(known, own)| match known {
                Some((arg, known)) => {
                    slots.extend(known);
                    *arg
                }
                None => {
                    slots.extend(vec![STATIC; count(own)]);
                    own
                }
            });
            let args = tcx.mk_args(&args.collect::<Vec<_>>());
            let args = Args::new(args, &slots);
            let late = web.hide(bound.bound_vars().len());
            let mut names = Names { args: Some(&args), late: &late, ..Names::default() };
            let alias =
                ty::AliasTy::new_from_args(tcx, ty::Projection { def_id }, bound.skip_binder().projection_term.args);
            let spelled = self.spell(web, Ty::new_alias(tcx, ty::IsRigid::No, alias), &mut names)?;
            let (ty, slots, _) = spelled.ok_or("an associated type with a region from behind a `for`")?;
            if slots.iter().any(|slot| late.contains(slot)) {
                return Err("a parameter with a region from behind a `for`".into());
            }
            let term = bound.skip_binder().term.as_type().ok_or("an associated constant")?;
            let mut matcher =
                Matcher { root: self, gaps: Gaps::Parameters, found: std::mem::take(found), same: Vec::new() };
            if !matcher.fits(term.into(), ty.into(), &slots)? {
                return Err("an associated type that is not what it should be".into());
            }
            let same = matcher.same;
            *found = matcher.found;
            web.equate(same);
        }
        Ok(())
    }

    /// The bound around the function that has these arguments, if regions do not count, and what stands in its slots. An
    /// error says that the solver could choose another one.
    fn only_given<T: Copy + PartialEq + TypeFoldable<TyCtxt<'tcx>>>(
        &mut self,
        web: &mut Web<'tcx>,
        bounds: &[ty::Binder<'tcx, T>],
        args_of: impl Fn(T) -> ty::GenericArgs<'tcx>,
        goal: ty::GenericArgs<'tcx>,
    ) -> Result<Option<(T, Vec<Slot>)>> {
        let mut found = None;
        for bound in bounds {
            if !DeepRejectCtxt::relate_rigid_rigid(self.tcx).args_may_unify(goal, args_of(bound.skip_binder())) {
                continue;
            }
            let mut own = Web::default();
            let late = own.hide(bound.bound_vars().len());
            let mut names = Names { late: &late, ..Names::default() };
            let spelled = self.spell(&mut own, bound.skip_binder(), &mut names)?;
            let (bound, slots, _) = spelled.ok_or("a bound with an unknown region")?;
            if args_of(bound) != goal {
                continue;
            }
            match &found {
                Some((last, known, _)) if *last == bound && *known == slots && late.is_empty() => {}
                Some(_) => return Err("bounds that differ in regions".into()),
                None => found = Some((bound, slots, own)),
            }
        }
        Ok(found.map(|(bound, slots, own)| {
            let first = web.hidden;
            web.add(&own, &[]);
            (bound, slots.into_iter().map(|slot| rename(slot, &[], first)).collect())
        }))
    }

    /// All `impl`s whose headers fit.
    fn fitting(&self, goal: ty::TraitRef<'tcx>, slots: &[Slot]) -> Result<Vec<Fit<'tcx>>> {
        let tcx = self.tcx;
        let impls = tcx.trait_impls_of(goal.def_id);
        let kind = simplify_type(tcx, goal.self_ty(), TreatParams::AsRigid);
        let own = kind.and_then(|kind| impls.non_blanket_impls().get(&kind)).map_or(&[][..], |own| own);
        let mut fits = Vec::new();
        for &item in own.iter().chain(impls.blanket_impls()) {
            let header = tcx.impl_trait_ref(item).instantiate_identity().skip_norm_wip();
            let found = vec![None; tcx.generics_of(item).count()];
            let mut matcher = Matcher { root: self, gaps: Gaps::Parameters, found, same: Vec::new() };
            if matcher.all_fit(header.args, goal.args, &mut &*slots)? {
                fits.push((item, matcher.found, matcher.same));
            }
        }
        Ok(fits)
    }

    /// Whether the bounds of an `impl` leave a chance that it is the one. Only looks at whether other `impl`s exist, and
    /// not deeper than this.
    fn can_apply(&mut self, (item, found, _): &Fit<'tcx>, depth: usize) -> bool {
        let tcx = self.tcx;
        let given = self.given();
        let args = found.iter().map(|one| one.as_ref().map(|&(arg, _)| arg)).collect::<Option<Vec<_>>>();
        let Some(args) = args.map(|args| tcx.mk_args(&args)) else { return true };
        let clauses = tcx.clauses_of(*item).instantiate_own(tcx, args);
        clauses.into_iter().map(|(clause, _)| clause.skip_norm_wip()).all(|clause| {
            let Some(goal) = clause.as_trait_clause().and_then(|bound| bound.no_bound_vars()) else { return true };
            let goal = goal.trait_ref;
            let of = goal.self_ty();
            if tcx.is_lang_item(goal.def_id, LangItem::FnPtrTrait) {
                return matches!(of.kind(), ty::FnPtr(..) | ty::Param(_) | ty::Alias(..));
            }
            if goal.has_aliases()
                || is_built_in(tcx, goal.def_id, of)
                || matches!(of.kind(), ty::Param(_) | ty::Dynamic(..) | ty::Coroutine(..))
                || given.traits.contains_key(&goal.def_id)
            {
                return true;
            }
            match self.fitting(goal, &vec![STATIC; count(goal)]) {
                Ok(fits) if depth > 0 => fits.iter().any(|fit| self.can_apply(fit, depth - 1)),
                Ok(fits) => !fits.is_empty(),
                Err(_) => true,
            }
        })
    }

    /// Whether an associated type is declared with a bound that says what the clause does.
    fn is_promised(
        &mut self,
        web: &mut Web<'tcx>,
        alias: ty::AliasTy<'tcx>,
        goal: ty::TraitRef<'tcx>,
        slots: &[Slot],
    ) -> Result<bool> {
        let ty::Projection { def_id } = alias.kind else { return Err("a bound of a hidden type".into()) };
        let names: Vec<_> = (0..count(alias.args)).map(Slot::local).collect();
        let args = Args::new(alias.args, &names);
        let mut found = None;
        for bound in self.tcx.item_bounds(def_id).instantiate_identity().skip_norm_wip() {
            let Some(bound) = bound.as_trait_clause().filter(|bound| bound.def_id() == goal.def_id) else { continue };
            let bound = bound.no_bound_vars().ok_or("a bound with a `for`")?.trait_ref;
            let mut own = Web::default();
            let spelled = self.spell(&mut own, bound, &mut Names { args: Some(&args), ..Names::default() })?;
            let (bound, own_slots, _) = spelled.ok_or("a bound with a `for`")?;
            if bound == goal && found.replace((own, own_slots)).is_some() {
                return Err("several bounds of an associated type".into());
            }
        }
        let Some((own, own_slots)) = found else { return Ok(false) };
        // The arguments of the associated type come first in the clause.
        let first = web.hidden;
        web.add(&own, slots);
        web.equate(own_slots.into_iter().map(|slot| rename(slot, slots, first)).zip(slots.iter().copied()));
        Ok(true)
    }

    /// What the declaration of an associated type says about an associated type of it, as in
    /// `type IntoIter: Iterator<Item = Self::Item>`.
    fn declared(
        &mut self,
        web: &mut Web<'tcx>,
        around: ty::AliasTy<'tcx>,
        alias: ty::AliasTy<'tcx>,
        slots: &[Slot],
    ) -> Result<Option<Spelled<'tcx>>> {
        let ty::Projection { def_id } = around.kind else { return Err("a bound of a hidden type".into()) };
        if matches!(around.self_ty().kind(), ty::Alias(..)) {
            return Err("an associated type three levels deep".into());
        }
        let names: Vec<_> = (0..count(around.args)).map(Slot::local).collect();
        let args = Args::new(around.args, &names);
        let mut found = None;
        for bound in self.tcx.item_bounds(def_id).instantiate_identity().skip_norm_wip() {
            let Some(bound) = bound.as_projection_clause() else { continue };
            if bound.skip_binder().projection_term.kind != alias.kind.into() {
                continue;
            }
            let bound = bound.no_bound_vars().ok_or("a bound with a `for`")?;
            let mut own = Web::default();
            let spelled = self.spell(&mut own, bound, &mut Names { args: Some(&args), ..Names::default() })?;
            let (bound, own_slots, _) = spelled.ok_or("a bound with a `for`")?;
            if bound.projection_term.args == alias.args && found.replace((own, own_slots, bound.term)).is_some() {
                return Err("several bounds of an associated type".into());
            }
        }
        let Some((own, own_slots, term)) = found else { return Ok(None) };
        let ty = term.as_type().ok_or("an associated constant")?;
        let first = web.hidden;
        web.add(&own, slots);
        let mut own_slots = own_slots.into_iter().map(|slot| rename(slot, slots, first));
        let same: Vec<_> = own_slots.by_ref().take(slots.len()).zip(slots.iter().copied()).collect();
        web.equate(same);
        Ok(Some(Spelled { ty, slots: own_slots.collect() }))
    }

    /// Whether an associated or hidden type is declared to have a size.
    fn is_sized_by_declaration(&self, alias: ty::AliasTy<'tcx>) -> bool {
        let (ty::Projection { def_id } | ty::Opaque { def_id }) = alias.kind else { return false };
        let mut bounds = self.tcx.item_self_bounds(def_id).skip_binder().iter();
        bounds.any(|bound| {
            bound.as_trait_clause().is_some_and(|bound| self.tcx.is_lang_item(bound.def_id(), LangItem::Sized))
        })
    }

    /// What a function or closure returns that is called through a trait. Its arguments have to be those of the clause.
    fn called(&mut self, web: &mut Web<'tcx>, goal: ty::TraitRef<'tcx>, slots: &[Slot]) -> Result<Spelled<'tcx>> {
        let tcx = self.tcx;
        let of = goal.self_ty();
        let (own, given) = slots.split_at(count(of));
        let (signature, args, erased) = match of.kind() {
            ty::Closure(_, args) => {
                let parts = args.as_closure();
                // The arguments of the function around it and the kind of the closure come first in its type.
                let first = parts.parent_args().iter().map(|&arg| count(arg)).sum::<usize>() + count(parts.kind_ty());
                (parts.sig(), None, &own[first..])
            }
            ty::FnDef(item, args) => {
                let signature = tcx.fn_sig(item).instantiate_identity().skip_norm_wip();
                (signature, Some(Args::new(args.skip_binder(), own)), &[][..])
            }
            _ => (of.fn_sig(tcx), None, own),
        };
        let late = web.hide(signature.bound_vars().len());
        let mut names = Names { args: args.as_ref(), late: &late, erased };
        let signature = signature.skip_binder();
        let inputs = match of.kind() {
            ty::Closure(..) => signature.inputs()[0],
            _ => Ty::new_tup(tcx, signature.inputs()),
        };
        let mut spelled = |this: &mut Self, ty: Ty<'tcx>| {
            let spelled = this.spell(web, ty, &mut names)?;
            let (ty, slots, _) = spelled.ok_or("a signature with a region from behind a `for`")?;
            Ok::<_, String>(Spelled { ty, slots })
        };
        let inputs = spelled(self, inputs)?;
        let output = spelled(self, signature.output())?;
        if goal.args.type_at(1) != inputs.ty {
            return Err("a function with other arguments".into());
        }
        web.equate(inputs.slots.into_iter().zip(given.iter().copied()));
        Ok(output)
    }

    /// What a clause demands from the regions in it, in the order of its slots.
    pub(super) fn clause_from_structure(&mut self, clause: ty::Clause<'tcx>) -> Result<Plan> {
        let tcx = self.tcx;
        let mut web = Web::default();
        let slots: Vec<_> = (0..count(clause)).map(Slot::local).collect();
        match clause.kind().no_bound_vars() {
            Some(ty::ClauseKind::Trait(bound)) if tcx.is_lang_item(bound.def_id(), LangItem::Sized) => {
                return match bound.self_ty().kind() {
                    ty::Alias(_, alias) if !self.has_size_bounds && self.is_sized_by_declaration(alias) => {
                        Ok(Plan::default())
                    }
                    ty::Alias(..) => Err("the size of an associated type".into()),
                    _ => self.sized(bound.self_ty()),
                };
            }
            Some(ty::ClauseKind::Trait(bound)) => match self.choose(&mut web, bound.trait_ref, &slots)? {
                Choice::Given | Choice::Signature(_) => {}
                Choice::Impl(item, args, slots) => {
                    let args = Args::new(args, &slots);
                    self.nominal(&mut web, item, &args)?;
                    for &clause in &self.bounds_of(item).promised {
                        self.outlives_clause(&mut web, clause, &args)?;
                    }
                }
            },
            Some(ty::ClauseKind::Projection(bound)) => {
                let ty::AliasTermKind::ProjectionTy { def_id } = bound.projection_term.kind else {
                    return Err("an associated constant".into());
                };
                let term = bound.term.as_type().ok_or("an associated constant")?;
                let args = bound.projection_term.args;
                let mut rest = &*slots;
                let own = take(&mut rest, args);
                let alias = ty::AliasTy::new_from_args(tcx, ty::Projection { def_id }, args);
                let normal = self.normal(Ty::new_alias(tcx, ty::IsRigid::No, alias))?;
                let spelled = web.add_normal(&normal, own);
                if spelled.ty != term {
                    return Err("an associated type that is not what it should be".into());
                }
                web.equate(spelled.slots.into_iter().zip(rest.iter().copied()));
            }
            Some(_) => return Err("a rare clause".into()),
            None => {
                let fixed = web.hide(clause.kind().bound_vars().len());
                let mut names = Names { late: &fixed, erased: &slots, ..Names::default() };
                let spelled = self.spell(&mut web, clause.kind().skip_binder(), &mut names)?;
                let (plain, slots, _) = spelled.ok_or("a clause with an unknown region")?;
                if !matches!(plain, ty::ClauseKind::Trait(_) | ty::ClauseKind::Projection(_)) {
                    return Err("a rare clause with a `for`".into());
                }
                let plan = self.proven(ty::Binder::dummy(plain).upcast(tcx))?;
                web.add_plan(&plan, &slots, 0);
                if !self.is_free(&web, &fixed) {
                    return Err("a region from behind a `for` that has to be another one".into());
                }
            }
        }
        self.finish(web)
    }

    /// Whether nothing is demanded from these regions but that hidden ones are the same.
    fn is_free(&self, web: &Web<'tcx>, fixed: &[Slot]) -> bool {
        if !web.outlives.is_empty() || !web.types.is_empty() {
            return false;
        }
        fixed.iter().all(|&one| {
            let mut same = vec![one];
            let mut next = 0;
            while let Some(&slot) = same.get(next) {
                next += 1;
                for &(longer, shorter) in &web.proven.outlives {
                    let other = if longer == slot { shorter } else { longer };
                    if longer == STATIC || (longer != slot && shorter != slot) || same.contains(&other) {
                        continue;
                    }
                    if hidden(other).is_none() || fixed.contains(&other) {
                        return false;
                    }
                    same.push(other);
                }
            }
            !web.proven.generics.iter().any(|(_, region)| same.contains(region))
        })
    }

    /// What an associated type stands for, in the order of its slots.
    pub(super) fn normal_from_structure(&mut self, alias: Ty<'tcx>) -> Result<Rc<Normal<'tcx>>> {
        let tcx = self.tcx;
        let ty::Alias(_, alias) = alias.kind() else { return Err("something else than an associated type".into()) };
        let ty::Projection { def_id } = alias.kind else { return Err("a hidden type".into()) };
        let (goal, own) = alias.trait_ref_and_own_args(tcx);
        if !own.is_empty() {
            return Err("an associated type with parameters".into());
        }
        let of = goal.self_ty();
        if tcx.is_lang_item(def_id, LangItem::Discriminant) && !matches!(of.kind(), ty::Param(_) | ty::Alias(..)) {
            let spelled = Spelled { ty: of.discriminant_ty(tcx), slots: Vec::new() };
            return Ok(Rc::new(Normal { spelled, plan: Plan::default(), hidden: 0 }));
        }
        let mut web = Web::default();
        let slots: Vec<_> = (0..count(goal)).map(Slot::local).collect();
        let given = match self.given().types.get(&def_id) {
            Some(bounds) => self.only_given(&mut web, bounds, |bound| bound.projection_term.args, alias.args)?,
            None => None,
        };
        let spelled = if let Some((bound, mut own)) = given {
            let rest = own.split_off(slots.len());
            web.equate(own.into_iter().zip(slots));
            Spelled { ty: bound.term.as_type().ok_or("an associated constant")?, slots: rest }
        } else {
            match self.choose(&mut web, goal, &slots)? {
                // Why its trait holds does not matter.
                Choice::Given => {
                    web = Web::default();
                    let declared = match of.kind() {
                        ty::Alias(_, around) => self.declared(&mut web, around, alias, &slots)?,
                        _ => None,
                    };
                    declared.unwrap_or_else(|| Spelled { ty: Ty::new_alias(tcx, ty::IsRigid::Yes, alias), slots })
                }
                Choice::Impl(item, args, slots) => {
                    let mut items = tcx.associated_items(item).in_definition_order();
                    let own =
                        items.find(|item| item.trait_item_def_id() == Some(def_id)).ok_or("a type of the trait")?;
                    if tcx.defaultness(own.def_id).is_default() {
                        return Err("an associated type that another `impl` can replace".into());
                    }
                    let args = Args::new(args, &slots);
                    self.nominal(&mut web, item, &args)?;
                    let ty = tcx.type_of(own.def_id).instantiate_identity().skip_norm_wip();
                    let spelled = self.spell(&mut web, ty, &mut Names { args: Some(&args), ..Names::default() })?;
                    let (ty, slots, _) = spelled.ok_or("an associated type with a region from behind a `for`")?;
                    Spelled { ty, slots }
                }
                Choice::Signature(output) if tcx.is_lang_item(def_id, LangItem::FnOnceOutput) => output,
                Choice::Signature(_) => return Err("a rare associated type of a function".into()),
            }
        };
        let is_hidden = spelled.slots.iter().any(|&slot| hidden(slot).is_some());
        let hidden = if is_hidden { web.hidden } else { 0 };
        let plan = if is_hidden { self.settle(web)? } else { self.finish(web)? };
        Ok(Rc::new(Normal { spelled, plan, hidden }))
    }

    /// Whether two answers about the same associated type allow the same regions.
    pub(super) fn is_same_normal(&mut self, len: usize, one: &Normal<'tcx>, other: &Normal<'tcx>) -> bool {
        let mut plan = |normal: &Normal<'tcx>| {
            let mut web = Web::default();
            let own: Vec<_> = (0..len).map(Slot::local).collect();
            let spelled = web.add_normal(normal, &own);
            web.equate(spelled.slots.into_iter().zip((len..).map(Slot::local)));
            self.finish(web)
        };
        let is_same = matches!((plan(one), plan(other)), (Ok(one), Ok(other)) if says_same(&one, &other));
        is_same && one.spelled.ty == other.spelled.ty
    }
}
