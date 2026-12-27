//! A prototype of the fast table for trait goals (plan §11.13), on rustc's own types.
//!
//! Its answers are compared with rustc's for every recorded goal, see [`crate::goals`]. A rule that is wrong for real
//! programs is therefore found here and not in the checker that is built from it. The time it takes says little: each
//! step asks a query of rustc.

use std::cell::RefCell;

use rustc_attr_ir::lang_items::LangItem;
use rustc_data_structures::fx::FxHashMap;
use rustc_hir::def_id::DefId;
use rustc_middle::ty::fast_reject::{TreatParams, simplify_type};
use rustc_middle::ty::{self, CallerBoundsIterator, Ty, TyCtxt, TypeVisitableExt};

/// With the name of the rule that decided.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Answer {
    Yes(&'static str),
    No(&'static str),
    /// Left to the solver.
    Pass,
}

/// Made for one question.
pub struct Table<'tcx> {
    tcx: TyCtxt<'tcx>,
    environment: ty::ParamEnv<'tcx>,
    /// Goals about auto traits. One that is still being answered counts as "yes", which is how rustc treats its cycles.
    known: RefCell<FxHashMap<ty::TraitRef<'tcx>, Answer>>,
    wrong: bool,
}

/// Set for the control that has to be noticed: the table then calls every shared reference `Send`.
fn wrong() -> bool {
    static WRONG: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *WRONG.get_or_init(|| std::env::var_os("FRC_IGOR_WRONG_TABLE").is_some())
}

impl<'tcx> Table<'tcx> {
    pub fn new(tcx: TyCtxt<'tcx>, environment: ty::ParamEnv<'tcx>) -> Self {
        Table { tcx, environment, known: RefCell::default(), wrong: wrong() }
    }

    pub fn answer(&self, asked: ty::TraitRef<'tcx>, depth: u32) -> Answer {
        let tcx = self.tcx;
        let item = tcx.as_lang_item(asked.def_id);
        let builtin = self.builtin(item, asked.self_ty(), depth);
        match builtin {
            Answer::Yes(_) => return builtin,
            // A clause such as `(A, B): Clone` counts even if nothing is known about `A`.
            Answer::No(_) if self.clauses(asked.def_id).next().is_none() => return builtin,
            _ => {}
        }
        if asked.has_non_region_infer() || asked.references_error() || depth > 40 {
            return Answer::Pass;
        }
        let asked = tcx.erase_and_anonymize_regions(asked);
        for clause in self.clauses(asked.def_id) {
            match clause.no_bound_vars() {
                Some(clause) if tcx.erase_and_anonymize_regions(clause.trait_ref) == asked => {
                    return Answer::Yes("where clause");
                }
                Some(clause) if !clause.has_non_rigid_aliases() => {}
                // Whether such a clause applies takes unification or normalization.
                _ => return Answer::Pass,
            }
        }
        if builtin != Answer::Pass {
            return builtin;
        }
        if let Some(answer) = self.declared(asked) {
            return answer;
        }
        if asked.has_non_rigid_aliases() || tcx.trait_is_alias(asked.def_id) {
            return Answer::Pass;
        }
        if tcx.trait_is_auto(asked.def_id) {
            return self.auto(asked, depth);
        }
        let ty = asked.self_ty().kind();
        let only_impls = match item {
            Some(LangItem::Unsize) => return self.unsize(asked, depth),
            Some(LangItem::FnPtrTrait) => {
                return match ty {
                    ty::FnPtr(..) => Answer::Yes("function pointer"),
                    ty::Param(_) | ty::Placeholder(_) | ty::Alias(..) => Answer::Pass,
                    _ => Answer::No("function pointer"),
                };
            }
            Some(LangItem::Clone | LangItem::Copy) => matches!(ty, ty::Adt(..) | ty::Param(_)),
            Some(LangItem::Drop) => true,
            // Built in for coroutines alone.
            Some(LangItem::Iterator | LangItem::FusedIterator | LangItem::Future) => !matches!(ty, ty::Coroutine(..)),
            _ => {
                ty::Interner::as_trait_lang_item(tcx, asked.def_id).is_none()
                    || tcx.is_diagnostic_item(rustc_span::sym::Debug, asked.def_id)
            }
        };
        if !only_impls || matches!(ty, ty::Dynamic(..)) {
            return Answer::Pass;
        }
        self.impls(asked, depth)
    }

    fn clauses(&self, of: DefId) -> impl Iterator<Item = ty::Binder<'tcx, ty::TraitClause<'tcx>>> {
        self.environment.caller_bounds().all_clauses(self.tcx).iter().filter_map(move |clause| {
            let ty::ClauseKind::Trait(found) = clause.skip_binder() else { return None };
            (found.def_id() == of).then(|| clause.rebind(found))
        })
    }

    /// What the declarations of associated types say: `type Item: Bound` holds for whatever the type turns out to be.
    fn declared(&self, asked: ty::TraitRef<'tcx>) -> Option<Answer> {
        let tcx = self.tcx;
        let mut found = None;
        let mut ty = asked.self_ty();
        while let ty::Alias(_, alias) = ty.kind() {
            let (ty::AliasTyKind::Projection { def_id } | ty::AliasTyKind::Opaque { def_id }) = alias.kind else {
                return Some(Answer::Pass);
            };
            let itself = ty == asked.self_ty();
            let bounds = if itself { tcx.item_self_bounds(def_id) } else { tcx.item_non_self_bounds(def_id) };
            let bounds = bounds.instantiate(tcx, alias.args).skip_norm_wip();
            for bound in bounds.iter().filter_map(|bound| bound.as_trait_clause()) {
                if bound.def_id() != asked.def_id {
                    continue;
                }
                let bound = bound.no_bound_vars().map(|bound| tcx.erase_and_anonymize_regions(bound.trait_ref));
                // The first argument is the type that has the bound.
                if itself && bound.is_some_and(|bound| bound.args.iter().skip(1).eq(asked.args.iter().skip(1))) {
                    return Some(Answer::Yes("bound of the type"));
                }
                found = Some(Answer::Pass);
            }
            if let ty::AliasTyKind::Opaque { .. } = alias.kind {
                return if itself { Some(Answer::Pass) } else { found };
            }
            // `type Outer: Trait<Inner: Bound>` is a bound of the outer type about the inner one.
            ty = alias.self_ty();
        }
        found
    }

    /// Traits whose answer follows from the head of the type.
    fn builtin(&self, item: Option<LangItem>, ty: Ty<'tcx>, depth: u32) -> Answer {
        use LangItem::{Clone, Copy, Destruct, MetaSized, Send, Sized, Sync, Unpin};
        let Some(item @ (Sized | MetaSized | Copy | Clone | Send | Sync | Unpin | Destruct)) = item else {
            return Answer::Pass;
        };
        let part = |ty, item| self.part(ty, item, depth);
        match (ty.kind(), item) {
            (ty::Infer(ty::IntVar(_) | ty::FloatVar(_)), Sized | MetaSized) => Answer::Yes("scalar"),
            // `{integer}: Clone` stays open in rustc until the type is known, although every candidate has it.
            (ty::Infer(_) | ty::Error(_), _) => Answer::Pass,
            (_, Destruct) => Answer::Yes("head"),
            (ty::Bool | ty::Char | ty::Int(_) | ty::Uint(_) | ty::Float(_), _) => Answer::Yes("scalar"),
            (ty::Ref(_, _, ty::Mutability::Not), Copy | Clone) => Answer::Yes("shared reference"),
            (ty::Ref(_, _, ty::Mutability::Mut), Copy | Clone) => Answer::No("unique reference"),
            (ty::Ref(_, _, ty::Mutability::Not), Send) if self.wrong => Answer::Yes("part"),
            (ty::Ref(_, to, ty::Mutability::Not), Send) => part(to, Sync),
            (ty::Ref(_, to, _), Send | Sync) => part(to, item),
            (ty::Str | ty::Slice(_) | ty::Dynamic(..), Sized | Copy | Clone) => Answer::No("unsized"),
            (ty::Str, Send | Sync | Unpin) => Answer::Yes("scalar"),
            (ty::Slice(of) | ty::Array(of, _), Send | Sync | Unpin) => part(of, item),
            // With an open length rustc cannot tell yet which array it is.
            (ty::Array(of, len), Copy | Clone) if !len.has_non_region_infer() => part(of, item),
            (ty::Closure(_, args), Copy | Clone) if !ty.has_non_region_infer() => {
                part(args.as_closure().tupled_upvars_ty(), item)
            }
            (ty::Never | ty::FnDef(..) | ty::FnPtr(..), Copy | Clone) => Answer::Yes("head"),
            (ty::RawPtr(..), Copy | Clone | Unpin) | (ty::Ref(..), Unpin) => Answer::Yes("head"),
            (ty::Tuple(parts), _) => match parts.as_slice() {
                [] => Answer::Yes("head"),
                [.., last] if matches!(item, Sized | MetaSized) => part(*last, item),
                all => all.iter().fold(Answer::Yes("part"), |sum, ty| both(sum, part(*ty, item))),
            },
            (ty::Adt(adt, args), Sized | MetaSized) => {
                let which = if item == Sized { ty::SizedTraitKind::Sized } else { ty::SizedTraitKind::MetaSized };
                match adt.sizedness_constraint(self.tcx, which) {
                    None => Answer::Yes("head"),
                    Some(last) => part(last.instantiate(self.tcx, args).skip_norm_wip(), item),
                }
            }
            (ty::Str | ty::Slice(_) | ty::Dynamic(..), MetaSized) => Answer::Yes("head"),
            (
                ty::Ref(..)
                | ty::RawPtr(..)
                | ty::FnPtr(..)
                | ty::FnDef(..)
                | ty::Never
                | ty::Array(..)
                | ty::Closure(..)
                | ty::Coroutine(..),
                Sized | MetaSized,
            ) => Answer::Yes("head"),
            _ => Answer::Pass,
        }
    }

    fn part(&self, ty: Ty<'tcx>, item: LangItem, depth: u32) -> Answer {
        let Some(of) = self.tcx.lang_items().get(item) else { return Answer::Pass };
        self.answer(ty::TraitRef::new(self.tcx, of, [ty]), depth + 1).because("part")
    }

    /// Auto traits: if there are implementations for the head of the type they decide, otherwise the parts of the type.
    fn auto(&self, asked: ty::TraitRef<'tcx>, depth: u32) -> Answer {
        if let Some(&known) = self.known.borrow().get(&asked) {
            return known;
        }
        self.known.borrow_mut().insert(asked, Answer::Yes("parts"));
        let answer = self.auto_by_parts(asked, depth);
        self.known.borrow_mut().insert(asked, answer);
        answer
    }

    fn auto_by_parts(&self, asked: ty::TraitRef<'tcx>, depth: u32) -> Answer {
        let tcx = self.tcx;
        let ty = asked.self_ty();
        let all = tcx.trait_impls_of(asked.def_id);
        let head = simplify_type(tcx, ty, TreatParams::AsRigid);
        if !all.blanket_impls().is_empty() || head.is_some_and(|head| all.non_blanket_impls().contains_key(&head)) {
            return self.impls(asked, depth).because("parts");
        }
        let parts: Vec<Ty<'tcx>> = match ty.kind() {
            ty::Bool | ty::Char | ty::Int(_) | ty::Uint(_) | ty::Float(_) | ty::Str | ty::Never => vec![],
            ty::FnDef(..) | ty::FnPtr(..) => vec![],
            ty::Ref(_, of, _) | ty::RawPtr(of, _) | ty::Array(of, _) | ty::Slice(of) => vec![of],
            ty::Tuple(parts) => parts.to_vec(),
            ty::Closure(_, args) => vec![args.as_closure().tupled_upvars_ty()],
            ty::Adt(adt, args) if adt.is_phantom_data() => vec![args.type_at(0)],
            ty::Adt(adt, args) => adt.all_fields().map(|field| field.ty(tcx, args).skip_norm_wip()).collect(),
            ty::Dynamic(bounds, _) if bounds.auto_traits().any(|of| of == asked.def_id) => return Answer::Yes("parts"),
            ty::Param(_) | ty::Alias(..) => return Answer::No("no impl"),
            _ => return Answer::Pass,
        };
        let mut sum = Answer::Yes("parts");
        for part in parts {
            sum = both(sum, self.answer(ty::TraitRef::new(tcx, asked.def_id, [part]), depth + 1));
            if let Answer::No(_) = sum {
                break;
            }
        }
        sum.because("parts")
    }

    /// `T: Unsize<U>`, the question behind the coercion from `&T` to `&U`.
    fn unsize(&self, asked: ty::TraitRef<'tcx>, depth: u32) -> Answer {
        let tcx = self.tcx;
        let (from, to) = (asked.self_ty(), asked.args.type_at(1));
        let bounds = match (from.kind(), to.kind()) {
            (ty::Array(one, _), ty::Slice(other)) if one == other => return Answer::Yes("unsizing"),
            (ty::Array(..), ty::Slice(_)) | (ty::Dynamic(..), ty::Dynamic(..)) => return Answer::Pass,
            (ty::Adt(one, _), ty::Adt(other, _)) if one == other => return Answer::Pass,
            (ty::Param(_) | ty::Alias(..), _) | (_, ty::Param(_) | ty::Alias(..)) => return Answer::Pass,
            (_, ty::Dynamic(bounds, _)) => bounds,
            _ => return Answer::No("unsizing"),
        };
        if bounds.principal_def_id().is_some_and(|of| !tcx.is_dyn_compatible(of)) {
            return Answer::Pass;
        }
        let mut sum = self.part(from, LangItem::Sized, depth);
        for bound in bounds.iter() {
            let clause = bound.with_self_ty(tcx, from).as_trait_clause().and_then(|clause| clause.no_bound_vars());
            sum = both(sum, clause.map_or(Answer::Pass, |clause| self.answer(clause.trait_ref, depth + 1)));
        }
        sum.because("unsizing")
    }

    /// Looks the head up in the list of implementations. Answers if one of them applies and all others do not.
    fn impls(&self, asked: ty::TraitRef<'tcx>, depth: u32) -> Answer {
        let tcx = self.tcx;
        let all = tcx.trait_impls_of(asked.def_id);
        let same_head = match simplify_type(tcx, asked.self_ty(), TreatParams::AsRigid) {
            Some(head) => all.non_blanket_impls().get(&head).map_or(&[][..], |found| found),
            None if matches!(asked.self_ty().kind(), ty::Param(_) | ty::Alias(..)) => &[],
            None => return Answer::Pass,
        };
        let mut sum = Answer::No("no impl");
        for &found in same_head.iter().chain(all.blanket_impls()) {
            let header =
                tcx.erase_and_anonymize_regions(tcx.impl_trait_ref(found).instantiate_identity().skip_norm_wip());
            let mut args = vec![None; tcx.generics_of(found).count()];
            let applies = match matches(header.args, asked.args, &mut args) {
                Some(false) => continue,
                Some(true) => self.conditions(found, &args, depth),
                None => Answer::Pass,
            };
            sum = match (sum, applies, tcx.impl_polarity(found)) {
                (Answer::Yes(_), Answer::No(_), _) => sum,
                (Answer::No(_), Answer::No(_), _) => Answer::No("impl"),
                (Answer::No(_), Answer::Yes(_), ty::ImplPolarity::Positive) => applies,
                (Answer::No(_), Answer::Yes(_), ty::ImplPolarity::Negative) => Answer::No("negative impl"),
                _ => return Answer::Pass,
            };
        }
        sum
    }

    /// Whether the `where` clauses of an implementation hold for these values of its parameters.
    fn conditions(&self, of: DefId, args: &[Option<ty::GenericArg<'tcx>>], depth: u32) -> Answer {
        let tcx = self.tcx;
        let mut all_known = true;
        let args = ty::GenericArgs::for_item(tcx, of, |param, _| {
            args[param.index as usize].unwrap_or_else(|| {
                all_known &= matches!(param.kind, ty::GenericParamDefKind::Lifetime);
                tcx.lifetimes.re_erased.into()
            })
        });
        if !all_known {
            // Such as `T` in `impl<I: Iterator<Item = T>, T> Trait for Type<I>`.
            return Answer::Pass;
        }
        let mut sum = Answer::Yes("impl");
        for (clause, _) in tcx.clauses_of(of).instantiate(tcx, args) {
            let clause = clause.skip_norm_wip();
            let next = match clause.kind().skip_binder() {
                ty::ClauseKind::Trait(clause) if clause.has_escaping_bound_vars() => Answer::Pass,
                ty::ClauseKind::Trait(clause) => self.answer(clause.trait_ref, depth + 1),
                ty::ClauseKind::RegionOutlives(_) | ty::ClauseKind::TypeOutlives(_) => Answer::Yes("impl"),
                ty::ClauseKind::ConstArgHasType(..) => Answer::Yes("impl"),
                _ => Answer::Pass,
            };
            sum = both(sum, next);
        }
        sum.because("impl")
    }
}

impl Answer {
    /// The rule for the whole goal counts and not the one for its last part.
    fn because(self, rule: &'static str) -> Answer {
        match self {
            Answer::Yes(_) => Answer::Yes(rule),
            Answer::No(_) => Answer::No(rule),
            Answer::Pass => Answer::Pass,
        }
    }
}

/// A part that fails decides, even if another one is not known.
fn both(one: Answer, other: Answer) -> Answer {
    match (one, other) {
        (Answer::No(rule), _) | (_, Answer::No(rule)) => Answer::No(rule),
        (Answer::Pass, _) | (_, Answer::Pass) => Answer::Pass,
        (Answer::Yes(rule), Answer::Yes(_)) => Answer::Yes(rule),
    }
}

/// Whether the header of an implementation covers these arguments, and with which values for its parameters. Absent if
/// that takes more than comparing structure.
fn matches<'tcx>(
    pattern: impl IntoIterator<Item = ty::GenericArg<'tcx>>,
    asked: impl IntoIterator<Item = ty::GenericArg<'tcx>>,
    found: &mut [Option<ty::GenericArg<'tcx>>],
) -> Option<bool> {
    let mut all = Some(true);
    for (pattern, asked) in pattern.into_iter().zip(asked) {
        match matches_one(pattern, asked, found) {
            Some(true) => {}
            Some(false) => return Some(false),
            None => all = None,
        }
    }
    all
}

fn matches_one<'tcx>(
    pattern: ty::GenericArg<'tcx>,
    asked: ty::GenericArg<'tcx>,
    found: &mut [Option<ty::GenericArg<'tcx>>],
) -> Option<bool> {
    let mut bind = |index: u32| {
        let slot = &mut found[index as usize];
        Some(*slot.get_or_insert(asked) == asked)
    };
    let (pattern, asked) = match (pattern.kind(), asked.kind()) {
        (ty::GenericArgKind::Lifetime(_), _) => return Some(true),
        (ty::GenericArgKind::Const(pattern), ty::GenericArgKind::Const(asked)) => match pattern.kind() {
            ty::ConstKind::Param(param) => return bind(param.index),
            _ if pattern == asked => return Some(true),
            _ => return None,
        },
        (ty::GenericArgKind::Type(pattern), ty::GenericArgKind::Type(asked)) => (pattern, asked),
        _ => return None,
    };
    match (pattern.kind(), asked.kind()) {
        (ty::Param(param), _) => bind(param.index),
        (ty::Alias(..), _) => None,
        (ty::Adt(one, args), ty::Adt(other, others)) => {
            if one == other {
                matches(args, others, found)
            } else {
                Some(false)
            }
        }
        (ty::Ref(_, one, is), ty::Ref(_, other, other_is)) | (ty::RawPtr(one, is), ty::RawPtr(other, other_is)) => {
            if is == other_is { matches_one(one.into(), other.into(), found) } else { Some(false) }
        }
        (ty::Slice(one), ty::Slice(other)) => matches_one(one.into(), other.into(), found),
        (ty::Array(one, len), ty::Array(other, other_len)) => {
            matches([one.into(), len.into()], [other.into(), other_len.into()], found)
        }
        (ty::Tuple(one), ty::Tuple(other)) => {
            let arg = |ty: Ty<'tcx>| ty.into();
            if one.len() == other.len() {
                matches(one.iter().map(arg), other.iter().map(arg), found)
            } else {
                Some(false)
            }
        }
        _ if pattern == asked => Some(true),
        // Something to fill in or to normalize inside of a function pointer or a trait object.
        _ if pattern.has_param() || pattern.has_aliases() => {
            (std::mem::discriminant(&pattern.kind()) != std::mem::discriminant(&asked.kind())).then_some(false)
        }
        _ => Some(false),
    }
}
