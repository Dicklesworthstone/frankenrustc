//! What operations on types demand from regions, read off the structure of the types. For spike K8 (plan §12.10), see
//! [`crate::plans`], which can ask rustc's solver for the same facts.
//!
//! Types stay erased here, and next to a type stands what each of its slots means. Putting arguments into a signature
//! writes down both at once. Most demands follow from declarations: variances, bounds, and what a type is made of. The
//! solver is asked only for clauses about traits and for associated types, if they can have to do with regions, and once
//! for each erased one. When a type exists is decided as in `rustc_trait_selection/src/traits/wf.rs`, and what a signature
//! implies as in `rustc_trait_selection/src/traits/implied_outlives_bounds.rs`. All files of rustc that are named here are
//! meant at 6f5af70d5 (MIT or Apache-2.0).

use std::rc::Rc;

use frc_custody::body::{Call, Outlives, Part, Plan, Pointer, STATIC, Slot, SlotKind, TypeFacts, Variance};
use rustc_abi::{FieldIdx, VariantIdx};
use rustc_attr_ir::lang_items::LangItem;
use rustc_data_structures::fx::{FxHashMap, FxHashSet};
use rustc_data_structures::smallvec::SmallVec;
use rustc_hir::def::DefKind;
use rustc_hir::def_id::{DefId, LocalDefId};
use rustc_infer::infer::outlives::env::RegionBoundPairs;
use rustc_infer::traits::Obligation;
use rustc_middle::ty::{
    self, CallerBoundsIterator, Ty, TyCtxt, TypeFlags, TypeFoldable, TypeFolder, TypeSuperFoldable, TypeSuperVisitable,
    TypeVisitable, TypeVisitableExt, TypeVisitor, Unnormalized, Upcast, fold_regions,
};
use rustc_span::{DUMMY_SP, sym};
use rustc_trait_selection::infer::InferCtxtExt;
use rustc_type_ir::elaborate::elaborate;

mod matching;

use crate::plans::{Demands, Result, Root, Work, regions, says_same, shape};

/// A region that is not behind a `for` of the same type. In an erased type, each one stands for a slot.
const REGIONS: TypeFlags = TypeFlags::HAS_FREE_REGIONS.union(TypeFlags::HAS_RE_ERASED);

/// Slots from here on are regions that only one question knows.
const HIDDEN: usize = 1 << 20;

fn hidden(slot: Slot) -> Option<usize> {
    match slot.kind() {
        SlotKind::Local(n) => (n as usize).checked_sub(HIDDEN),
        SlotKind::Static | SlotKind::Universal(_) => None,
    }
}

/// What a slot of a fact stands for where the fact is used. The hidden ones are counted from `first`.
fn rename(slot: Slot, slots: &[Slot], first: usize) -> Slot {
    match (slot.kind(), hidden(slot)) {
        (_, Some(n)) => Slot::local(HIDDEN + first + n),
        (SlotKind::Local(n), None) => slots[n as usize],
        _ => slot,
    }
}

/// A type without regions, and what stands in its slots.
#[derive(Clone, Debug)]
pub struct Spelled<'tcx> {
    pub ty: Ty<'tcx>,
    pub slots: Vec<Slot>,
}

/// What a question has found out until now.
#[derive(Default)]
pub struct Web<'tcx> {
    /// From references, trait objects, and bounds that say so.
    pub outlives: Vec<Outlives>,
    /// Generic parameters and associated types that have to outlive a region.
    pub types: Vec<(Spelled<'tcx>, Slot)>,
    /// What clauses about traits demand, and associated types when they are replaced.
    pub proven: Plan,
    /// Only what a signature may take for granted is wanted. Clauses about traits add nothing to that, but the types in them
    /// can only be looked up if what stands in `proven` holds.
    pub is_implied: bool,
    hidden: usize,
}

impl<'tcx> Web<'tcx> {
    /// For what a signature may take for granted.
    pub fn implied() -> Self {
        Web { is_implied: true, ..Web::default() }
    }

    /// Slots for regions that only this question knows.
    fn hide(&mut self, count: usize) -> Vec<Slot> {
        let first = HIDDEN + self.hidden;
        self.hidden += count;
        (first..first + count).map(Slot::local).collect()
    }

    fn add_plan(&mut self, plan: &Plan, slots: &[Slot], first: usize) {
        let name = |slot| rename(slot, slots, first);
        self.proven.outlives.extend(plan.outlives.iter().map(|&(longer, shorter)| (name(longer), name(shorter))));
        self.proven.generics.extend(plan.generics.iter().map(|&(generic, region)| (generic, name(region))));
        self.proven.is_impossible |= plan.is_impossible;
    }

    /// Puts in what an associated type stands for. The slots are its own.
    fn add_normal(&mut self, normal: &Normal<'tcx>, slots: &[Slot]) -> Spelled<'tcx> {
        let first = self.hidden;
        self.hidden += normal.hidden;
        self.add_plan(&normal.plan, slots, first);
        let own = normal.spelled.slots.iter().map(|&slot| rename(slot, slots, first)).collect();
        Spelled { ty: normal.spelled.ty, slots: own }
    }

    fn add(&mut self, other: &Self, slots: &[Slot]) {
        let first = self.hidden;
        self.hidden += other.hidden;
        let name = |slot| rename(slot, slots, first);
        self.outlives.extend(other.outlives.iter().map(|&(longer, shorter)| (name(longer), name(shorter))));
        self.types.extend(other.types.iter().map(|(spelled, region)| {
            let slots = spelled.slots.iter().map(|&slot| name(slot)).collect();
            (Spelled { ty: spelled.ty, slots }, name(*region))
        }));
        self.add_plan(&other.proven, slots, first);
    }
}

/// The bounds around a function.
#[derive(Default)]
pub struct Given<'tcx> {
    /// Those without regions.
    closed: FxHashSet<ty::Binder<'tcx, ty::ClauseKind<'tcx>>>,
    /// For each trait, those about it.
    traits: FxHashMap<DefId, Vec<ty::PolyTraitRef<'tcx>>>,
    /// For each associated type, those that say what it stands for.
    types: FxHashMap<DefId, Vec<ty::Binder<'tcx, ty::ProjectionClause<'tcx>>>>,
}

/// The bounds of an item and of those around it.
#[derive(Default)]
pub struct Bounds<'tcx> {
    /// They say which regions something has to outlive.
    outlives: Vec<ty::Clause<'tcx>>,
    /// The same for what the supertraits of an `impl` promise. Associated types do not need it.
    promised: Vec<ty::Clause<'tcx>>,
    /// Parameters that need a size.
    sized: Vec<u32>,
    others: Vec<ty::Clause<'tcx>>,
}

/// What an associated type stands for. The slots are those of the associated type, or hidden.
#[derive(Debug)]
pub struct Normal<'tcx> {
    spelled: Spelled<'tcx>,
    plan: Plan,
    hidden: usize,
}

/// How many slots there are in a part of an erased type.
pub fn count<'tcx>(of: impl TypeVisitable<TyCtxt<'tcx>>) -> usize {
    struct Counter(usize);
    impl<'tcx> TypeVisitor<TyCtxt<'tcx>> for Counter {
        type Result = ();

        fn visit_region(&mut self, region: ty::Region<'tcx>) {
            self.0 += usize::from(!region.is_bound());
        }

        fn visit_ty(&mut self, ty: Ty<'tcx>) {
            if ty.has_type_flags(REGIONS) {
                ty.super_visit_with(self);
            }
        }
    }
    let mut counter = Counter(0);
    if of.has_type_flags(REGIONS) {
        of.visit_with(&mut counter);
    }
    counter.0
}

/// Takes the slots of the next part off the front.
fn take<'s, 'tcx>(slots: &mut &'s [Slot], part: impl TypeVisitable<TyCtxt<'tcx>>) -> &'s [Slot] {
    let (own, rest) = slots.split_at(count(part));
    *slots = rest;
    own
}

/// The arguments of an item, and what stands in their slots.
struct Args<'a, 'tcx> {
    args: ty::GenericArgs<'tcx>,
    /// Where the slots of each argument start.
    starts: SmallVec<[usize; 6]>,
    slots: &'a [Slot],
}

impl<'a, 'tcx> Args<'a, 'tcx> {
    fn new(args: ty::GenericArgs<'tcx>, slots: &'a [Slot]) -> Self {
        let mut starts = SmallVec::with_capacity(args.len());
        let mut next = 0;
        for arg in args {
            starts.push(next);
            next += if slots.is_empty() { 0 } else { count(arg) };
        }
        debug_assert_eq!(next, slots.len());
        Args { args, starts, slots }
    }

    fn slots(&self, n: usize) -> &'a [Slot] {
        &self.slots[self.starts[n]..self.starts.get(n + 1).copied().unwrap_or(self.slots.len())]
    }

    /// What a region in the declaration of the item stands for. Nothing if it is behind a `for`.
    fn region(&self, region: ty::Region<'tcx>) -> Option<Slot> {
        match region.kind() {
            ty::ReStatic => Some(STATIC),
            ty::ReEarlyParam(param) => self.slots(param.index as usize).first().copied(),
            _ => None,
        }
    }

    fn types(&self) -> impl Iterator<Item = (Ty<'tcx>, &'a [Slot])> {
        self.args.iter().enumerate().filter_map(|(n, arg)| Some((arg.as_type()?, self.slots(n))))
    }
}

/// The types in the type of a coroutine that are its own.
pub struct CoroutineParts<'tcx> {
    pub resumes_with: Spelled<'tcx>,
    pub yields: Spelled<'tcx>,
    pub returns: Spelled<'tcx>,
    /// A tuple.
    pub captured: Spelled<'tcx>,
}

/// Takes the type of a coroutine apart, whose slots are given. They come last in its arguments.
pub fn coroutine_parts<'tcx>(coroutine: Ty<'tcx>, slots: &[Slot]) -> CoroutineParts<'tcx> {
    let ty::Coroutine(_, args) = coroutine.kind() else { unreachable!("not a coroutine") };
    let args = Args::new(args, slots);
    let mut last =
        (0..args.args.len()).rev().map(|n| Spelled { ty: args.args.type_at(n), slots: args.slots(n).to_vec() });
    let mut next = || last.next().expect("a coroutine has all of these");
    let (captured, returns, yields, resumes_with) = (next(), next(), next(), next());
    CoroutineParts { resumes_with, yields, returns, captured }
}

/// What the regions and parameters in a declaration stand for.
#[derive(Clone, Copy, Default)]
struct Names<'a, 'tcx> {
    /// Without arguments, parameters stand for themselves.
    args: Option<&'a Args<'a, 'tcx>>,
    /// The regions that a signature binds itself.
    late: &'a [Slot],
    /// For a type that is erased already, what stands in its slots.
    erased: &'a [Slot],
}

/// Puts arguments into a declaration, replaces associated types, erases all regions, and writes down what they were.
struct Speller<'a, 'n, 'p, 'tcx> {
    root: &'a mut Root<'p, 'tcx>,
    web: &'a mut Web<'tcx>,
    names: &'a mut Names<'n, 'tcx>,
    depth: ty::DebruijnIndex,
    slots: Vec<Slot>,
    /// All associated types that came up, with their arguments.
    aliases: Vec<Spelled<'tcx>>,
    /// A region from behind a `for` has come in with the arguments.
    escapes: bool,
    fault: Option<String>,
}

impl<'tcx> TypeFolder<TyCtxt<'tcx>> for Speller<'_, '_, '_, 'tcx> {
    fn cx(&self) -> TyCtxt<'tcx> {
        self.root.tcx
    }

    fn fold_binder<T: TypeFoldable<TyCtxt<'tcx>>>(&mut self, of: ty::Binder<'tcx, T>) -> ty::Binder<'tcx, T> {
        self.depth.shift_in(1);
        let of = of.super_fold_with(self);
        self.depth.shift_out(1);
        of
    }

    fn fold_region(&mut self, region: ty::Region<'tcx>) -> ty::Region<'tcx> {
        let slot = match region.kind() {
            ty::ReBound(ty::BoundVarIndexKind::Bound(depth), bound) if depth == self.depth => {
                match self.names.late.get(bound.var.as_usize()) {
                    Some(&slot) => slot,
                    None => return region,
                }
            }
            ty::ReBound(..) => return region,
            ty::ReErased => match self.names.erased.split_first() {
                Some((&slot, rest)) => {
                    self.names.erased = rest;
                    slot
                }
                None => {
                    self.fault = Some("a declaration with erased regions".into());
                    return region;
                }
            },
            _ => match self.names.args.map_or_else(|| self.root.named(region), |args| args.region(region)) {
                Some(slot) => slot,
                None => {
                    self.escapes = true;
                    return region;
                }
            },
        };
        self.slots.push(slot);
        self.root.tcx.lifetimes.re_erased
    }

    fn fold_ty(&mut self, ty: Ty<'tcx>) -> Ty<'tcx> {
        let changing = TypeFlags::HAS_ALIAS
            | REGIONS
            | if self.names.args.is_none() { TypeFlags::empty() } else { TypeFlags::HAS_PARAM }
            | if self.names.late.is_empty() { TypeFlags::empty() } else { TypeFlags::HAS_RE_BOUND };
        if !ty.has_type_flags(changing) {
            return ty;
        }
        match ty.kind() {
            ty::Param(param) => {
                let Some(args) = self.names.args else { return ty };
                let n = param.index as usize;
                let ty = args.args[n].expect_ty();
                self.escapes |= ty.has_escaping_bound_vars();
                self.slots.extend_from_slice(args.slots(n));
                ty
            }
            ty::Alias(..) => {
                let first = self.slots.len();
                let alias = ty.super_fold_with(self);
                if self.escapes || self.fault.is_some() {
                    return ty;
                }
                if alias.has_escaping_bound_vars() {
                    self.fault = Some("an associated type behind a `for`".into());
                    return ty;
                }
                let alias = self.root.erased(alias);
                if self.names.args.is_none() && matches!(alias.kind(), ty::Alias(ty::IsRigid::Yes, _)) {
                    // Where parameters stand for themselves, it stays what it is.
                    self.aliases.push(Spelled { ty: alias, slots: self.slots[first..].to_vec() });
                    return alias;
                }
                let own = self.slots.split_off(first);
                match self.root.normal(alias) {
                    Ok(normal) => {
                        let spelled = self.web.add_normal(&normal, &own);
                        self.slots.extend(spelled.slots);
                        self.aliases.push(Spelled { ty: alias, slots: own });
                        spelled.ty
                    }
                    Err(why) => {
                        self.fault = Some(why);
                        ty
                    }
                }
            }
            _ => ty.super_fold_with(self),
        }
    }

    fn fold_const(&mut self, value: ty::Const<'tcx>) -> ty::Const<'tcx> {
        match (value.kind(), self.names.args) {
            (ty::ConstKind::Param(param), Some(args)) => {
                let n = param.index as usize;
                self.slots.extend_from_slice(args.slots(n));
                args.args[n].expect_const()
            }
            (ty::ConstKind::Alias(..), _) => {
                self.fault = Some("a constant in a type that has to be computed".into());
                value
            }
            _ => value.super_fold_with(self),
        }
    }
}

/// Something erased, the regions in its slots, and the associated types that stood in it before they were settled.
type Written<'tcx, T> = (T, Vec<Slot>, Vec<Spelled<'tcx>>);

impl<'tcx> Root<'_, 'tcx> {
    /// Puts arguments into a declaration. The result is erased. `None` if it mentions a region from behind a `for`.
    fn spell<T: TypeFoldable<TyCtxt<'tcx>>>(
        &mut self,
        web: &mut Web<'tcx>,
        of: T,
        names: &mut Names<'_, 'tcx>,
    ) -> Result<Option<Written<'tcx, T>>> {
        let mut speller = Speller {
            root: self,
            web,
            names,
            depth: ty::INNERMOST,
            slots: Vec::new(),
            aliases: Vec::new(),
            escapes: false,
            fault: None,
        };
        let of = of.fold_with(&mut speller);
        let Speller { slots, aliases, escapes, fault, .. } = speller;
        if escapes {
            return Ok(None);
        }
        if let Some(why) = fault {
            return Err(why);
        }
        let has_binder = of.has_type_flags(TypeFlags::HAS_BINDER_VARS);
        let of = if has_binder { self.tcx.erase_and_anonymize_regions(of) } else { of };
        Ok(Some((of, slots, aliases)))
    }

    /// Spells a type of a signature, and adds what has to hold for it to exist, also as it is written.
    fn spell_formed(
        &mut self,
        web: &mut Web<'tcx>,
        ty: Ty<'tcx>,
        names: &mut Names<'_, 'tcx>,
    ) -> Result<Spelled<'tcx>> {
        let spelled = self.spell(web, ty, names)?;
        let (ty, slots, aliases) = spelled.ok_or("a signature with a region from behind a `for`")?;
        self.formed(web, ty, &slots)?;
        for alias in aliases {
            self.formed(web, alias.ty, &alias.slots)?;
        }
        Ok(Spelled { ty, slots })
    }

    /// The types of a signature in the place where it is declared, where parameters stand for themselves. `late` are the
    /// regions that the signature binds, `erased` those that stand in the slots of types that are erased already.
    pub fn own_types(
        &mut self,
        web: &mut Web<'tcx>,
        types: impl IntoIterator<Item = Ty<'tcx>>,
        late: &[Slot],
        erased: &[Slot],
    ) -> Result<Vec<Spelled<'tcx>>> {
        let mut names = Names { args: None, late, erased };
        let types = types.into_iter().map(|ty| self.spell_formed(web, ty, &mut names)).collect::<Result<Vec<_>>>()?;
        self.has_no_exception(web, types.iter().map(|spelled| spelled.ty))?;
        Ok(types)
    }

    /// rustc lets `ParamSet` of the crate `bevy_ecs` imply what looking up the types in its bounds demands. Everywhere else
    /// that has to be proven. The solver knows this exception, so it is asked for such a signature.
    fn has_no_exception(&self, web: &Web<'tcx>, types: impl IntoIterator<Item = Ty<'tcx>>) -> Result<()> {
        if web.proven.is_empty() {
            return Ok(());
        }
        for mut ty in types {
            while let ty::Ref(_, to, _) = ty.kind() {
                ty = to;
            }
            if let ty::Adt(adt, _) = ty.kind()
                && self.tcx.item_name(adt.did()) == sym::ParamSet
                && self.tcx.crate_name(adt.did().krate) == sym::bevy_ecs
            {
                return Err("a signature with the `ParamSet` of `bevy_ecs`".into());
            }
        }
        Ok(())
    }

    /// Adds what the types of an `impl` or a trait let each of its items take for granted. Unlike in a signature, only what
    /// an associated type stands for counts here, and not how it is written.
    pub fn around(&mut self, web: &mut Web<'tcx>, item: LocalDefId) -> Result<()> {
        let key = (item, self.env);
        if !self.planner.around.contains_key(&key) {
            let mut own = Web::implied();
            for &(ty, _) in self.tcx.assumed_wf_types(item) {
                let spelled = self.spell(&mut own, ty, &mut Names::default())?;
                let (ty, slots, _) = spelled.ok_or("an `impl` with a region from behind a `for`")?;
                self.formed(&mut own, ty, &slots)?;
                self.has_no_exception(&own, [ty])?;
            }
            self.planner.around.insert(key, own);
        }
        // The lifetime parameters of the `impl` come first in the signature of each function.
        web.add(&self.planner.around[&key], &[]);
        Ok(())
    }

    /// What the bounds of the function demand when a closure in it proves them again. They are given, but the types in them
    /// are looked up there, and that may only be possible if two lifetimes are the same.
    pub fn own_bounds(&mut self) -> Result<Plan> {
        let item = self.def.to_def_id();
        let args = self.tcx.erase_and_anonymize_regions(ty::GenericArgs::identity_for_item(self.tcx, item));
        let slots: Vec<_> = (0..self.early.len()).map(Slot::universal).collect();
        let mut web = Web::default();
        self.nominal(&mut web, item, &Args::new(args, &slots))?;
        self.finish(web)
    }

    /// The region of the signature that a slot stands for.
    pub fn region(&self, slot: Slot) -> Result<ty::Region<'tcx>> {
        match slot.kind() {
            SlotKind::Static => Ok(self.tcx.lifetimes.re_static),
            SlotKind::Universal(n) => Ok(self.universals[n as usize]),
            SlotKind::Local(_) => Err("a type with regions of its own".into()),
        }
    }

    /// Puts the regions of the signature back into a type.
    pub fn with_regions(&self, of: &Spelled<'tcx>) -> Result<Ty<'tcx>> {
        let mut regions = of.slots.iter().map(|&slot| self.region(slot)).collect::<Result<Vec<_>>>()?.into_iter();
        Ok(fold_regions(self.tcx, of.ty, |_, _| regions.next().expect("each region has a slot")))
    }

    /// Whether the program wrote something in the signature of a closure that the types alone do not say.
    pub fn writes_regions(&self, closure: LocalDefId) -> bool {
        #[derive(Default)]
        struct Regions<'tcx> {
            seen: FxHashSet<ty::Region<'tcx>>,
            is_repeated: bool,
        }
        impl<'tcx> TypeVisitor<TyCtxt<'tcx>> for Regions<'tcx> {
            type Result = ();

            fn visit_region(&mut self, region: ty::Region<'tcx>) {
                self.is_repeated |= !region.is_bound() || !self.seen.insert(region);
            }
        }
        let mut regions = Regions::default();
        let written = self.tcx.closure_user_provided_sig(closure).value;
        written.visit_with(&mut regions);
        regions.is_repeated || written.has_aliases()
    }

    /// What an associated type stands for. It is erased, and there are no others in its arguments.
    fn normal(&mut self, alias: Ty<'tcx>) -> Result<Rc<Normal<'tcx>>> {
        let key = self.key(alias.has_param(), alias);
        if let Some(known) = self.planner.normals.get(&key) {
            return known.clone();
        }
        self.planner.normals.insert(key, Err("an associated type that needs itself".into()));
        let ask = |this: &mut Self| {
            let marked = this.marked(alias);
            let mut slots = regions(this.tcx, marked);
            let (ty, demands) =
                this.solve(|ocx, cause| Ok(ocx.normalize(cause, this.env, Unnormalized::new_wip(marked))))?;
            let len = slots.len();
            slots.extend(regions(this.tcx, ty).into_iter().filter(|&region| this.named(region).is_none()));
            let mut seen = FxHashSet::default();
            slots.retain(|&slot| seen.insert(slot));
            let name = |slot: Slot| match slot.kind() {
                SlotKind::Local(n) if n as usize >= len => Slot::local(HIDDEN + n as usize - len),
                _ => slot,
            };
            let mut plan = this.plan(&slots, &demands)?;
            plan.outlives = plan.outlives.into_iter().map(|(one, other)| (name(one), name(other))).collect();
            plan.generics = plan.generics.into_iter().map(|(generic, region)| (generic, name(region))).collect();
            let place = |region| slots.iter().position(|&slot| slot == region).map(Slot::local);
            let own = regions(this.tcx, ty)
                .into_iter()
                .map(|region| place(region).map(name).or_else(|| this.named(region)))
                .collect::<Option<_>>()
                .ok_or("a type with regions of its own")?;
            let spelled = Spelled { ty: this.erased(ty), slots: own };
            Ok(Rc::new(Normal { spelled, plan, hidden: slots.len() - len }))
        };
        let (made, time) = self.spend(Work::Normals, |this| {
            let is_same = |this: &mut Self, one: &Rc<Normal<'tcx>>, other: &Rc<Normal<'tcx>>| {
                this.is_same_normal(count(alias), one, other)
            };
            this.derive("associated type", &alias, |this| this.normal_from_structure(alias), ask, is_same)
        });
        self.note(Work::Normals, key, time, alias.has_erased_regions());
        self.planner.normals.insert(key, made.clone());
        made
    }

    /// What a clause about a trait demands from the regions in it. It is erased.
    fn proven(&mut self, clause: ty::Clause<'tcx>) -> Result<Rc<Plan>> {
        let key = self.key(clause.has_param(), clause);
        let has_slots = clause.has_erased_regions();
        self.planner.asked[Work::Clauses as usize] += u64::from(has_slots);
        if let Some(known) = self.planner.clauses.get(&key) {
            return known.clone();
        }
        self.planner.clauses.insert(key, Err("a clause that needs itself".into()));
        let ask = |this: &mut Self| {
            let marked = fold_regions(this.tcx, clause, |_, _| this.variable());
            let ((), demands) = this.solve(|ocx, cause| {
                ocx.register_obligation(Obligation::new(this.tcx, cause.clone(), this.env, marked));
                Ok(())
            })?;
            this.plan(&regions(this.tcx, marked), &demands)
        };
        let (made, time) = self.spend(Work::Clauses, |this| {
            let read = |this: &mut Self| this.clause_from_structure(clause);
            this.derive("clause", &clause, read, ask, |_, one, other| says_same(one, other)).map(Rc::new)
        });
        let has_regions = has_slots || made.as_ref().is_ok_and(|plan| !plan.is_empty());
        self.note(Work::Clauses, key, time, has_regions);
        self.planner.clauses.insert(key, made.clone());
        made
    }

    /// What it takes for an associated type to outlive a region, whose slot comes last.
    fn longer(&mut self, alias: Ty<'tcx>) -> Result<Rc<Plan>> {
        let key = self.key(alias.has_param(), alias);
        if let Some(known) = self.planner.longer.get(&key) {
            return known.clone();
        }
        let marked = self.marked(alias);
        let region = self.variable();
        let mut demands = Demands::default();
        self.type_outlives(&mut demands, marked, region, &RegionBoundPairs::default());
        let mut slots = regions(self.tcx, marked);
        slots.push(region);
        let made = self.plan(&slots, &demands).map(Rc::new);
        self.planner.longer.insert(key, made.clone());
        made
    }

    fn given(&mut self) -> Rc<Given<'tcx>> {
        let (tcx, env) = (self.tcx, self.env);
        let made = self.planner.given.entry(env).or_insert_with(|| {
            let mut given = Given::default();
            for clause in env.caller_bounds().all_clauses(tcx).iter() {
                let has_own_bounds = match clause.skip_binder() {
                    // An associated type with parameters may have bounds that must hold wherever it is used.
                    ty::ClauseKind::Projection(bound) => !tcx.generics_of(bound.def_id()).is_own_empty(),
                    _ => false,
                };
                if !clause.has_free_regions() && !has_own_bounds {
                    given.closed.insert(tcx.erase_and_anonymize_regions(clause));
                }
                match clause.skip_binder() {
                    ty::ClauseKind::Trait(bound) if bound.polarity == ty::ClausePolarity::Positive => {
                        given.traits.entry(bound.def_id()).or_default().push(clause.rebind(bound.trait_ref));
                    }
                    ty::ClauseKind::Projection(bound) => {
                        given.types.entry(bound.def_id()).or_default().push(clause.rebind(bound));
                    }
                    _ => {}
                }
            }
            Rc::new(given)
        });
        made.clone()
    }

    fn is_about_sizes(&self, clause: ty::Clause<'tcx>) -> bool {
        let sizes = [LangItem::Sized, LangItem::MetaSized, LangItem::PointeeSized];
        let item = clause.as_trait_clause().and_then(|bound| self.tcx.as_lang_item(bound.def_id()));
        item.is_some_and(|item| sizes.contains(&item))
    }

    /// Adds what a bound of a declaration demands.
    fn clause(&mut self, web: &mut Web<'tcx>, clause: ty::Clause<'tcx>, args: &Args<'_, 'tcx>) -> Result<()> {
        let mut names = Names { args: Some(args), ..Names::default() };
        let Some((clause, slots, _)) = self.spell(web, clause, &mut names)? else { return Ok(()) };
        // The bounds around the function say the same, so there is nothing to prove.
        if slots.is_empty() && self.given().closed.contains(&clause.kind()) {
            return Ok(());
        }
        if self.is_about_sizes(clause) {
            let has_demands = match clause.as_trait_clause().and_then(|bound| bound.no_bound_vars()) {
                Some(bound) if self.tcx.is_lang_item(bound.def_id(), LangItem::Sized) => {
                    self.size_has_demands(bound.self_ty())
                }
                _ => !slots.is_empty() && clause.has_aliases(),
            };
            if !has_demands {
                return Ok(());
            }
        }
        let plan = self.proven(clause)?;
        web.add_plan(&plan, &slots, 0);
        Ok(())
    }

    /// Adds what a bound demands that says what has to outlive a region.
    fn outlives_clause(&mut self, web: &mut Web<'tcx>, clause: ty::Clause<'tcx>, args: &Args<'_, 'tcx>) -> Result<()> {
        match clause.kind().no_bound_vars() {
            Some(ty::ClauseKind::RegionOutlives(ty::OutlivesClause(longer, shorter))) => {
                web.outlives.extend(args.region(longer).zip(args.region(shorter)));
            }
            Some(ty::ClauseKind::TypeOutlives(ty::OutlivesClause(ty, region))) => {
                let mut names = Names { args: Some(args), ..Names::default() };
                if let Some(region) = args.region(region)
                    && let Some((ty, slots, _)) = self.spell(web, ty, &mut names)?
                {
                    self.outlive(web, ty, &slots, region)?;
                }
            }
            _ if web.is_implied => {}
            _ => self.clause(web, clause, args)?,
        }
        Ok(())
    }

    fn bounds_of(&mut self, item: DefId) -> Rc<Bounds<'tcx>> {
        if let Some(known) = self.planner.bounds.get(&item) {
            return known.clone();
        }
        let mut bounds = Bounds::default();
        if matches!(self.tcx.def_kind(item), DefKind::Impl { of_trait: true }) {
            let promised = self.tcx.impl_super_outlives(item).instantiate_identity().skip_norm_wip();
            bounds.promised.extend(promised);
        }
        let mut next = Some(item);
        while let Some(item) = next {
            let clauses = self.tcx.clauses_of(item);
            for &(clause, _) in clauses.clauses {
                match clause.kind().skip_binder() {
                    ty::ClauseKind::RegionOutlives(_) | ty::ClauseKind::TypeOutlives(_) => bounds.outlives.push(clause),
                    ty::ClauseKind::ConstArgHasType(..)
                    | ty::ClauseKind::ConstEvaluatable(_)
                    | ty::ClauseKind::HostEffect(_)
                    | ty::ClauseKind::UnstableFeature(_) => {}
                    ty::ClauseKind::Trait(bound) if self.is_about_sizes(clause) => match bound.self_ty().kind() {
                        ty::Param(param) if self.tcx.is_lang_item(bound.def_id(), LangItem::Sized) => {
                            bounds.sized.push(param.index);
                        }
                        // `?Sized` says nothing about regions.
                        ty::Param(_) => {}
                        _ => bounds.others.push(clause),
                    },
                    // These hold for every type that type checking lets through, whatever its regions are.
                    ty::ClauseKind::Trait(bound)
                        if matches!(
                            self.tcx.as_lang_item(bound.def_id()),
                            Some(LangItem::Destruct | LangItem::Tuple | LangItem::FnPtrTrait)
                        ) => {}
                    _ => bounds.others.push(clause),
                }
            }
            next = clauses.parent;
        }
        let bounds = Rc::new(bounds);
        self.planner.bounds.insert(item, bounds.clone());
        bounds
    }

    /// Adds what the bounds of an item demand from its arguments.
    fn nominal(&mut self, web: &mut Web<'tcx>, item: DefId, args: &Args<'_, 'tcx>) -> Result<()> {
        let bounds = self.bounds_of(item);
        for &clause in &bounds.outlives {
            self.outlives_clause(web, clause, args)?;
        }
        if web.is_implied {
            // Whether these hold is not asked here. But the associated types in them are looked up, and what that takes has
            // to be proven, such as the bounds of an `impl`.
            for clause in bounds.others.iter().filter(|clause| clause.has_aliases()) {
                self.spell(web, *clause, &mut Names { args: Some(args), ..Names::default() })?;
            }
            return Ok(());
        }
        for &param in &bounds.sized {
            self.has_size(web, args.args[param as usize].expect_ty(), args.slots(param as usize))?;
        }
        for &clause in &bounds.others {
            self.clause(web, clause, args)?;
        }
        Ok(())
    }

    /// Adds what it takes for a type to have a size.
    fn has_size(&mut self, web: &mut Web<'tcx>, ty: Ty<'tcx>, slots: &[Slot]) -> Result<()> {
        if !web.is_implied && !ty.has_escaping_bound_vars() && self.size_has_demands(ty) {
            let item = self.tcx.require_lang_item(LangItem::Sized, DUMMY_SP);
            let plan = self.proven(ty::TraitRef::new(self.tcx, item, [ty]).upcast(self.tcx))?;
            web.add_plan(&plan, slots, 0);
        }
        Ok(())
    }

    fn all_formed(&mut self, web: &mut Web<'tcx>, args: &Args<'_, 'tcx>) -> Result<()> {
        args.types().try_for_each(|(ty, slots)| self.formed(web, ty, slots))
    }

    /// Adds what has to hold for a type to exist. Even one without regions and parameters may be impossible, because of a
    /// bound such as `for<'a> &'a T: 'static`.
    pub fn formed(&mut self, web: &mut Web<'tcx>, ty: Ty<'tcx>, slots: &[Slot]) -> Result<()> {
        if web.is_implied && slots.is_empty() && !ty.has_param() {
            return Ok(());
        }
        let mut rest = slots;
        match ty.kind() {
            ty::Ref(region, to, _) => {
                if !region.is_bound() {
                    rest = &slots[1..];
                    if !to.has_escaping_bound_vars() {
                        self.outlive(web, to, rest, slots[0])?;
                    }
                }
                self.formed(web, to, rest)?;
            }
            ty::RawPtr(to, _) | ty::Pat(to, _) => self.formed(web, to, take(&mut rest, to))?,
            ty::Slice(to) | ty::Array(to, _) => {
                let slots = take(&mut rest, to);
                self.has_size(web, to, slots)?;
                self.formed(web, to, slots)?;
            }
            ty::Tuple(parts) => {
                for (n, part) in (1..).zip(parts) {
                    let slots = take(&mut rest, part);
                    if n < parts.len() {
                        self.has_size(web, part, slots)?;
                    }
                    self.formed(web, part, slots)?;
                }
            }
            ty::Adt(adt, args) if ty.has_escaping_bound_vars() => {
                let args = Args::new(args, slots);
                self.nominal(web, adt.did(), &args)?;
                self.all_formed(web, &args)?;
            }
            ty::Adt(adt, args) => {
                let key = (self.key(ty.has_param(), ty), web.is_implied);
                let known = match self.planner.formed.get(&key) {
                    Some(known) => known.clone(),
                    None => {
                        let mut own = Web { is_implied: web.is_implied, ..Web::default() };
                        let slots: Vec<_> = (0..slots.len()).map(Slot::local).collect();
                        let args = Args::new(args, &slots);
                        let made = self.nominal(&mut own, adt.did(), &args);
                        let made = made.and_then(|()| self.all_formed(&mut own, &args)).map(|()| Rc::new(own));
                        self.planner.formed.insert(key, made.clone());
                        made
                    }
                };
                web.add(&*known?, slots);
            }
            ty::Alias(_, alias) => {
                let (ty::Projection { def_id } | ty::Opaque { def_id } | ty::Free { def_id }) = alias.kind else {
                    return Err("an associated type of an inherent `impl`".into());
                };
                let args = Args::new(alias.args, slots);
                self.nominal(web, def_id, &args)?;
                self.all_formed(web, &args)?;
            }
            ty::FnDef(item, args) => {
                let args = Args::new(args.skip_binder(), slots);
                self.nominal(web, item, &args)?;
                self.all_formed(web, &args)?;
                let output = self.tcx.fn_sig(item).instantiate_identity().skip_norm_wip().output().skip_binder();
                let mut names = Names { args: Some(&args), ..Names::default() };
                self.spell_formed(web, output, &mut names)?;
            }
            ty::Closure(item, args) => {
                let args = Args::new(args, slots);
                self.nominal(web, item, &args)?;
                // As in rustc, the signature need not make sense without the bounds that it implies.
                let (captured, slots) = args.types().last().expect("a closure has captured something");
                self.formed(web, captured, slots)?;
            }
            ty::Coroutine(item, args) => {
                let args = Args::new(args, slots);
                self.nominal(web, item, &args)?;
                self.all_formed(web, &args)?;
            }
            ty::FnPtr(types, _) => {
                for ty in types.skip_binder().inputs_and_output {
                    self.formed(web, ty, take(&mut rest, ty))?;
                }
            }
            ty::Dynamic(parts, region) => {
                let own = slots.last().filter(|_| !region.is_bound() && !parts.has_escaping_bound_vars());
                for part in parts {
                    match part.skip_binder() {
                        ty::ExistentialPredicate::Trait(bound) => {
                            let args = Args::new(bound.args, take(&mut rest, bound.args));
                            for bound in own.iter().flat_map(|_| self.object_bounds(bound.def_id)) {
                                let bound = match bound.kind() {
                                    // The type itself is no argument here.
                                    ty::ReEarlyParam(param) => args.slots(param.index as usize - 1).first().copied(),
                                    _ => Some(STATIC),
                                };
                                web.outlives.extend(own.copied().zip(bound));
                            }
                            self.all_formed(web, &args)?;
                        }
                        ty::ExistentialPredicate::Projection(bound) => {
                            self.all_formed(web, &Args::new(bound.args, take(&mut rest, bound.args)))?;
                            if let Some(ty) = bound.term.as_type() {
                                self.formed(web, ty, take(&mut rest, ty))?;
                            }
                        }
                        ty::ExistentialPredicate::AutoTrait(_) => {}
                    }
                }
            }
            ty::Bool | ty::Char | ty::Int(_) | ty::Uint(_) | ty::Float(_) | ty::Str | ty::Never => {}
            ty::Param(_) | ty::Foreign(_) => {}
            _ => return Err(format!("a rare type: {ty:?}")),
        }
        Ok(())
    }

    /// The regions that a trait and those above it promise to be outlived by every type that implements it.
    fn object_bounds(&mut self, item: DefId) -> Vec<ty::Region<'tcx>> {
        let tcx = self.tcx;
        let bounds = self.planner.objects.entry(item).or_insert_with(|| {
            let own: ty::Clause<'tcx> = ty::TraitRef::identity(tcx, item).upcast(tcx);
            let bound = |clause: ty::Clause<'tcx>| match clause.kind().skip_binder() {
                ty::ClauseKind::TypeOutlives(ty::OutlivesClause(ty, region)) => {
                    (ty == tcx.types.self_param && !region.is_bound()).then_some(region)
                }
                _ => None,
            };
            elaborate(tcx, [own]).filter_map(bound).collect()
        });
        bounds.clone()
    }

    /// Adds what it takes for a type to outlive a region, as in `rustc_type_ir/src/outlives.rs`.
    fn outlive(&mut self, web: &mut Web<'tcx>, ty: Ty<'tcx>, slots: &[Slot], region: Slot) -> Result<()> {
        if slots.is_empty() && !ty.has_param() {
            return Ok(());
        }
        let mut rest = slots;
        match ty.kind() {
            ty::Param(_) => web.types.push((Spelled { ty, slots: Vec::new() }, region)),
            ty::Alias(..) if ty.has_escaping_bound_vars() => return Err("an associated type behind a `for`".into()),
            ty::Alias(..) => web.types.push((Spelled { ty, slots: slots.to_vec() }, region)),
            // The regions in the arguments of a function do not count.
            ty::FnDef(_, args) => {
                for (ty, slots) in Args::new(args.skip_binder(), slots).types() {
                    self.outlive(web, ty, slots, region)?;
                }
            }
            ty::Closure(_, args) => {
                let args = Args::new(args, slots);
                let (captured, slots) = args.types().last().expect("a closure has captured something");
                self.outlive(web, captured, slots, region)?;
            }
            ty::Coroutine(..) => {
                // It may keep what it was resumed with.
                let CoroutineParts { resumes_with, captured, .. } = coroutine_parts(ty, slots);
                self.outlive(web, captured.ty, &captured.slots, region)?;
                self.outlive(web, resumes_with.ty, &resumes_with.slots, region)?;
            }
            ty::Ref(own, to, _) => {
                if !own.is_bound() {
                    web.outlives.push((slots[0], region));
                    rest = &slots[1..];
                }
                self.outlive(web, to, rest, region)?;
            }
            ty::RawPtr(to, _) | ty::Slice(to) | ty::Array(to, _) | ty::Pat(to, _) => {
                self.outlive(web, to, take(&mut rest, to), region)?;
            }
            ty::Tuple(parts) => {
                for part in parts {
                    self.outlive(web, part, take(&mut rest, part), region)?;
                }
            }
            ty::Adt(_, args) => self.args_outlive(web, args, slots, region)?,
            ty::FnPtr(types, _) => {
                for ty in types.skip_binder().inputs_and_output {
                    self.outlive(web, ty, take(&mut rest, ty), region)?;
                }
            }
            ty::Dynamic(parts, own) => {
                for part in parts {
                    let (args, term) = match part.skip_binder() {
                        ty::ExistentialPredicate::Trait(bound) => (bound.args, None),
                        ty::ExistentialPredicate::Projection(bound) => (bound.args, bound.term.as_type()),
                        ty::ExistentialPredicate::AutoTrait(_) => continue,
                    };
                    self.args_outlive(web, args, take(&mut rest, args), region)?;
                    if let Some(ty) = term {
                        self.outlive(web, ty, take(&mut rest, ty), region)?;
                    }
                }
                if !own.is_bound() {
                    web.outlives.extend(rest.iter().map(|&slot| (slot, region)));
                }
            }
            _ => return Err(format!("a rare type: {ty:?}")),
        }
        Ok(())
    }

    fn args_outlive(
        &mut self,
        web: &mut Web<'tcx>,
        args: ty::GenericArgs<'tcx>,
        slots: &[Slot],
        region: Slot,
    ) -> Result<()> {
        let args = Args::new(args, slots);
        for (n, arg) in args.args.iter().enumerate() {
            match arg.as_type() {
                Some(ty) => self.outlive(web, ty, args.slots(n), region)?,
                None => web.outlives.extend(args.slots(n).iter().map(|&slot| (slot, region))),
            }
        }
        Ok(())
    }

    /// Says everything in terms of regions and generic parameters. Hidden regions stay.
    fn settle(&mut self, web: Web<'tcx>) -> Result<Plan> {
        let Web { mut outlives, types, mut proven, .. } = web;
        for (Spelled { ty, mut slots }, region) in types {
            if matches!(ty.kind(), ty::Param(_)) {
                proven.generics.push((self.generic(ty), region));
                continue;
            }
            slots.push(region);
            let plan = self.longer(ty)?;
            let name = |slot| rename(slot, &slots, 0);
            outlives.extend(plan.outlives.iter().map(|&(longer, shorter)| (name(longer), name(shorter))));
            proven.generics.extend(plan.generics.iter().map(|&(generic, region)| (generic, name(region))));
        }
        proven.outlives.append(&mut outlives);
        Ok(proven)
    }

    /// Follows the hidden regions and keeps what is left between all others.
    pub fn finish(&mut self, web: Web<'tcx>) -> Result<Plan> {
        let len = web.hidden;
        if web.outlives.is_empty() && web.types.is_empty() && web.proven.is_empty() {
            return Ok(Plan::default());
        }
        let Plan { outlives, generics, is_impossible } = self.settle(web)?;
        let mut behind = vec![Vec::new(); len];
        for &(longer, shorter) in &outlives {
            if let Some(n) = hidden(longer) {
                behind[n].push(shorter);
            }
        }
        // All regions with a name that this one has to outlive, itself included if it has one.
        let named = |region: Slot| {
            let mut found = Vec::new();
            let mut seen = vec![false; if hidden(region).is_some() { len } else { 0 }];
            let mut stack = vec![region];
            while let Some(region) = stack.pop() {
                match hidden(region) {
                    None => found.push(region),
                    Some(n) if !seen[n] => {
                        seen[n] = true;
                        stack.extend_from_slice(&behind[n]);
                    }
                    Some(_) => {}
                }
            }
            found
        };
        let mut plan = Plan { is_impossible, ..Plan::default() };
        for &(longer, shorter) in &outlives {
            if longer != STATIC && hidden(longer).is_none() {
                plan.outlives.extend(named(shorter).into_iter().filter(|&to| to != longer).map(|to| (longer, to)));
            }
        }
        for &(generic, region) in &generics {
            plan.generics.extend(named(region).into_iter().map(|to| (generic, to)));
        }
        plan.outlives.sort_unstable();
        // `'static` comes first and says everything.
        plan.outlives.dedup_by(|next, last| next == last || next.0 == last.0 && last.1 == STATIC);
        plan.generics.sort_unstable();
        plan.generics.dedup();
        Ok(plan)
    }

    /// The type of a field, and what stands in its slots.
    pub fn field_from_structure(&mut self, of: Ty<'tcx>, variant: Option<VariantIdx>, field: FieldIdx) -> Result<Part> {
        let own: Vec<_> = (0..count(of)).map(Slot::local).collect();
        let among = |parts: &'tcx ty::List<Ty<'tcx>>, slots: &[Slot]| {
            let first = parts.iter().take(field.as_usize()).map(count).sum::<usize>();
            let ty = parts[field.as_usize()];
            (ty, slots[first..first + count(ty)].to_vec())
        };
        let (ty, slots) = match of.kind() {
            ty::Adt(adt, args) => {
                let variant = variant.map_or_else(|| adt.non_enum_variant(), |variant| adt.variant(variant));
                let args = Args::new(args, &own);
                let mut names = Names { args: Some(&args), ..Names::default() };
                let ty = self.tcx.type_of(variant.fields[field].did).instantiate_identity().skip_norm_wip();
                let spelled = self.spell(&mut Web::default(), ty, &mut names)?;
                let (ty, slots, _) = spelled.ok_or("a field with a region from behind a `for`")?;
                (ty, slots)
            }
            ty::Tuple(parts) => among(parts, &own),
            ty::Closure(_, args) => {
                let args = Args::new(args, &own);
                let (captured, slots) = args.types().last().expect("a closure has captured something");
                among(captured.tuple_fields(), slots)
            }
            ty::Coroutine(..) => {
                let CoroutineParts { captured, .. } = coroutine_parts(of, &own);
                among(captured.ty.tuple_fields(), &captured.slots)
            }
            _ => return Err("a field of a rare type".into()),
        };
        if slots.iter().any(|&slot| hidden(slot).is_some()) || ty.has_type_flags(TypeFlags::HAS_NON_RIGID_ALIAS) {
            return Err("a field with an associated type".into());
        }
        Ok(Part { ty: self.ty(ty)?, slots })
    }

    /// What naming a function demands from the slots of its type.
    pub fn function_from_structure(&mut self, ty: Ty<'tcx>) -> Result<Plan> {
        let mut web = Web::default();
        if let ty::FnDef(item, args) = ty.kind() {
            let slots: Vec<_> = (0..count(ty)).map(Slot::local).collect();
            let args = Args::new(args.skip_binder(), &slots);
            self.nominal(&mut web, item, &args)?;
            self.all_formed(&mut web, &args)?;
        }
        self.finish(web)
    }

    /// What building a value demands from the slots of its type.
    pub fn value_from_structure(&mut self, ty: Ty<'tcx>) -> Result<Plan> {
        let mut web = Web::default();
        let slots: Vec<_> = (0..count(ty)).map(Slot::local).collect();
        match ty.kind() {
            ty::Adt(adt, args) => self.nominal(&mut web, adt.did(), &Args::new(args, &slots))?,
            ty::Array(..) => self.formed(&mut web, ty, &slots)?,
            _ => {}
        }
        self.finish(web)
    }

    pub fn call_from_structure(&mut self, callee: Ty<'tcx>, with_callee: bool) -> Result<Call> {
        let tcx = self.tcx;
        let mut web = Web::default();
        let len = count(callee);
        let own = if with_callee { (0..len).map(Slot::local).collect() } else { web.hide(len) };
        let (signature, args) = match callee.kind() {
            ty::FnDef(item, args) => {
                let signature = tcx.fn_sig(item).instantiate_identity().skip_norm_wip();
                (signature, Some(Args::new(args.skip_binder(), &own)))
            }
            _ => (callee.fn_sig(tcx), None),
        };
        let late = web.hide(signature.bound_vars().len());
        let mut names = Names { args: args.as_ref(), late: &late, erased: &[] };
        match (callee.kind(), &args) {
            (ty::FnDef(item, _), Some(args)) => {
                self.nominal(&mut web, item, args)?;
                self.all_formed(&mut web, args)?;
            }
            _ => names.erased = &own,
        }
        let mut next = if with_callee { len } else { 0 };
        let mut types = Vec::new();
        let all = signature.skip_binder().inputs_and_output;
        for (n, ty) in all.iter().enumerate() {
            let spelled = self.spell_formed(&mut web, ty, &mut names)?;
            let number = self.ty(spelled.ty)?;
            let variances = &self.planner.facts.ty(number).variances;
            if variances.len() != spelled.slots.len() {
                return Err("a type with other slots than expected".into());
            }
            for (&slot, variance) in spelled.slots.iter().zip(variances) {
                let own = Slot::local(next);
                next += 1;
                let (from, to) = if n + 1 == all.len() { (slot, own) } else { (own, slot) };
                if matches!(variance, Variance::Covariant | Variance::Invariant) {
                    web.outlives.push((from, to));
                }
                if matches!(variance, Variance::Contravariant | Variance::Invariant) {
                    web.outlives.push((to, from));
                }
            }
            types.push(number);
        }
        let output = types.pop().expect("there is a result");
        let slots = self.planner.facts.slots(output) as usize;
        let mut alive = Vec::new();
        if !with_callee && len > 0 {
            let results: Vec<_> = (next - slots..next).map(Slot::local).collect();
            alive = connected(&web, &results, &own);
        }
        Ok(Call { inputs: types, output, plan: self.finish(web)?, with_callee, alive })
    }

    pub fn facts_from_structure(&mut self, ty: Ty<'tcx>) -> Result<TypeFacts> {
        if ty.has_type_flags(TypeFlags::HAS_NON_RIGID_ALIAS) {
            return Err("an associated type that has not been replaced".into());
        }
        let mut facts = TypeFacts::default();
        self.vary(ty, ty::Covariant, &mut facts.variances)?;
        let len = facts.variances.len();
        let part = |this: &mut Self, ty: Ty<'tcx>, first: usize| {
            let slots: Vec<_> = (first..first + count(ty)).map(Slot::local).collect();
            Ok::<_, String>(Part { ty: this.ty(ty)?, slots })
        };
        facts.shape = shape(ty);
        match ty.kind() {
            ty::Ref(_, to, mutability) => {
                let pointer = if mutability.is_mut() { Pointer::Unique } else { Pointer::Shared };
                facts.deref = Some((pointer, part(self, to, 1)?));
            }
            ty::RawPtr(to, mutability) => {
                let pointer = if mutability.is_mut() { Pointer::RawMut } else { Pointer::RawConst };
                facts.deref = Some((pointer, part(self, to, 0)?));
            }
            ty::Array(element, _) | ty::Slice(element) => facts.element = Some(part(self, element, 0)?),
            ty::Adt(adt, args) if adt.is_box() => {
                facts.deref = Some((Pointer::Box, part(self, args.type_at(0), 0)?));
            }
            ty::Adt(adt, _) => facts.has_destructor = adt.has_dtor(self.tcx),
            _ => {}
        }
        debug_assert_eq!(len, count(ty));
        if ty.has_aliases() && len > 0 && self.can_be_idle(ty) {
            return Err("an associated type that does not keep all its regions alive".into());
        }
        if self.size_has_demands(ty) {
            facts.sized = self.sized(ty)?;
        }
        Ok(facts)
    }

    /// Whether a type contains associated types that promise not to hold some of the regions in their arguments, as in
    /// `rustc_trait_selection/src/traits/outlives_for_liveness.rs`.
    fn can_be_idle(&self, ty: Ty<'tcx>) -> bool {
        let is_about_alias = |bound: &ty::PolyTypeOutlivesClause<'tcx>| bound.skip_binder().0.has_aliases();
        let mut parts = ty.walk().filter_map(|part| part.as_type());
        self.known.iter().any(is_about_alias)
            || parts.any(|part| match part.kind() {
                ty::Alias(_, alias) if part.has_type_flags(REGIONS) => {
                    let alive = self.tcx.live_args_for_alias_from_outlives_bounds(alias.kind);
                    !(0..alias.args.len()).all(|n| alive.contains(n as u32))
                }
                _ => false,
            })
    }

    /// What it takes for a type to have a size. Only the last field of a structure may lack one.
    fn sized(&mut self, ty: Ty<'tcx>) -> Result<Plan> {
        if self.has_size_bounds {
            return Err("a size where bounds say what has one".into());
        }
        let mut web = Web::default();
        let mut last = Spelled { ty, slots: (0..count(ty)).map(Slot::local).collect() };
        let mut steps = 0;
        loop {
            let next = match last.ty.kind() {
                ty::Adt(adt, args) => adt.sizedness_constraint(self.tcx, ty::SizedTraitKind::Sized).map(|field| {
                    let args = Args::new(args, &last.slots);
                    let mut names = Names { args: Some(&args), ..Names::default() };
                    self.spell(&mut web, field.instantiate_identity().skip_norm_wip(), &mut names)
                }),
                ty::Tuple(parts) => parts.last().map(|&ty| {
                    let slots = last.slots[last.slots.len() - count(ty)..].to_vec();
                    Ok(Some((ty, slots, Vec::new())))
                }),
                ty::Alias(..) if self.infcx().type_is_sized_modulo_regions(self.env, last.ty) => {
                    let item = self.tcx.require_lang_item(LangItem::Sized, DUMMY_SP);
                    let plan = self.proven(ty::TraitRef::new(self.tcx, item, [last.ty]).upcast(self.tcx))?;
                    web.add_plan(&plan, &last.slots, 0);
                    None
                }
                _ => None,
            };
            let Some(next) = next else { return self.finish(web) };
            let (ty, slots, _) = next?.ok_or("a field with a region from behind a `for`")?;
            // Through an associated type, a structure can come last in itself. That adds no demand, but it has no end.
            if ty == last.ty && slots == last.slots {
                return self.finish(web);
            }
            steps += 1;
            if steps > 32 {
                return Err("a size that depends on too many others".into());
            }
            last = Spelled { ty, slots };
        }
    }

    /// Finds what has to hold between two regions in the same slot, as in `rustc_type_ir/src/relate.rs`.
    fn vary(&self, ty: Ty<'tcx>, around: ty::Variance, out: &mut Vec<Variance>) -> Result<()> {
        if !ty.has_type_flags(REGIONS) {
            return Ok(());
        }
        let tcx = self.tcx;
        let behind = |mutability: ty::Mutability| {
            if mutability.is_mut() { around.xform(ty::Invariant) } else { around }
        };
        match ty.kind() {
            ty::Ref(region, to, mutability) => {
                self.vary_arg(region.into(), around, out)?;
                self.vary(to, behind(mutability), out)
            }
            ty::RawPtr(to, mutability) => self.vary(to, behind(mutability), out),
            ty::Slice(to) => self.vary(to, around, out),
            ty::Array(to, len) => {
                self.vary(to, around, out)?;
                self.vary_arg(len.into(), ty::Invariant, out)
            }
            ty::Tuple(parts) => parts.iter().try_for_each(|part| self.vary(part, around, out)),
            ty::Adt(adt, args) => {
                let variances = tcx.variances_of(adt.did());
                args.iter().zip(variances).try_for_each(|(arg, &own)| self.vary_arg(arg, around.xform(own), out))
            }
            ty::FnDef(item, args) => {
                let variances = tcx.variances_of(item);
                let args = args.skip_binder().iter();
                args.zip(variances).try_for_each(|(arg, &own)| self.vary_arg(arg, around.xform(own), out))
            }
            ty::Closure(_, args) | ty::Coroutine(_, args) => {
                args.iter().try_for_each(|arg| self.vary_arg(arg, around.xform(ty::Invariant), out))
            }
            ty::FnPtr(types, _) => {
                let types = types.skip_binder();
                let inputs = types.inputs().iter();
                inputs.copied().try_for_each(|ty| self.vary(ty, around.xform(ty::Contravariant), out))?;
                self.vary(types.output(), around, out)
            }
            ty::Dynamic(parts, region) => {
                let inside = around.xform(ty::Invariant);
                for part in parts {
                    let (args, term) = match part.skip_binder() {
                        ty::ExistentialPredicate::Trait(bound) => (bound.args, None),
                        ty::ExistentialPredicate::Projection(bound) => (bound.args, Some(bound.term)),
                        ty::ExistentialPredicate::AutoTrait(_) => continue,
                    };
                    args.iter().try_for_each(|arg| self.vary_arg(arg, inside, out))?;
                    if let Some(term) = term {
                        self.vary_arg(term.into_arg(), inside, out)?;
                    }
                }
                self.vary_arg(region.into(), around, out)
            }
            ty::Alias(_, alias) => {
                let variances = tcx.opt_alias_variances(alias.kind);
                let variance = |n: usize| variances.map_or(ty::Invariant, |variances| variances[n]);
                let mut args = alias.args.iter().enumerate();
                args.try_for_each(|(n, arg)| self.vary_arg(arg, around.xform(variance(n)), out))
            }
            _ => Err(format!("a rare type: {ty:?}")),
        }
    }

    fn vary_arg(&self, arg: ty::GenericArg<'tcx>, around: ty::Variance, out: &mut Vec<Variance>) -> Result<()> {
        if let Some(ty) = arg.as_type() {
            return self.vary(ty, around, out);
        }
        let around = match around {
            ty::Covariant => Variance::Covariant,
            ty::Contravariant => Variance::Contravariant,
            ty::Invariant => Variance::Invariant,
            ty::Bivariant => Variance::Bivariant,
        };
        out.extend(std::iter::repeat_n(around, count(arg)));
        Ok(())
    }
}

/// Which of these slots have to outlive one of the others, by their numbers.
fn connected(web: &Web<'_>, from: &[Slot], to: &[Slot]) -> Vec<u32> {
    let mut outlives: FxHashMap<Slot, Vec<Slot>> = FxHashMap::default();
    for &(longer, shorter) in web.outlives.iter().chain(&web.proven.outlives) {
        outlives.entry(longer).or_default().push(shorter);
    }
    let is_connected = |&(_, from): &(u32, Slot)| {
        let mut seen = FxHashSet::default();
        let mut stack = vec![from];
        while let Some(slot) = stack.pop() {
            if to.contains(&slot) {
                return true;
            }
            if seen.insert(slot) {
                stack.extend(outlives.get(&slot).into_iter().flatten());
            }
        }
        false
    };
    (0..).zip(from.iter().copied()).filter(is_connected).map(|(n, _)| n).collect()
}
