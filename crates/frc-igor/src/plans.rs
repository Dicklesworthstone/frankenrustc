//! What the operations on types demand from regions, worked out by rustc's own solver and in the form that Custody reads.
//! For spike K8 (plan §12.10), see [`crate::borrows`].
//!
//! rustc's borrow checker asks the solver for every operation of every body. Here a type gets a region variable for each
//! slot, the solver is asked once, and what it says about all other variables is folded into pairs of slots. The questions
//! are those of `rustc_borrowck/src/type_check/mod.rs` at 6f5af70d5 (MIT or Apache-2.0).

use std::cell::OnceCell;
use std::collections::HashSet;
use std::fmt::Debug;
use std::rc::Rc;
use std::time::Instant;

use frc_custody::body::{
    Call, Cast, Constant, ConstantFacts, Facts, Generic, Part, Plan, Pointer, STATIC, SUBTYPE, Shape, Slot, TypeFacts,
    Variance,
};
use rustc_abi::{FieldIdx, VariantIdx};
use rustc_attr_ir::lang_items::LangItem;
use rustc_data_structures::fingerprint::Fingerprint;
use rustc_data_structures::fx::{FxHashMap, FxHashSet, FxIndexMap, FxIndexSet};
use rustc_data_structures::stable_hash::{StableHash, StableHasher};
use rustc_hir::def_id::{DefId, LocalDefId};
use rustc_infer::infer::canonical::QueryRegionConstraints;
use rustc_infer::infer::canonical::query_response::make_query_region_constraints;
use rustc_infer::infer::outlives::env::RegionBoundPairs;
use rustc_infer::infer::outlives::obligations::{TypeOutlives, TypeOutlivesDelegate};
use rustc_infer::infer::region_constraints::{GenericKind, VerifyBound};
use rustc_infer::infer::{BoundRegionConversionTime, InferCtxt, RegionVariableOrigin, SubregionOrigin, TyCtxtInferExt};
use rustc_infer::traits::{Obligation, ObligationCause, TraitErrors};
use rustc_middle::mir::{CastKind, ConstraintCategory, PlaceTy};
use rustc_middle::traits::query::NoSolution;
use rustc_middle::traits::query::type_op::{AscribeUserType, DropckOutlives};
use rustc_middle::ty::adjustment::PointerCoercion;
use rustc_middle::ty::{
    self, CallerBoundsIterator, Ty, TyCtxt, TypeFoldable, TypeVisitable, TypeVisitableExt, TypingMode, Unnormalized,
    fold_regions,
};
use rustc_span::DUMMY_SP;
use rustc_trait_selection::infer::InferCtxtExt;
use rustc_trait_selection::traits::ObligationCtxt;
use rustc_trait_selection::traits::outlives_for_liveness::FreeRegionsVisitor;
use rustc_trait_selection::traits::query::type_op::TypeOp;
use rustc_trait_selection::traits::query::type_op::ascribe_user_type::type_op_ascribe_user_type_with_span;
use rustc_type_ir::elaborate::elaborate_outlives_assumptions;

use crate::borrows::wrong;
use crate::structure::{Bounds, Given, Normal, Web};

/// Why something cannot be told to Custody. Bodies that need it are left out.
pub type Result<T> = std::result::Result<T, String>;

pub const DEFINES_HIDDEN: &str = "the body defines a type that its signature hides";

type Number = frc_custody::body::Ty;

/// Types that mention parameters mean something only together with the bounds around them.
type Key<'tcx, T> = (Option<ty::ParamEnv<'tcx>>, T);

/// What the time outside of Custody's check is spent on.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Work {
    /// Turning rustc's body into one of Custody's, and finding out types that type checking knows. A front end that makes
    /// its own bodies does not have this work.
    Bodies,
    /// What a signature says about its regions.
    Signatures,
    Types,
    Drops,
    Copies,
    Fields,
    Values,
    Constants,
    /// Types that the program wrote down.
    Written,
    Calls,
    Casts,
    /// Asking the solver what a clause about a trait demands from the regions in it.
    Clauses,
    /// Asking the solver what an associated type with regions stands for.
    Normals,
    /// Asking about something that has no regions, with the expected answer that it demands nothing. Type checking has
    /// proven the same before, and could have noted that no regions came up.
    Plain,
    /// Keeping these books.
    Books,
}

pub const WORKS: usize = Work::Books as usize + 1;

/// Divides time among kinds of work. Work that is done for the sake of another one counts only once.
pub struct Clock {
    now: Work,
    since: Instant,
    /// What the work at hand has taken until now.
    own: u64,
    /// Nanoseconds by kind of work.
    pub spent: [u64; WORKS],
}

impl Default for Clock {
    fn default() -> Self {
        Self { now: Work::Books, since: Instant::now(), own: 0, spent: [0; WORKS] }
    }
}

impl Clock {
    fn book(&mut self) {
        let now = Instant::now();
        let time = now.duration_since(self.since).as_nanos() as u64;
        self.since = now;
        self.own += time;
        self.spent[self.now as usize] += time;
    }

    fn enter(&mut self, work: Work) -> (Work, u64) {
        self.book();
        (std::mem::replace(&mut self.now, work), std::mem::take(&mut self.own))
    }

    /// Goes back to earlier work, and returns what this one took.
    fn leave(&mut self, (work, own): (Work, u64)) -> u64 {
        self.book();
        self.now = work;
        std::mem::replace(&mut self.own, own)
    }
}

/// A constant, by what rustc demands from it.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub enum Named<'tcx> {
    Value(Ty<'tcx>),
    /// A function that is called right here.
    Called(Ty<'tcx>),
    /// A constant item with its type.
    Item(DefId, ty::GenericArgs<'tcx>, Ty<'tcx>),
    /// The address of a static.
    Static(DefId, Ty<'tcx>),
}

/// Where facts come from.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Source {
    Structure,
    /// Every fact is asked for as a whole, as rustc does it.
    Solver,
    /// Both, and they are compared.
    Both,
}

impl Default for Source {
    fn default() -> Self {
        match std::env::var("FRC_IGOR_PLANS").as_deref() {
            Ok("solver") => Source::Solver,
            Ok("both") => Source::Both,
            _ => Source::Structure,
        }
    }
}

/// All facts that the bodies of a crate have needed until now.
#[derive(Default)]
pub struct Planner<'tcx> {
    pub facts: Facts,
    pub clock: Clock,
    /// Every fact that was made about something with regions: its kind, a name that is the same in all crates, and the
    /// nanoseconds it took.
    pub made: Vec<(Work, Fingerprint, u64)>,
    /// How often facts were asked for, by kind.
    pub asked: [u64; WORKS],
    types: FxIndexSet<Key<'tcx, Ty<'tcx>>>,
    unknown: FxHashMap<u32, String>,
    built: HashSet<u32>,
    dropped: HashSet<u32>,
    copied: HashSet<u32>,
    fields: FxHashMap<(Number, u32, u32), Result<Number>>,
    constants: FxIndexSet<Key<'tcx, Named<'tcx>>>,
    generics: FxIndexSet<(ty::ParamEnv<'tcx>, Ty<'tcx>)>,
    /// Their numbers, by the bounds around them.
    generics_of: FxHashMap<ty::ParamEnv<'tcx>, Vec<Generic>>,
    /// What types that the program wrote down demand, if there are no regions in them.
    written: FxHashMap<Key<'tcx, (Ty<'tcx>, ty::CanonicalUserType<'tcx>)>, Plan>,
    /// Associated types with regions for which a plan demands that all their arguments outlive a region. That is too much
    /// where a signature promises it for the type itself.
    pub split: FxHashSet<Ty<'tcx>>,
    source: Source,
    /// What came up when facts were made, how often, and some examples.
    pub remarks: FxIndexMap<String, (usize, Vec<String>)>,
    /// What the solver has said about clauses and associated types.
    pub clauses: FxHashMap<Key<'tcx, ty::Clause<'tcx>>, Result<Rc<Plan>>>,
    pub normals: FxHashMap<Key<'tcx, Ty<'tcx>>, Result<Rc<Normal<'tcx>>>>,
    /// What it takes for associated types to outlive a region.
    pub longer: FxHashMap<Key<'tcx, Ty<'tcx>>, Result<Rc<Plan>>>,
    /// When types exist, and whether only the part is meant that signatures imply.
    pub formed: FxHashMap<(Key<'tcx, Ty<'tcx>>, bool), Result<Rc<Web<'tcx>>>>,
    /// What traits promise about the types behind their objects.
    pub objects: FxHashMap<DefId, Vec<ty::Region<'tcx>>>,
    /// The bounds of items and of those around them, without what never has to do with regions.
    pub bounds: FxHashMap<DefId, Rc<Bounds<'tcx>>>,
    /// The bounds around functions that have no regions.
    pub given: FxHashMap<ty::ParamEnv<'tcx>, Rc<Given<'tcx>>>,
    /// What the types of an `impl` or a trait let each of its items take for granted.
    pub around: FxHashMap<(LocalDefId, ty::ParamEnv<'tcx>), Web<'tcx>>,
}

impl Planner<'_> {
    fn remark(&mut self, what: String, example: impl FnOnce() -> String) {
        let (count, examples) = self.remarks.entry(what).or_default();
        *count += 1;
        if examples.len() < 20 {
            examples.push(example());
        }
    }
}

/// The lifetime parameters of an item, those of the item around it first.
fn early_regions<'tcx>(tcx: TyCtxt<'tcx>, item: DefId, regions: &mut Vec<ty::Region<'tcx>>) {
    let generics = tcx.generics_of(item);
    if let Some(parent) = generics.parent {
        early_regions(tcx, parent, regions);
    }
    let own = generics.own_params.iter().filter(|param| matches!(param.kind, ty::GenericParamDefKind::Lifetime));
    regions.extend(own.map(|param| ty::Region::new_early_param(tcx, param.to_early_bound_region_data())));
}

/// A place in the code where types are used: a function with everything inside of it.
pub struct Root<'p, 'tcx> {
    pub tcx: TyCtxt<'tcx>,
    pub def: LocalDefId,
    pub env: ty::ParamEnv<'tcx>,
    infcx: OnceCell<InferCtxt<'tcx>>,
    /// The lifetime parameters that closures inherit.
    pub early: Vec<ty::Region<'tcx>>,
    /// The regions of the signature of the body at hand. The first ones stand for those in `early`.
    pub universals: Vec<ty::Region<'tcx>>,
    pub known: Vec<ty::PolyTypeOutlivesClause<'tcx>>,
    /// Whether the bounds say something about a type without parameters, such as `Foo<'a>: Trait`. The solver takes that and
    /// not the `impl`, so what it says about such types then holds only here.
    has_closed_bounds: bool,
    /// Whether the bounds say that something other than a parameter can be copied, such as `&'a u8: Copy`. The solver takes
    /// that as well, and not the rule for all references.
    has_copy_bounds: bool,
    /// The same for having a size.
    pub has_size_bounds: bool,
    pub planner: &'p mut Planner<'tcx>,
}

/// What the solver said: the first region has to outlive the second.
#[derive(Default)]
pub struct Demands<'tcx> {
    pub outlives: Vec<(ty::Region<'tcx>, ty::Region<'tcx>)>,
    generics: Vec<(GenericKind<'tcx>, ty::Region<'tcx>, VerifyBound<'tcx>)>,
    /// Types with regions in the arguments of associated types that have to outlive a region.
    split: Vec<Ty<'tcx>>,
}

impl<'tcx> Demands<'tcx> {
    pub fn append(&mut self, mut other: Self) {
        self.outlives.append(&mut other.outlives);
        self.generics.append(&mut other.generics);
        self.split.append(&mut other.split);
    }
}

impl<'tcx> TypeOutlivesDelegate<'tcx> for &mut Demands<'tcx> {
    fn push_sub_region_constraint(
        &mut self,
        _: SubregionOrigin<'tcx>,
        shorter: ty::Region<'tcx>,
        longer: ty::Region<'tcx>,
        _: ConstraintCategory<'tcx>,
    ) {
        self.outlives.push((longer, shorter));
    }

    fn push_verify(
        &mut self,
        _: SubregionOrigin<'tcx>,
        kind: GenericKind<'tcx>,
        region: ty::Region<'tcx>,
        bound: VerifyBound<'tcx>,
    ) {
        self.generics.push((kind, region, bound));
    }
}

/// The regions in a type, in the order of its slots.
pub fn regions<'tcx>(tcx: TyCtxt<'tcx>, of: impl TypeVisitable<TyCtxt<'tcx>>) -> Vec<ty::Region<'tcx>> {
    let mut regions = Vec::new();
    tcx.for_each_free_region(&of, |region| regions.push(region));
    regions
}

/// What kind of type it is, as far as places are concerned.
pub fn shape(ty: Ty<'_>) -> Shape {
    match ty.kind() {
        ty::Adt(adt, _) if adt.is_union() => Shape::Union,
        ty::Adt(..) => Shape::Struct,
        ty::Tuple(_) => Shape::Tuple,
        ty::Closure(..) | ty::Coroutine(..) => Shape::Closure,
        ty::Array(..) => Shape::Array,
        ty::Slice(_) => Shape::Slice,
        _ => Shape::Other,
    }
}

/// Whether two plans allow the same regions.
pub fn says_same(one: &Plan, other: &Plan) -> bool {
    let all = |plan: &Plan| {
        let mut next: FxHashMap<Slot, Vec<Slot>> = FxHashMap::default();
        for &(longer, shorter) in &plan.outlives {
            next.entry(longer).or_default().push(shorter);
        }
        let reached = |from: Slot| {
            let mut found = vec![from];
            let mut n = 0;
            while let Some(region) = found.get(n) {
                let more = next.get(region).into_iter().flatten();
                let more: Vec<_> = more.filter(|&region| !found.contains(region)).copied().collect();
                found.extend(more);
                n += 1;
            }
            // Nothing outlives more than `'static` does.
            if found.contains(&STATIC) { vec![STATIC] } else { found }
        };
        let mut outlives: Vec<_> = next
            .keys()
            .filter(|&&from| from != STATIC)
            .flat_map(|&from| reached(from).into_iter().filter(move |&to| to != from).map(move |to| (from, to)))
            .collect();
        outlives.sort_unstable();
        outlives.dedup();
        let mut generics: Vec<_> = plan
            .generics
            .iter()
            .flat_map(|&(generic, region)| reached(region).into_iter().map(move |to| (generic, to)))
            .collect();
        generics.sort_unstable();
        generics.dedup();
        let is_static = |generic| plan.generics.iter().any(|&(other, to)| other == generic && reached(to) == [STATIC]);
        generics.retain(|&(generic, to)| to == STATIC || !is_static(generic));
        (outlives, generics)
    };
    one.is_impossible == other.is_impossible && (one.is_impossible || all(one) == all(other))
}

/// All regions that a region has to outlive, itself included, if the ones named by `stop` lead no further.
fn reached<'tcx>(
    outlives: &FxHashMap<ty::Region<'tcx>, Vec<ty::Region<'tcx>>>,
    from: ty::Region<'tcx>,
    stop: impl Fn(ty::Region<'tcx>) -> bool,
) -> FxIndexSet<ty::Region<'tcx>> {
    let mut found = FxIndexSet::default();
    found.insert(from);
    let mut next = 0;
    while let Some(&region) = found.get_index(next) {
        next += 1;
        if next == 1 || !stop(region) {
            found.extend(outlives.get(&region).into_iter().flatten().copied());
        }
    }
    found
}

fn by_longer<'tcx>(demands: &Demands<'tcx>) -> FxHashMap<ty::Region<'tcx>, Vec<ty::Region<'tcx>>> {
    let mut outlives: FxHashMap<_, Vec<_>> = FxHashMap::default();
    for &(longer, shorter) in &demands.outlives {
        outlives.entry(longer).or_default().push(shorter);
    }
    outlives
}

impl<'p, 'tcx> Root<'p, 'tcx> {
    pub fn new(tcx: TyCtxt<'tcx>, def: LocalDefId, planner: &'p mut Planner<'tcx>) -> Self {
        let before = planner.clock.enter(Work::Signatures);
        let env = tcx.param_env(def);
        let mut early = Vec::new();
        early_regions(tcx, def.to_def_id(), &mut early);
        let known = env.caller_bounds().non_trait_clauses().iter().filter_map(|bound| bound.as_type_outlives_clause());
        let known = known.collect();
        let is_closed = |clause: ty::Binder<'tcx, ty::ClauseKind<'tcx>>| {
            let kind = clause.skip_binder();
            !clause.has_non_region_param()
                && !matches!(kind, ty::ClauseKind::RegionOutlives(_) | ty::ClauseKind::TypeOutlives(_))
        };
        let has_closed_bounds = env.caller_bounds().all_clauses(tcx).iter().any(is_closed);
        let has_bounds = |item| {
            env.caller_bounds().all_clauses(tcx).iter().any(|clause| match clause.skip_binder() {
                ty::ClauseKind::Trait(bound) => {
                    tcx.is_lang_item(bound.def_id(), item) && !matches!(bound.self_ty().kind(), ty::Param(_))
                }
                _ => false,
            })
        };
        let (has_copy_bounds, has_size_bounds) = (has_bounds(LangItem::Copy), has_bounds(LangItem::Sized));
        planner.clock.leave(before);
        Root {
            tcx,
            def,
            env,
            infcx: OnceCell::new(),
            universals: early.clone(),
            early,
            known,
            has_closed_bounds,
            has_copy_bounds,
            has_size_bounds,
            planner,
        }
    }

    /// Whether a type may only have a size if something holds for regions. Only the last field of a structure can lack a
    /// size, so this is about what comes last: an associated type may have a size because a bound says so. Bounds can also
    /// say that of a structure.
    pub fn size_has_demands(&self, ty: Ty<'tcx>) -> bool {
        if matches!(ty.kind(), ty::Alias(..)) && !ty.has_free_regions() && !ty.has_erased_regions() {
            return false;
        }
        let mut last = ty;
        loop {
            last = match last.kind() {
                ty::Alias(..) => return true,
                ty::Adt(adt, args) => match adt.sizedness_constraint(self.tcx, ty::SizedTraitKind::Sized) {
                    Some(field) => field.instantiate(self.tcx, args).skip_norm_wip(),
                    None => return false,
                },
                ty::Tuple(parts) => match parts.last() {
                    Some(&part) => part,
                    None => return false,
                },
                ty::Pat(of, _) => of,
                ty::Param(_) | ty::Str | ty::Slice(_) | ty::Dynamic(..) | ty::Foreign(_) | ty::UnsafeBinder(_) => {
                    return self.has_size_bounds;
                }
                _ => return false,
            }
        }
    }

    /// For questions to the solver. Most functions need none.
    pub fn infcx(&self) -> &InferCtxt<'tcx> {
        self.infcx.get_or_init(|| {
            let (tcx, def) = (self.tcx, self.def);
            let mode = if tcx.use_typing_mode_post_typeck_through_borrowck() {
                TypingMode::borrowck(tcx, def)
            } else {
                TypingMode::analysis_in_body(tcx, def)
            };
            tcx.infer_ctxt().build(mode)
        })
    }

    pub fn variable(&self) -> ty::Region<'tcx> {
        self.infcx().next_region_var(RegionVariableOrigin::Misc(DUMMY_SP))
    }

    pub fn erased(&self, ty: Ty<'tcx>) -> Ty<'tcx> {
        self.tcx.erase_and_anonymize_regions(ty)
    }

    /// The type with a variable of its own in each slot.
    pub fn marked(&self, ty: Ty<'tcx>) -> Ty<'tcx> {
        fold_regions(self.tcx, self.erased(ty), |_, _| self.variable())
    }

    /// Makes a fact from the structure of the types. If that is not enough, the solver is asked, and also if both are to
    /// be compared.
    pub fn derive<T: Debug>(
        &mut self,
        what: &str,
        of: &dyn Debug,
        read: impl FnOnce(&mut Self) -> Result<T>,
        ask: impl FnOnce(&mut Self) -> Result<T>,
        is_same: impl FnOnce(&mut Self, &T, &T) -> bool,
    ) -> Result<T> {
        if self.planner.source == Source::Solver {
            return ask(self);
        }
        let read = match read(self) {
            Ok(read) => read,
            Err(why) => {
                self.planner.remark(format!("the solver was asked about a {what}: {why}"), || format!("{of:?}"));
                return ask(self);
            }
        };
        if self.planner.source == Source::Both {
            match self.spend(Work::Books, ask).0 {
                Ok(asked) if is_same(self, &read, &asked) => {}
                Ok(asked) => {
                    let example = || format!("{of:?}: {read:?} and not {asked:?}");
                    self.planner.remark(format!("different: the solver says something else about a {what}"), example);
                }
                Err(why) => {
                    let example = || format!("{of:?}: {read:?}");
                    self.planner.remark(format!("only the solver fails for a {what}: {why}"), example);
                }
            }
        }
        Ok(read)
    }

    /// Fails if the solver found out what is behind an `impl Trait` in the signature, and forgets it again.
    pub fn defines_nothing(&self) -> Result<()> {
        if self.infcx().take_opaque_types().is_empty() {
            return Ok(());
        }
        Err(DEFINES_HIDDEN.into())
    }

    /// Works on something else for a while. Returns how long that took, without what it had to spend on yet other work.
    pub fn spend<T>(&mut self, work: Work, act: impl FnOnce(&mut Self) -> T) -> (T, u64) {
        let before = self.planner.clock.enter(work);
        let done = act(self);
        (done, self.planner.clock.leave(before))
    }

    /// Makes a fact that will be looked up by this key.
    fn make<T>(&mut self, work: Work, key: impl StableHash, act: impl FnOnce(&mut Self) -> T) -> T {
        let (made, time) = self.spend(work, act);
        self.note(work, key, time, true);
        made
    }

    /// Like [`Self::make`] for a plan about these types.
    fn make_plan(
        &mut self,
        work: Work,
        types: &[Ty<'tcx>],
        key: impl StableHash,
        act: impl FnOnce(&mut Self) -> Result<Plan>,
    ) -> Result<Plan> {
        let (plan, time) = self.spend(work, act);
        let plan = plan?;
        self.note(work, key, time, !plan.is_empty() || types.iter().any(|ty| ty.has_erased_regions()));
        Ok(plan)
    }

    /// Writes down that a fact was made, or that there was nothing to say because no regions came up.
    pub fn note(&mut self, work: Work, key: impl StableHash, time: u64, has_regions: bool) {
        if !has_regions {
            let spent = &mut self.planner.clock.spent;
            spent[work as usize] -= time;
            spent[Work::Plain as usize] += time;
            return;
        }
        self.spend(Work::Books, |this| {
            let name = this.tcx.with_stable_hashing_context(|mut context| {
                let mut hasher = StableHasher::new();
                key.stable_hash(&mut context, &mut hasher);
                hasher.finish()
            });
            this.planner.made.push((work, name, time));
        });
    }

    /// Asks the solver.
    pub fn solve<T: TypeFoldable<TyCtxt<'tcx>>>(
        &self,
        act: impl FnOnce(&ObligationCtxt<'_, 'tcx>, &ObligationCause<'tcx>) -> std::result::Result<T, NoSolution>,
    ) -> Result<(T, Demands<'tcx>)> {
        let infcx = self.infcx();
        let value = infcx.commit_if_ok(|_| {
            let ocx = ObligationCtxt::new(infcx);
            let value = act(&ocx, &ObligationCause::dummy())?;
            match ocx.evaluate_obligations_error_on_ambiguity() {
                TraitErrors::NoErrors => Ok(value),
                TraitErrors::HasErrors(_) => Err(NoSolution),
            }
        });
        let defined = self.defines_nothing();
        let types = infcx.take_registered_type_outlives_constraints();
        let assumptions = infcx.take_registered_region_assumptions();
        let others = infcx.take_solver_region_constraints();
        let regions = infcx.take_and_reset_region_constraints();
        let value = value.map_err(|NoSolution| "the solver finds no solution".to_owned())?;
        defined?;
        let value = infcx.deeply_resolve_ignoring_regions(value);
        let constraints = make_query_region_constraints(types, &regions, assumptions, others);
        Ok((value, self.demands(&constraints, &RegionBoundPairs::default())))
    }

    pub fn demands(&self, all: &QueryRegionConstraints<'tcx>, bounds: &RegionBoundPairs<'tcx>) -> Demands<'tcx> {
        let mut demands = Demands::default();
        // What follows from the fact that a coroutine exists, as in `rustc_borrowck/src/type_check/constraint_conversion.rs`.
        let is_wanted = self.tcx.sess.opts.unstable_opts.higher_ranked_assumptions;
        let resolved = |clause| self.infcx().deeply_resolve_ignoring_regions(clause);
        let assumed = all.assumptions.iter().copied().filter(|_| is_wanted).map(resolved);
        let assumed = elaborate_outlives_assumptions(self.tcx, assumed);
        let clauses = all.constraints.iter().flat_map(|one| one.constraint.iter_outlives()).map(resolved);
        for clause in clauses.filter(|clause| !assumed.contains(clause)) {
            let ty::OutlivesClause(longer, shorter) = clause;
            match longer.kind() {
                ty::GenericArgKind::Lifetime(longer) => demands.outlives.push((longer, shorter)),
                ty::GenericArgKind::Type(ty) => self.type_outlives(&mut demands, ty, shorter, bounds),
                ty::GenericArgKind::Const(_) => {}
            }
        }
        demands
    }

    pub fn type_outlives(
        &self,
        demands: &mut Demands<'tcx>,
        ty: Ty<'tcx>,
        region: ty::Region<'tcx>,
        bounds: &RegionBoundPairs<'tcx>,
    ) {
        if ty.has_aliases() && ty.has_free_regions() {
            demands.split.push(ty);
        }
        let origin = SubregionOrigin::RelateParamBound(DUMMY_SP, ty, None);
        TypeOutlives::new(demands, self.tcx, bounds, None, &self.known).type_must_outlive(
            origin,
            ty,
            region,
            ConstraintCategory::Boring,
        );
    }

    /// The name of a region that Custody knows without the solver's variables.
    pub fn named(&self, region: ty::Region<'tcx>) -> Option<Slot> {
        match region.kind() {
            ty::ReStatic => Some(STATIC),
            ty::ReEarlyParam(_) => self.early.iter().position(|&other| other == region).map(Slot::universal),
            _ => self.universals.iter().position(|&other| other == region).map(Slot::universal),
        }
    }

    /// Folds what the solver said into pairs of named regions.
    pub fn plan(&mut self, slots: &[ty::Region<'tcx>], demands: &Demands<'tcx>) -> Result<Plan> {
        for ty in &demands.split {
            for part in ty.walk().filter_map(|part| part.as_type()) {
                if matches!(part.kind(), ty::Alias(..)) && part.has_free_regions() {
                    let alias = self.erased(part);
                    self.planner.split.insert(alias);
                }
            }
        }
        let numbers: FxHashMap<_, _> = slots.iter().enumerate().map(|(n, &region)| (region, Slot::local(n))).collect();
        let named = |region| numbers.get(&region).copied().or_else(|| self.named(region));
        let is_named = |region| named(region).is_some();
        let outlives = by_longer(demands);
        let universe = |region| self.infcx().universe_of_region(region);
        let mut plan = Plan::default();
        let mut sources = FxIndexSet::default();
        sources.extend(slots.iter().copied());
        sources.extend(demands.outlives.iter().map(|&(longer, _)| longer));
        for &source in &sources {
            let from = named(source);
            let is_placeholder = matches!(source.kind(), ty::RePlaceholder(_));
            if from == Some(STATIC) || from.is_none() && !is_placeholder {
                continue;
            }
            let start = plan.outlives.len();
            for region in reached(&outlives, source, is_named).into_iter().skip(1) {
                let to = match (named(region), region.kind()) {
                    (Some(to), _) => to,
                    // Nothing else outlives all regions.
                    (None, ty::RePlaceholder(_)) => STATIC,
                    // Without a name it still counts if it is older than the region behind the `for`.
                    (None, _) if is_placeholder && universe(region) < universe(source) => STATIC,
                    (None, _) => continue,
                };
                // Nothing is known about a region behind a `for`, so it does not outlive any other one.
                let Some(from) = from else {
                    plan.is_impossible = true;
                    continue;
                };
                if from != to && !plan.outlives[start..].contains(&(from, to)) {
                    plan.outlives.push((from, to));
                }
            }
            if let Some(from) = from.filter(|&from| plan.outlives[start..].contains(&(from, STATIC))) {
                plan.outlives.truncate(start);
                plan.outlives.push((from, STATIC));
            }
        }
        let mut generics = Vec::new();
        for (kind, region, _) in &demands.generics {
            let ty = kind.to_ty(self.tcx);
            if ty.has_placeholders() || !regions(self.tcx, ty).is_empty() {
                return Err("an associated type with regions has to outlive a region".into());
            }
            for region in reached(&outlives, *region, is_named) {
                match (named(region), region.kind()) {
                    (Some(to), _) => generics.push((self.erased(ty), to)),
                    (None, ty::RePlaceholder(_)) => generics.push((self.erased(ty), STATIC)),
                    (None, _) => {}
                }
            }
        }
        for (ty, to) in generics {
            let generic = self.generic(ty);
            if !plan.generics.contains(&(generic, to)) {
                plan.generics.push((generic, to));
            }
        }
        Ok(plan)
    }

    /// The number of a generic parameter or associated type.
    pub fn generic(&mut self, ty: Ty<'tcx>) -> Generic {
        let (n, is_new) = self.planner.generics.insert_full((self.env, ty));
        let generic = Generic(u32::try_from(n).expect("few generics"));
        if is_new {
            self.planner.generics_of.entry(self.env).or_default().push(generic);
        }
        generic
    }

    pub fn key<T>(&self, has_param: bool, of: T) -> Key<'tcx, T> {
        ((has_param || self.has_closed_bounds).then_some(self.env), of)
    }

    /// The type that a number stands for.
    pub fn type_of(&self, number: Number) -> Ty<'tcx> {
        self.planner.types[number.0 as usize].1
    }

    pub fn ty(&mut self, ty: Ty<'tcx>) -> Result<Number> {
        let ty = self.erased(ty);
        let key = self.key(ty.has_param(), ty);
        let (number, is_new) = self.planner.types.insert_full(key);
        let number = u32::try_from(number).expect("few types");
        let has_slots = ty.has_erased_regions();
        self.planner.asked[Work::Types as usize] += u64::from(has_slots);
        if is_new {
            self.planner.facts.types.push(TypeFacts::default());
            let facts = if has_slots {
                self.make(Work::Types, key, |this| this.facts(ty))
            } else {
                self.spend(Work::Bodies, |this| this.facts(ty)).0
            };
            match facts {
                Ok(facts) => self.planner.facts.types[number as usize] = facts,
                Err(why) => drop(self.planner.unknown.insert(number, why)),
            }
        }
        match self.planner.unknown.get(&number) {
            None => Ok(frc_custody::body::Ty(number)),
            Some(why) => Err(why.clone()),
        }
    }

    /// Makes the facts about a type itself. Those that are seldom read follow later.
    fn facts(&mut self, ty: Ty<'tcx>) -> Result<TypeFacts> {
        let is_same = |_: &mut Self, one: &TypeFacts, other: &TypeFacts| {
            let rest = |of: &TypeFacts| (of.shape, of.deref.clone(), of.element.clone(), of.has_destructor);
            one.variances == other.variances
                && rest(one) == rest(other)
                && one.idle == other.idle
                && says_same(&one.sized, &other.sized)
        };
        let read = |this: &mut Self| this.facts_from_structure(ty);
        self.derive("type", &ty, read, |this| this.facts_by_solver(ty), is_same)
    }

    fn facts_by_solver(&mut self, ty: Ty<'tcx>) -> Result<TypeFacts> {
        let tcx = self.tcx;
        let marked = self.marked(ty);
        let slots = regions(tcx, marked);
        let variances = self.variances(marked, &slots)?;
        let mut facts = TypeFacts { shape: shape(ty), variances, ..TypeFacts::default() };
        match marked.kind() {
            ty::Ref(_, to, mutability) => {
                let pointer = if mutability.is_mut() { Pointer::Unique } else { Pointer::Shared };
                facts.deref = Some((pointer, self.part(&slots, Unnormalized::new_wip(to))?));
            }
            ty::RawPtr(to, mutability) => {
                let pointer = if mutability.is_mut() { Pointer::RawMut } else { Pointer::RawConst };
                facts.deref = Some((pointer, self.part(&slots, Unnormalized::new_wip(to))?));
            }
            ty::Array(element, _) | ty::Slice(element) => {
                facts.element = Some(self.part(&slots, Unnormalized::new_wip(element))?);
            }
            ty::Adt(adt, args) if adt.is_box() => {
                facts.deref = Some((Pointer::Box, self.part(&slots, Unnormalized::new_wip(args.type_at(0)))?));
            }
            ty::Adt(adt, _) => facts.has_destructor = adt.has_dtor(tcx),
            _ => {}
        }
        if ty.has_aliases() && !slots.is_empty() {
            let alive = self.alive(marked);
            facts.idle = (0..).zip(&slots).filter(|(_, slot)| !alive.contains(*slot)).map(|(n, _)| n).collect();
        }
        if self.size_has_demands(ty) && self.infcx().type_is_sized_modulo_regions(self.env, marked) {
            let sized = ty::TraitRef::new(tcx, tcx.require_lang_item(LangItem::Sized, DUMMY_SP), [marked]);
            let ((), demands) = self.solve(|ocx, cause| {
                ocx.register_obligation(Obligation::new(tcx, cause.clone(), self.env, sized));
                Ok(())
            })?;
            facts.sized = self.plan(&slots, &demands)?;
        }
        Ok(facts)
    }

    /// Makes the fact about dropping a variable of this type.
    pub fn dropped(&mut self, ty: Ty<'tcx>) -> Result<()> {
        let ty = self.erased(ty);
        let number = self.ty(ty)?;
        if !ty.has_erased_regions() {
            return Ok(());
        }
        self.planner.asked[Work::Drops as usize] += 1;
        if self.planner.dropped.insert(number.0) {
            let key = self.key(ty.has_param(), ty);
            let slots = self.make(Work::Drops, key, |this| {
                let marked = this.marked(ty);
                this.alive_in_drop(marked, &regions(this.tcx, marked))
            });
            self.planner.facts.types[number.0 as usize].drop = slots?;
        }
        Ok(())
    }

    /// Makes the fact about copying a value of this type. A type needs no region for that: in
    /// `impl<T: 'static> Copy for Foo<T>`, the demand is about the parameter.
    pub fn copied(&mut self, ty: Ty<'tcx>) -> Result<()> {
        let ty = self.erased(ty);
        let is_simple = matches!(
            ty.kind(),
            ty::Bool | ty::Char | ty::Int(_) | ty::Uint(_) | ty::Float(_) | ty::Never | ty::Ref(..) | ty::RawPtr(..)
        ) || matches!(ty.kind(), ty::FnDef(..) | ty::FnPtr(..) | ty::Param(_) | ty::Alias(..));
        if is_simple && !self.has_copy_bounds {
            return Ok(());
        }
        let number = self.ty(ty)?;
        self.planner.asked[Work::Copies as usize] += 1;
        if self.planner.copied.insert(number.0) {
            let key = self.key(ty.has_param(), ty);
            let plan = self.make(Work::Copies, key, |this| {
                let marked = this.marked(ty);
                let copy = this.tcx.require_lang_item(LangItem::Copy, DUMMY_SP);
                let copy = ty::TraitRef::new(this.tcx, copy, [marked]);
                let ((), demands) = this.solve(|ocx, cause| {
                    ocx.register_obligation(Obligation::new(this.tcx, cause.clone(), this.env, copy));
                    Ok(())
                })?;
                this.plan(&regions(this.tcx, marked), &demands)
            });
            self.planner.facts.types[number.0 as usize].copy = plan?;
        }
        Ok(())
    }

    fn variances(&mut self, one: Ty<'tcx>, slots: &[ty::Region<'tcx>]) -> Result<Vec<Variance>> {
        if slots.is_empty() {
            return Ok(Vec::new());
        }
        let other = self.marked(one);
        let ((), demands) = self.solve(|ocx, cause| Ok(ocx.sub(cause, self.env, one, other)?))?;
        let len = slots.len();
        let slots: Vec<_> = slots.iter().copied().chain(regions(self.tcx, other)).collect();
        let plan = self.plan(&slots, &demands)?;
        let has = |from, to| plan.outlives.contains(&(Slot::local(from), Slot::local(to)));
        let variances: Vec<_> = (0..len)
            .map(|n| match (has(n, len + n), has(len + n, n)) {
                (true, true) => Variance::Invariant,
                (true, false) => Variance::Covariant,
                (false, true) => Variance::Contravariant,
                (false, false) => Variance::Bivariant,
            })
            .collect();
        let expected: usize = variances
            .iter()
            .map(|variance| match variance {
                Variance::Invariant => 2,
                Variance::Bivariant => 0,
                _ => 1,
            })
            .sum();
        if plan.outlives.len() != expected {
            return Err("a type whose slots depend on each other".into());
        }
        Ok(variances)
    }

    /// The regions that are alive together with a value.
    fn alive(&self, of: impl TypeVisitable<TyCtxt<'tcx>>) -> FxIndexSet<ty::Region<'tcx>> {
        let mut alive = FxIndexSet::default();
        of.visit_with(&mut FreeRegionsVisitor {
            tcx: self.tcx,
            param_env: self.env,
            stack: Default::default(),
            visited: Default::default(),
            op: |region| {
                alive.insert(region);
            },
        });
        alive
    }

    /// Slots that a destructor can look at.
    fn alive_in_drop(&self, ty: Ty<'tcx>, slots: &[ty::Region<'tcx>]) -> Result<Vec<u32>> {
        let question = self.env.and(DropckOutlives { dropped_ty: ty });
        let answer = question.fully_perform(self.infcx(), self.def, DUMMY_SP);
        self.defines_nothing()?;
        let answer = answer.map_err(|_| "a type that cannot be dropped".to_owned())?;
        let demands = answer.constraints.map(|all| self.demands(all, &RegionBoundPairs::default()));
        let outlives = by_longer(&demands.unwrap_or_default());
        let alive: FxIndexSet<_> = answer.output.kinds.iter().flat_map(|&kind| self.alive(kind)).collect();
        let is_alive = |slot: ty::Region<'tcx>| reached(&outlives, slot, |_| false).iter().any(|to| alive.contains(to));
        Ok((0..).zip(slots).filter(|&(_, &slot)| is_alive(slot)).map(|(n, _)| n).collect())
    }

    /// A type that is written with the regions of another one, whose slots are given.
    fn part(&mut self, slots: &[ty::Region<'tcx>], ty: Unnormalized<'tcx, Ty<'tcx>>) -> Result<Part> {
        let (ty, demands) = match ty.skip_norm_wip() {
            ty if !ty.has_aliases() => (ty, Demands::default()),
            _ => self.solve(|ocx, cause| Ok(ocx.normalize(cause, self.env, ty)))?,
        };
        Ok(Part { ty: self.ty(ty)?, slots: self.names(slots, ty, &demands)? })
    }

    /// Finds a name for each region in a type.
    pub fn names(&self, slots: &[ty::Region<'tcx>], ty: Ty<'tcx>, demands: &Demands<'tcx>) -> Result<Vec<Slot>> {
        let outlives = by_longer(demands);
        let name = |region: ty::Region<'tcx>| {
            slots.iter().position(|&slot| slot == region).map(Slot::local).or_else(|| self.named(region))
        };
        let same = |region: ty::Region<'tcx>| {
            let mut around = reached(&outlives, region, |_| false).into_iter().skip(1);
            around.find(|&other| name(other).is_some() && reached(&outlives, other, |_| false).contains(&region))
        };
        regions(self.tcx, ty)
            .into_iter()
            .map(|region| name(region).or_else(|| name(same(region)?)))
            .collect::<Option<_>>()
            .ok_or_else(|| format!("a type with regions of its own: {ty:?}"))
    }

    /// The type of a field, which gets its fact.
    pub fn field(&mut self, of: Ty<'tcx>, variant: Option<VariantIdx>, field: FieldIdx) -> Result<Number> {
        let number = self.ty(of)?;
        let key = (number, variant.map_or(0, VariantIdx::as_u32), field.as_u32());
        let of = self.erased(of);
        let has_slots = of.has_erased_regions();
        self.planner.asked[Work::Fields as usize] += u64::from(has_slots);
        if let Some(known) = self.planner.fields.get(&key) {
            return known.clone();
        }
        let ask = |this: &mut Self| {
            let marked = this.marked(of);
            this.part(&regions(this.tcx, marked), PlaceTy::field_ty(this.tcx, marked, variant, field))
        };
        let act = |this: &mut Self| {
            let read = |this: &mut Self| this.field_from_structure(of, variant, field);
            this.derive("field", &(of, variant, field), read, ask, |_, one, other| one == other)
        };
        let part = if has_slots {
            let name = (self.key(of.has_param(), of), key.1, key.2);
            self.make(Work::Fields, name, act)
        } else {
            self.spend(Work::Bodies, act).0
        };
        let result = part.map(|part| {
            let number = part.ty;
            if !part.slots.is_empty() {
                self.planner.facts.fields.insert(key, part);
            }
            number
        });
        self.planner.fields.insert(key, result.clone());
        result
    }

    /// Makes the fact about what building a value demands. For arrays, it is about `[x; n]`.
    pub fn built(&mut self, ty: Ty<'tcx>) -> Result<()> {
        let ty = self.erased(ty);
        let number = self.ty(ty)?;
        self.planner.asked[Work::Values as usize] += u64::from(ty.has_erased_regions());
        if self.planner.built.contains(&number.0) {
            return Ok(());
        }
        let ask = |this: &mut Self| {
            let marked = this.marked(ty);
            let ((), demands) = this.solve(|ocx, cause| {
                match marked.kind() {
                    ty::Adt(adt, args) => this.bounds(ocx, cause, adt.did(), args),
                    ty::Array(..) => this.well_formed(ocx, cause, vec![marked.into()]),
                    _ => {}
                }
                Ok(())
            })?;
            this.plan(&regions(this.tcx, marked), &demands)
        };
        let plan = self.make_plan(Work::Values, &[ty], self.key(ty.has_param(), ty), |this| {
            this.derive("value", &ty, |this| this.value_from_structure(ty), ask, |_, one, other| says_same(one, other))
        })?;
        self.planner.facts.types[number.0 as usize].build = plan;
        self.planner.built.insert(number.0);
        Ok(())
    }

    /// The bounds that an item has on its parameters.
    fn bounds(
        &self,
        ocx: &ObligationCtxt<'_, 'tcx>,
        cause: &ObligationCause<'tcx>,
        item: DefId,
        args: ty::GenericArgs<'tcx>,
    ) {
        for (clause, _) in self.tcx.clauses_of(item).instantiate(self.tcx, args) {
            let clause = ocx.normalize(cause, self.env, clause);
            ocx.register_obligation(Obligation::new(self.tcx, cause.clone(), self.env, clause));
        }
    }

    fn well_formed(&self, ocx: &ObligationCtxt<'_, 'tcx>, cause: &ObligationCause<'tcx>, terms: Vec<ty::Term<'tcx>>) {
        for term in terms {
            let clause = ty::ClauseKind::WellFormed(term);
            ocx.register_obligation(Obligation::new(self.tcx, cause.clone(), self.env, clause));
        }
    }

    /// What naming a function demands.
    fn function(&self, ocx: &ObligationCtxt<'_, 'tcx>, cause: &ObligationCause<'tcx>, ty: Ty<'tcx>) {
        if let ty::FnDef(item, args) = ty.kind() {
            let args = args.no_bound_vars().expect("rustc has no others");
            self.bounds(ocx, cause, item, args);
            self.well_formed(ocx, cause, args.terms().collect());
        }
    }

    fn ascribe(
        &self,
        ocx: &ObligationCtxt<'_, 'tcx>,
        ty: Ty<'tcx>,
        written: ty::UserType<'tcx>,
    ) -> std::result::Result<(), NoSolution> {
        let question = self.env.and(AscribeUserType { mir_ty: ty, user_ty: written });
        type_op_ascribe_user_type_with_span(ocx, question, DUMMY_SP)
    }

    pub fn constant(&mut self, named: Named<'tcx>) -> Result<Constant> {
        let tcx = self.tcx;
        let named = match named {
            Named::Value(ty) => Named::Value(self.erased(ty)),
            Named::Called(ty) => Named::Called(self.erased(ty)),
            Named::Item(item, args, ty) => Named::Item(item, tcx.erase_and_anonymize_regions(args), self.erased(ty)),
            Named::Static(item, ty) => Named::Static(item, self.erased(ty)),
        };
        let (Named::Value(ty) | Named::Called(ty) | Named::Item(_, _, ty) | Named::Static(_, ty)) = named;
        let has_param = ty.has_param() || matches!(named, Named::Item(_, args, _) if args.has_param());
        let key = self.key(has_param, named);
        let is_plain = matches!(named, Named::Called(_))
            || matches!(named, Named::Value(ty) if !matches!(ty.kind(), ty::FnDef(..)));
        self.planner.asked[Work::Constants as usize] += u64::from(!is_plain && ty.has_erased_regions());
        if let Some(n) = self.planner.constants.get_index_of(&key) {
            return Ok(Constant(u32::try_from(n).expect("few constants")));
        }
        let number = self.ty(ty)?;
        let name = match named {
            _ if is_plain => None,
            Named::Value(_) | Named::Called(_) => Some((None, ty)),
            Named::Item(item, args, _) => Some((Some((item, Some(args))), ty)),
            Named::Static(item, _) => Some((Some((item, None)), ty)),
        };
        let mut plan = Plan::default();
        if let Some(name) = name {
            let ask = |this: &mut Self| {
                let marked = this.marked(ty);
                let ((), demands) = this.solve(|ocx, cause| {
                    match named {
                        Named::Value(_) | Named::Called(_) => this.function(ocx, cause, marked),
                        Named::Item(item, args, _) => {
                            let args = fold_regions(tcx, args, |_, _| this.variable());
                            let written = ty::UserTypeKind::TypeOf(item, ty::UserArgs { args, user_self_ty: None });
                            this.ascribe(ocx, marked, ty::UserType::new(written))?;
                        }
                        Named::Static(item, _) => {
                            let of = ocx.normalize(cause, this.env, tcx.type_of(item).instantiate_identity());
                            ocx.eq(cause, this.env, marked.builtin_deref(true).expect("an address"), of)?;
                        }
                    }
                    Ok(())
                })?;
                this.plan(&regions(tcx, marked), &demands)
            };
            plan = self.make_plan(Work::Constants, &[ty], self.key(has_param, name), |this| match named {
                Named::Value(_) => this.derive(
                    "function",
                    &ty,
                    |this| this.function_from_structure(ty),
                    ask,
                    |_, one, other| says_same(one, other),
                ),
                _ => ask(this),
            })?;
        }
        let is_called = matches!(named, Named::Called(_));
        self.planner.facts.constants.push(ConstantFacts { ty: number, plan, is_called });
        let (n, _) = self.planner.constants.insert_full(key);
        Ok(Constant(u32::try_from(n).expect("few constants")))
    }

    /// The plan for a type that the program wrote down.
    pub fn written(&mut self, ty: Ty<'tcx>, written: &ty::CanonicalUserType<'tcx>) -> Result<Plan> {
        let ty = self.erased(ty);
        let has_param = ty.has_param() || written.value.has_param();
        let key = (!written.value.has_free_regions()).then(|| self.key(has_param, (ty, *written)));
        self.planner.asked[Work::Written as usize] += u64::from(ty.has_erased_regions());
        if let Some(known) = key.as_ref().and_then(|key| self.planner.written.get(key)) {
            return Ok(known.clone());
        }
        let name = self.key(true, (ty, *written));
        let plan = self.make_plan(Work::Written, &[ty], name, |this| {
            let marked = this.marked(ty);
            let (written, _) = this.infcx().instantiate_canonical(DUMMY_SP, written);
            let ((), demands) = this.solve(|ocx, _| this.ascribe(ocx, marked, written))?;
            this.plan(&regions(this.tcx, marked), &demands)
        })?;
        if let Some(key) = key {
            self.planner.written.insert(key, plan.clone());
        }
        Ok(plan)
    }

    /// What the types demand that the program wrote in the signature of a closure. The other types are those of the body.
    pub fn written_signature(&mut self, closure: LocalDefId, types: &[Ty<'tcx>]) -> Result<Plan> {
        let (written, _) = self.infcx().instantiate_canonical(DUMMY_SP, &self.tcx.closure_user_provided_sig(closure));
        let time = BoundRegionConversionTime::FnCall;
        let written = self.infcx().instantiate_binder_with_fresh_vars(DUMMY_SP, time, written);
        // The program need not write what a coroutine is resumed with, which would come first.
        let types = &types[types.len() - written.inputs_and_output.len()..];
        let ((), demands) = self.solve(|ocx, cause| {
            for (&ty, written) in types.iter().zip(written.inputs_and_output) {
                let written = ocx.normalize(cause, self.env, Unnormalized::new_wip(written));
                ocx.eq(cause, self.env, ty, written)?;
            }
            Ok(())
        })?;
        self.plan(&[], &demands)
    }

    /// What a signature demands of its own regions.
    pub fn required(&mut self, demands: &Demands<'tcx>) -> Result<Plan> {
        self.plan(&[], demands)
    }

    pub fn call(&mut self, callee: Ty<'tcx>, with_callee: bool) -> Result<()> {
        let callee = self.erased(callee);
        let number = self.ty(callee)?;
        let known = self.planner.facts.calls.get(&(number, with_callee));
        let is_known = known.is_some();
        let has_slots = known.is_some_and(|call| {
            let slots = |ty: &Number| !self.planner.facts.types[ty.0 as usize].variances.is_empty();
            callee.has_erased_regions() || slots(&call.output) || call.inputs.iter().any(slots)
        });
        self.planner.asked[Work::Calls as usize] += u64::from(has_slots);
        if is_known {
            return Ok(());
        }
        if !matches!(callee.kind(), ty::FnDef(..) | ty::FnPtr(..)) {
            return Err("a call of something that is not a function".into());
        }
        let (call, time) = self.spend(Work::Calls, |this| {
            let is_same = |_: &mut Self, one: &Call, other: &Call| {
                let types = |call: &Call| (call.inputs.clone(), call.output, call.alive.clone());
                types(one) == types(other) && says_same(&one.plan, &other.plan)
            };
            let read = |this: &mut Self| {
                let mut call = this.call_from_structure(callee, with_callee)?;
                if wrong() {
                    call.plan.outlives.pop();
                }
                Ok(call)
            };
            this.derive("call", &callee, read, |this| this.call_by_solver(callee, with_callee), is_same)
        });
        let call = call?;
        let slots = |ty: &Number| !self.planner.facts.types[ty.0 as usize].variances.is_empty();
        let has_slots = callee.has_erased_regions() || call.inputs.iter().chain([&call.output]).any(slots);
        let name = (self.key(callee.has_param(), callee), with_callee);
        self.note(Work::Calls, name, time, has_slots || !call.plan.is_empty());
        self.planner.facts.calls.insert((number, with_callee), call);
        Ok(())
    }

    fn call_by_solver(&mut self, callee: Ty<'tcx>, with_callee: bool) -> Result<Call> {
        let tcx = self.tcx;
        let marked = self.marked(callee);
        let ((inputs, output), demands) = self.solve(|ocx, cause| {
            let time = BoundRegionConversionTime::FnCall;
            let signature = self.infcx().instantiate_binder_with_fresh_vars(DUMMY_SP, time, marked.fn_sig(tcx));
            let terms = |signature: &ty::FnSig<'tcx>| signature.inputs_and_output.iter().map(Into::into).collect();
            self.well_formed(ocx, cause, terms(&signature));
            let signature = ocx.deeply_normalize(cause, self.env, Unnormalized::new_wip(signature));
            let signature = signature.map_err(|_| NoSolution)?;
            self.well_formed(ocx, cause, terms(&signature));
            self.function(ocx, cause, marked);
            let mut inputs = Vec::new();
            for &input in signature.inputs() {
                let given = self.marked(input);
                ocx.sub(cause, self.env, given, input)?;
                inputs.push(given);
            }
            let output = self.marked(signature.output());
            ocx.sub(cause, self.env, signature.output(), output)?;
            Ok((inputs, output))
        })?;
        let mut slots = if with_callee { regions(tcx, marked) } else { Vec::new() };
        slots.extend(inputs.iter().chain([&output]).flat_map(|&ty| regions(tcx, ty)));
        let plan = self.plan(&slots, &demands)?;
        let mut alive = Vec::new();
        if !with_callee {
            let (outlives, own) = (by_longer(&demands), regions(tcx, marked));
            let is_own = |&region: &ty::Region<'tcx>| own.contains(&region);
            let slots = (0..).zip(regions(tcx, output));
            alive.extend(
                slots.filter(|&(_, slot)| reached(&outlives, slot, |_| false).iter().any(is_own)).map(|(n, _)| n),
            );
        }
        let inputs = inputs.into_iter().map(|ty| self.ty(ty)).collect::<Result<_>>()?;
        Ok(Call { inputs, output: self.ty(output)?, plan, with_callee, alive })
    }

    /// Makes the fact about types that differ only behind a `for`.
    pub fn subtype(&mut self, from: Number, to: Number) -> Result<()> {
        let types = [from, to].map(|number| self.type_of(number));
        self.add_cast(Cast { kind: SUBTYPE, from, to }, types, |this, ocx, cause, from, to| {
            Ok(ocx.sub(cause, this.env, from, to)?)
        })
    }

    fn add_cast(
        &mut self,
        cast: Cast,
        types: [Ty<'tcx>; 2],
        ask: impl FnOnce(
            &Self,
            &ObligationCtxt<'_, 'tcx>,
            &ObligationCause<'tcx>,
            Ty<'tcx>,
            Ty<'tcx>,
        ) -> std::result::Result<(), NoSolution>,
    ) -> Result<()> {
        let types = types.map(|ty| self.erased(ty));
        self.planner.asked[Work::Casts as usize] += u64::from(types.iter().any(|ty| ty.has_erased_regions()));
        if self.planner.facts.casts.contains_key(&cast) {
            return Ok(());
        }
        let name = (self.key(types.iter().any(|ty| ty.has_param()), types[0]), types[1], cast.kind);
        let plan = self.make_plan(Work::Casts, &types, name, |this| {
            let [from, to] = types.map(|ty| this.marked(ty));
            let ((), demands) = this.solve(|ocx, cause| ask(this, ocx, cause, from, to))?;
            let slots: Vec<_> = [from, to].iter().flat_map(|&ty| regions(this.tcx, ty)).collect();
            this.plan(&slots, &demands)
        })?;
        self.planner.facts.casts.insert(cast, plan);
        Ok(())
    }

    /// Makes the fact about a conversion and returns its kind.
    pub fn cast(&mut self, kind: CastKind, from: Ty<'tcx>, to: Ty<'tcx>) -> Result<u8> {
        let number = match kind {
            CastKind::PointerCoercion(PointerCoercion::ReifyFnPointer(safety), _) => 1 + u8::from(safety.is_unsafe()),
            CastKind::PointerCoercion(PointerCoercion::ClosureFnPointer(safety), _) => 3 + u8::from(safety.is_unsafe()),
            CastKind::PointerCoercion(PointerCoercion::UnsafeFnPointer, _) => 5,
            CastKind::PointerCoercion(PointerCoercion::MutToConstPointer, _) => 6,
            CastKind::PointerCoercion(PointerCoercion::ArrayToPointer, _) => 7,
            CastKind::PointerCoercion(PointerCoercion::Unsize, _) => 8,
            CastKind::PtrToPtr => 9,
            // Numbers have no regions, and nothing is asked of the others.
            _ => 0,
        };
        let cast = Cast { kind: number, from: self.ty(from)?, to: self.ty(to)? };
        let has_slots = [from, to].into_iter().any(|ty| self.erased(ty).has_erased_regions());
        // Without slots, there may still be regions behind a `for` in both types.
        if has_slots || matches!(number, 1..=5 | 8) {
            self.add_cast(cast, [from, to], |this, ocx, cause, from, to| {
                this.cast_demands(ocx, cause, kind, from, to)
            })?;
        }
        Ok(number)
    }

    fn cast_demands(
        &self,
        ocx: &ObligationCtxt<'_, 'tcx>,
        cause: &ObligationCause<'tcx>,
        kind: CastKind,
        from: Ty<'tcx>,
        to: Ty<'tcx>,
    ) -> std::result::Result<(), NoSolution> {
        let tcx = self.tcx;
        let env = self.env;
        let pointee = |ty: Ty<'tcx>| ty.builtin_deref(true).ok_or(NoSolution);
        match kind {
            CastKind::PointerCoercion(PointerCoercion::ReifyFnPointer(safety), _) => {
                let mut signature = from.fn_sig(tcx);
                if signature.safety().is_safe() && safety.is_unsafe() {
                    signature = tcx.safe_to_unsafe_sig(signature);
                }
                let mut pointers = vec![Ty::new_fn_ptr(tcx, signature)];
                if signature.has_bound_regions() && to.fn_sig(tcx).no_bound_vars().is_some() {
                    let time = BoundRegionConversionTime::HigherRankedType;
                    let signature = self.infcx().instantiate_binder_with_fresh_vars(DUMMY_SP, time, signature);
                    pointers.push(Ty::new_fn_ptr(tcx, ty::Binder::dummy(signature)));
                }
                for pointer in pointers {
                    self.well_formed(ocx, cause, vec![pointer.into()]);
                    let pointer = ocx.normalize(cause, env, Unnormalized::new_wip(pointer));
                    ocx.sub(cause, env, pointer, to)?;
                }
            }
            CastKind::PointerCoercion(PointerCoercion::ClosureFnPointer(safety), _) => {
                let ty::Closure(_, args) = from.kind() else { return Err(NoSolution) };
                let signature = tcx.signature_unclosure(args.as_closure().sig(), safety);
                ocx.sub(cause, env, Ty::new_fn_ptr(tcx, signature), to)?;
            }
            CastKind::PointerCoercion(PointerCoercion::UnsafeFnPointer, _) => {
                let signature = ocx.normalize(cause, env, Unnormalized::new_wip(from.fn_sig(tcx)));
                ocx.sub(cause, env, tcx.safe_to_unsafe_fn_ty(signature), to)?;
            }
            CastKind::PointerCoercion(PointerCoercion::MutToConstPointer, _) => {
                ocx.sub(cause, env, pointee(from)?, pointee(to)?)?;
            }
            CastKind::PointerCoercion(PointerCoercion::ArrayToPointer, _) => {
                let element = pointee(from)?.builtin_index().ok_or(NoSolution)?;
                ocx.sub(cause, env, element, pointee(to)?)?;
            }
            CastKind::PointerCoercion(PointerCoercion::Unsize, _) => {
                let item = tcx.require_lang_item(LangItem::CoerceUnsized, DUMMY_SP);
                let bound = ty::TraitRef::new(tcx, item, [from, to]);
                ocx.register_obligation(Obligation::new(tcx, cause.clone(), env, bound));
            }
            CastKind::PtrToPtr => self.pointer_cast(ocx, cause, pointee(from)?, pointee(to)?)?,
            _ => {}
        }
        Ok(())
    }

    /// Between raw pointers, only the regions of trait objects have to agree.
    fn pointer_cast(
        &self,
        ocx: &ObligationCtxt<'_, 'tcx>,
        cause: &ObligationCause<'tcx>,
        from: Ty<'tcx>,
        to: Ty<'tcx>,
    ) -> std::result::Result<(), NoSolution> {
        let tcx = self.tcx;
        if self.infcx().type_is_sized_modulo_regions(self.env, to) {
            let sized = ty::TraitRef::new(tcx, tcx.require_lang_item(LangItem::Sized, DUMMY_SP), [to]);
            ocx.register_obligation(Obligation::new(tcx, cause.clone(), self.env, sized));
            return Ok(());
        }
        let tail = |ty| {
            let normalize = |ty| ocx.normalize(cause, self.env, ty);
            tcx.struct_tail_raw(ty, cause, normalize, || {})
        };
        if let (ty::Dynamic(from, from_region), ty::Dynamic(to, to_region)) = (tail(from).kind(), tail(to).kind()) {
            let object = |bounds: &'tcx ty::List<ty::PolyExistentialPredicate<'tcx>>, region| {
                let bounds: Vec<_> = bounds.without_auto_traits().collect();
                Ty::new_dynamic(tcx, tcx.mk_poly_existential_predicates(&bounds), region)
            };
            if from.principal().is_some() {
                ocx.sub(cause, self.env, object(from, from_region), object(to, to_region))?;
            } else {
                let [from, to] = [from_region, to_region].map(|region| Ty::new_imm_ref(tcx, region, tcx.types.unit));
                ocx.sub(cause, self.env, from, to)?;
            }
        }
        Ok(())
    }

    /// Which regions of the signature the generic parameters are known to outlive. Covers all parameters that a plan
    /// made here has mentioned. The bounds are those that the signature implies.
    pub fn known_generics(
        &self,
        bounds: &RegionBoundPairs<'tcx>,
        is_known: impl Fn(Slot, usize) -> bool,
    ) -> Vec<(Generic, Slot)> {
        let mut found = Vec::new();
        for &Generic(n) in self.planner.generics_of.get(&self.env).into_iter().flatten() {
            let (_, ty) = self.planner.generics[n as usize];
            // Of a parameter only bounds can say what it outlives.
            if let ty::Param(param) = ty.kind()
                && !bounds.iter().any(|ty::OutlivesClause(kind, _)| *kind == GenericKind::Param(param))
                && !self.known.iter().any(|bound| bound.skip_binder().0 == ty)
            {
                continue;
            }
            let mut demands = Demands::default();
            self.type_outlives(&mut demands, ty, self.tcx.lifetimes.re_static, bounds);
            let slots = (0..self.universals.len()).filter(|&region| {
                let holds = |bound: &VerifyBound<'tcx>| self.holds(ty, bound, &|known| is_known(known, region));
                demands.generics.iter().any(|(_, _, bound)| holds(bound))
            });
            found.extend(slots.map(|region| (Generic(n), Slot::universal(region))));
            let is_static = |bound: &VerifyBound<'tcx>| self.holds(ty, bound, &|known| known == STATIC);
            if demands.generics.iter().any(|(_, _, bound)| is_static(bound)) {
                found.push((Generic(n), STATIC));
            }
        }
        found
    }

    fn holds(&self, ty: Ty<'tcx>, bound: &VerifyBound<'tcx>, is_enough: &dyn Fn(Slot) -> bool) -> bool {
        match bound {
            VerifyBound::OutlivedBy(region) => self.named(*region).is_some_and(is_enough),
            VerifyBound::IsEmpty => false,
            VerifyBound::AnyBound(all) => all.iter().any(|bound| self.holds(ty, bound, is_enough)),
            VerifyBound::AllBounds(all) => all.iter().all(|bound| self.holds(ty, bound, is_enough)),
            VerifyBound::IfEq(bound) => {
                let region = rustc_infer::infer::outlives::test_type_match::extract_verify_if_eq(self.tcx, bound, ty);
                region.and_then(|region| self.named(region)).is_some_and(is_enough)
            }
        }
    }
}
