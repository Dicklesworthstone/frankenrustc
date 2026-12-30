//! Types and constants by number, and what Custody asks about them. Cortex says whether something happens when a value goes
//! away, whether it is copied and whether there can be one. For the few types that it cannot tell this about, and for the
//! questions that only patterns have, rustc's queries answer. Each question is asked once: per crate if the answer is the
//! same everywhere, otherwise per body.

pub mod constants;

use std::ops::ControlFlow;
use std::time::Instant;

use frc_base::{Term, Terms};
use frc_cortex::facts::{Clause, World};
use frc_cortex::infer::{Checks, Stop};
use frc_cortex::nature::Nature;
use frc_cortex::types::Def;
use frc_custody::body::{self, Constant, Pointer};
use frc_custody::build::{Common, Length, Limits, Number, Shift, Type, Types};
use frc_custody::patterns::{Rest, Shape, Values};
use rustc_abi::{FieldIdx, VariantIdx};
use rustc_attr_ir::lang_items::LangItem;
use rustc_data_structures::fx::{FxHashMap, FxIndexMap, FxIndexSet};
use rustc_hir::Safety;
use rustc_hir::def::{CtorKind, DefKind};
use rustc_hir::def_id::{DefId, LocalDefId, LocalModId};
use rustc_middle::mir::interpret::Scalar;
use rustc_middle::mir::{self, CastKind, CoercionSource, ConstValue};
use rustc_middle::ty::adjustment::PointerCoercion;
use rustc_middle::ty::inhabitedness::InhabitedPredicate;
use rustc_middle::ty::util::IntTypeExt;
use rustc_middle::ty::{
    self, CallerBoundsIterator, CanonicalUserType, GenericArg, OpaqueTypeKey, Ty, TyCtxt, TypeSuperVisitable,
    TypeVisitable, TypeVisitableExt, TypeVisitor, Unnormalized,
};
use rustc_span::{DUMMY_SP, Symbol, sym};

use crate::facts::{Aliases, Items, known};

/// No type.
const NONE: u32 = u32::MAX;
/// The answer is the same in every body.
const ALWAYS: u32 = u32::MAX;

/// Why Cortex cannot answer in some bodies.
const KNOWN: &str = "an `impl Trait` in a body that knows what it is";

/// What Cortex or rustc said, and in which body. No body has the number 0.
#[derive(Clone, Copy, Default)]
struct Answer {
    is_so: bool,
    given_in: u32,
}

struct Entry<'tcx> {
    ty: Ty<'tcx>,
    /// The same for Cortex, if somebody has asked, and if it has a form for every part.
    term: Option<Option<Term>>,
    /// It mentions parameters or types that only some bodies can look into.
    depends_on_body: bool,
    /// There is an `impl Trait` in it.
    has_opaque: bool,
    /// It can implement `Copy`, or not, as a whole. For the others that follows from what they consist of.
    is_nominal: bool,
    itself: Option<Type>,
    needs_drop: Answer,
    is_copy: Answer,
    can_exist: Answer,
    can_wait: Answer,
    /// It can change behind a shared reference.
    has_cells: Answer,
    reference: u32,
    unique_reference: u32,
    pointer: u32,
    flagged: u32,
    behind: u32,
    element: u32,
    discriminant: u32,
    length: Option<Option<Length>>,
    limits: Option<Limits>,
    discriminants: Vec<u128>,
    // What only patterns need.
    /// An `impl Trait` of this crate, which some bodies can look into.
    is_opaque: bool,
    /// Whether it has values for whoever looks into them.
    has_values: Answer,
    shape: Option<Shape>,
    /// What the variants without fields are called, if this is an enum, maybe behind references.
    plain_variants: Option<Box<[u32]>>,
}

/// What Cortex knows about the items of a crate.
#[derive(Clone, Copy)]
pub struct Facts<'tcx> {
    world: &'tcx World<Items<'tcx, 'tcx>>,
    terms: &'tcx Terms,
    has_wrong_items: bool,
}

/// Whether rustc rejects a type of the crate, or how one of them implements `Drop`. rustc checks this before any body, and
/// goes on without the wrong `Drop`. Whatever Cortex says about such types, the program is rejected.
fn has_wrong_items(tcx: TyCtxt<'_>) -> bool {
    let is_wrong = |def: LocalDefId| {
        matches!(tcx.def_kind(def), DefKind::Struct | DefKind::Enum | DefKind::Union) && {
            // An `impl Drop` for only some instances of a type is found here. Nothing but the message tells.
            tcx.ensure_ok().adt_destructor(def);
            tcx.ensure_result().check_well_formed(def).is_err()
        }
    };
    let has_wrong_drop =
        || tcx.lang_items().drop_trait().is_some_and(|of| tcx.ensure_result().coherent_trait(of).is_err());
    has_wrong_drop() || tcx.hir_crate_items(()).definitions().any(is_wrong) || tcx.dcx().has_errors().is_some()
}

impl<'tcx> Facts<'tcx> {
    /// None of them is loaded yet. They stay until the process ends, as what rustc knows does.
    pub fn new(tcx: TyCtxt<'tcx>) -> Self {
        let terms = Box::leak(Box::new(Terms::new(None)));
        // Like rustc, which tries again with twice the limit and then only warns.
        let depth = 2 * tcx.recursion_limit().0;
        let known = |items: &Items<'tcx, 'tcx>, one| known(tcx, one).map(|item| items.def(item));
        let world = Box::leak(Box::new(World::new(Items::new(tcx, terms), depth, known)));
        Facts { world, terms, has_wrong_items: has_wrong_items(tcx) }
    }
}

/// What Cortex knows about a body as soon as it has checked it.
#[derive(Clone, Copy)]
struct Surroundings<'tcx> {
    environment: &'tcx [Clause],
    /// The clauses that count only if nothing else answers.
    last_resort: &'tcx [Clause],
    /// The module of the body and those around it.
    modules: &'tcx [Def],
    /// The item that the body belongs to, together with the closures in it.
    root: DefId,
}

/// One for a crate.
pub struct Table<'tcx> {
    tcx: TyCtxt<'tcx>,
    items: &'tcx Items<'tcx, 'tcx>,
    nature: Nature<'tcx, 'tcx, Items<'tcx, 'tcx>>,
    surroundings: Option<Surroundings<'tcx>>,
    /// Cortex has heard of the body.
    is_introduced: bool,
    /// What holds in a body, and what counts only as a last resort.
    environments: FxHashMap<ty::ParamEnv<'tcx>, [&'tcx [Clause]; 2]>,
    modules: FxHashMap<LocalModId, &'tcx [Def]>,
    /// What the closures of an item hold.
    captures: FxHashMap<DefId, FxIndexMap<Def, Vec<Term>>>,
    /// How many types [`Table::prepare`] has seen.
    prepared: usize,
    /// For a control: Cortex does not hear of the clauses of a body.
    is_deaf: bool,
    /// For another control: nothing seems to change behind a shared reference.
    pub sees_no_cells: bool,
    /// See the function with this name.
    has_wrong_items: bool,
    /// Types as rustc has them. Several can be the same without their regions.
    numbers: FxHashMap<Ty<'tcx>, u32>,
    types: Vec<Entry<'tcx>>,
    constants: FxIndexSet<mir::Const<'tcx>>,
    /// Types that the program wrote, each with what was inferred for it.
    written: FxIndexSet<(CanonicalUserType<'tcx>, Ty<'tcx>)>,
    shifts: FxHashMap<(u32, u32), Shift>,
    sizes: FxHashMap<u64, Constant>,
    array_equal: FxHashMap<u32, Constant>,
    str_equal: Option<Constant>,
    compare_bytes: Option<Constant>,
    common: Option<Common>,
    /// The type of a field, by type, variant and field, and in which body that is so.
    fields: FxHashMap<(u32, u32, u32), (body::Ty, u32)>,
    /// Whether a variant of a type has values.
    variants: FxHashMap<(u32, u32), Answer>,
    /// Whether the value of a constant may need a drop, and whether it may have a cell in it.
    flaws: FxHashMap<DefId, [bool; 2]>,
    body: u32,
    env: ty::TypingEnv<'tcx>,
    /// The one in which rustc asks whether a value needs a drop or has a size. With the new trait solver it looks into
    /// fewer types than `env`.
    outer_env: ty::TypingEnv<'tcx>,
    /// The body has a clause about types without parameters, such as `String: Copy`. What it says about them counts
    /// nowhere else, and what others say does not count here.
    has_own_facts: bool,
    /// The body and its module.
    within: Option<(LocalDefId, LocalModId)>,
    asked: Asked,
}

/// Who answered questions about types.
#[derive(Default)]
pub struct Asked {
    /// How many Cortex answered.
    pub cortex: u64,
    /// Why rustc's trait solver and its queries about types had to answer, how often, and how many nanoseconds that took.
    pub rustc: FxIndexMap<&'static str, [u64; 2]>,
}

impl Asked {
    pub fn add(&mut self, other: Asked) {
        self.cortex += other.cortex;
        for (why, [questions, nanoseconds]) in other.rustc {
            let total = self.rustc.entry(why).or_default();
            total[0] += questions;
            total[1] += nanoseconds;
        }
    }
}

/// Stops at types that Cortex does not take apart. It has one kind for all of them, and says that nothing happens when such
/// a value goes away.
struct Whole<'tcx>(TyCtxt<'tcx>);

impl<'tcx> TypeVisitor<TyCtxt<'tcx>> for Whole<'tcx> {
    type Result = ControlFlow<()>;

    fn visit_ty(&mut self, ty: Ty<'tcx>) -> ControlFlow<()> {
        let is_whole = match ty.kind() {
            ty::Coroutine(def, _) => !self.0.coroutine_is_async(def),
            ty::Alias(_, alias) => matches!(alias.kind, ty::Inherent { .. }),
            ty::CoroutineClosure(..) | ty::CoroutineWitness(..) | ty::UnsafeBinder(..) => true,
            ty::View(..) | ty::Error(_) => true,
            _ => false,
        };
        if is_whole { ControlFlow::Break(()) } else { ty.super_visit_with(self) }
    }
}

/// The kind of a cast for Custody. Whether the program wrote `as` is not part of it.
pub fn cast(kind: CastKind) -> u8 {
    match kind {
        CastKind::PointerExposeProvenance => 0,
        CastKind::PointerWithExposedProvenance => 1,
        CastKind::IntToInt => 2,
        CastKind::FloatToInt => 3,
        CastKind::FloatToFloat => 4,
        CastKind::IntToFloat => 5,
        CastKind::PtrToPtr => 6,
        CastKind::FnPtrToPtr => 7,
        CastKind::PointerCoercion(coercion, _) => pointer(coercion),
        CastKind::Transmute => 16,
        _ => 17,
    }
}

/// The kind that has a number, as far as the borrow checker asks for it. All those that demand nothing from regions become
/// the same one.
pub fn kind(number: u8) -> CastKind {
    let safety = |first| if number == first { Safety::Safe } else { Safety::Unsafe };
    let coercion = match number {
        6 => return CastKind::PtrToPtr,
        8 | 9 => PointerCoercion::ReifyFnPointer(safety(8)),
        10 | 11 => PointerCoercion::ClosureFnPointer(safety(10)),
        12 => PointerCoercion::UnsafeFnPointer,
        13 => PointerCoercion::MutToConstPointer,
        14 => PointerCoercion::ArrayToPointer,
        15 => PointerCoercion::Unsize,
        _ => return CastKind::IntToInt,
    };
    CastKind::PointerCoercion(coercion, CoercionSource::Implicit)
}

/// The same for a coercion of a pointer.
pub fn pointer(coercion: PointerCoercion) -> u8 {
    match coercion {
        PointerCoercion::ReifyFnPointer(safety) => 8 + u8::from(safety.is_unsafe()),
        PointerCoercion::ClosureFnPointer(safety) => 10 + u8::from(safety.is_unsafe()),
        PointerCoercion::UnsafeFnPointer => 12,
        PointerCoercion::MutToConstPointer => 13,
        PointerCoercion::ArrayToPointer => 14,
        PointerCoercion::Unsize => 15,
    }
}

impl<'tcx> Table<'tcx> {
    pub fn new(tcx: TyCtxt<'tcx>, facts: Facts<'tcx>, is_deaf: bool) -> Self {
        Table {
            tcx,
            items: &facts.world.loader,
            nature: Nature::new(facts.world, facts.terms),
            surroundings: None,
            is_introduced: false,
            environments: FxHashMap::default(),
            modules: FxHashMap::default(),
            captures: FxHashMap::default(),
            prepared: 0,
            is_deaf,
            sees_no_cells: false,
            has_wrong_items: facts.has_wrong_items,
            numbers: FxHashMap::default(),
            types: Vec::new(),
            constants: FxIndexSet::default(),
            written: FxIndexSet::default(),
            shifts: FxHashMap::default(),
            sizes: FxHashMap::default(),
            array_equal: FxHashMap::default(),
            str_equal: None,
            compare_bytes: None,
            common: None,
            fields: FxHashMap::default(),
            variants: FxHashMap::default(),
            flaws: FxHashMap::default(),
            body: 0,
            env: ty::TypingEnv::fully_monomorphized(),
            outer_env: ty::TypingEnv::fully_monomorphized(),
            has_own_facts: false,
            within: None,
            asked: Asked::default(),
        }
    }

    /// What was asked since the last call.
    pub fn take_asked(&mut self) -> Asked {
        std::mem::take(&mut self.asked)
    }

    /// Asks rustc, because Cortex cannot answer or is not asked yet. The thread is not interrupted often enough to need
    /// the exact clock here, which would take longer than an answer.
    fn ask_rustc<T>(&mut self, why: &'static str, question: impl FnOnce(&Self) -> T) -> T {
        let start = Instant::now();
        let answer = question(self);
        let [questions, nanoseconds] = self.asked.rustc.entry(why).or_default();
        *questions += 1;
        *nanoseconds += start.elapsed().as_nanos() as u64;
        answer
    }

    /// Asks Cortex. An error is the reason why rustc has to answer.
    fn ask(
        &mut self,
        ty: body::Ty,
        question: impl FnOnce(&mut Nature<'tcx, 'tcx, Items<'tcx, 'tcx>>, Term) -> Checks<bool>,
    ) -> Result<bool, &'static str> {
        if self.has_wrong_items {
            return Err("a crate with a wrong type or a wrong `Drop`");
        }
        if self.has_own_facts {
            return Err("a clause about types without parameters");
        }
        let term = self.term(ty).ok_or("a type that Cortex does not take apart")?;
        if !self.is_introduced {
            self.introduce();
        }
        let answer = question(&mut self.nature, term);
        let answer = answer.map_err(|(Stop::Unsupported(why) | Stop::Unknown(why) | Stop::Mismatch(why))| why)?;
        self.asked.cortex += 1;
        Ok(answer)
    }

    fn term(&mut self, ty: body::Ty) -> Option<Term> {
        if let Some(term) = self.entry(ty).term {
            return term;
        }
        let of = self.type_of(ty);
        let has_whole = of.visit_with(&mut Whole(self.tcx)).is_break();
        let term = (!has_whole).then(|| self.items.ty(of, Aliases::Rigid));
        self.entry_mut(ty).term = Some(term);
        term
    }

    /// Prepares questions about all types that rustc's type checker found in an item and its closures.
    pub fn receive(&mut self, def: LocalDefId) -> Vec<body::Ty> {
        let results = self.tcx.typeck(def);
        let mut all = Vec::new();
        all.extend(results.node_types().items_in_stable_order().into_iter().map(|(_, &ty)| self.number(ty)));
        for (_, adjustments) in results.adjustments().items_in_stable_order() {
            all.extend(adjustments.iter().map(|adjustment| self.number(adjustment.target)));
        }
        all.sort_unstable_by_key(|ty| ty.0);
        all.dedup();
        self.prepare(def);
        all
    }

    /// Asks Cortex everything about these types. After that it has the facts about items that the answers rest on.
    pub fn load(&mut self, def: LocalDefId, types: &[body::Ty]) {
        self.enter(def);
        for &ty in types {
            // It does not matter here if there is no answer.
            let _ = self.ask(ty, Nature::needs_drop);
            let _ = self.ask(ty, Nature::is_copy);
            let _ = self.ask(ty, Nature::can_exist);
        }
    }

    /// Brings what Cortex knows after it has checked a body into its form. All types that the tree of the body mentions
    /// have to be here already. This is on no clock, because Cortex works with nothing else.
    pub fn prepare(&mut self, def: LocalDefId) {
        for n in self.prepared..self.types.len() {
            let ty = body::Ty(n as u32);
            if self.term(ty).is_none() {
                continue;
            }
            for part in self.type_of(ty).walk().filter_map(|part| part.as_type()) {
                if let ty::Closure(closure, args) = part.kind() {
                    let types = args.as_closure().upvar_tys().iter().map(|ty| self.items.ty(ty, Aliases::Rigid));
                    let captures = self.captures.entry(self.tcx.typeck_root_def_id(closure)).or_default();
                    captures.insert(self.items.def(closure), types.collect());
                }
            }
        }
        self.prepared = self.types.len();
        let (tcx, items) = (self.tcx, self.items);
        let clauses = *self.environments.entry(tcx.param_env(def)).or_insert_with(|| {
            let (environment, last_resort) = (items.environment(def.to_def_id()), items.last_resort(def.to_def_id()));
            [environment, last_resort].map(|clauses| &*Box::leak(clauses.into_boxed_slice()))
        });
        let module = tcx.parent_module_from_def_id(def);
        let modules = self.modules.entry(module).or_insert_with(|| {
            let modules = std::iter::successors(Some(module.to_def_id()), |&of| tcx.opt_parent(of));
            Box::leak(modules.map(|of| items.def(of)).collect())
        });
        let [environment, last_resort] = if self.is_deaf { [&[][..]; 2] } else { clauses };
        let root = tcx.typeck_root_def_id(def.to_def_id());
        self.surroundings = Some(Surroundings { environment, last_resort, modules, root });
    }

    /// The next questions are about another body, for which everything is prepared.
    pub fn enter(&mut self, def: LocalDefId) {
        self.is_introduced = false;
        self.body += 1;
        let clauses_before = self.env.param_env;
        self.env = ty::TypingEnv::post_typeck_through_borrowck_for_mir_build(self.tcx, def);
        let clauses = self.env.param_env;
        self.outer_env = ty::TypingEnv::new(clauses, ty::TypingMode::non_body_analysis());
        if clauses != clauses_before {
            let mut all = clauses.caller_bounds().trait_clauses(self.tcx).iter();
            self.has_own_facts = !clauses.is_empty() && all.any(|clause| !clause.has_non_region_param());
        }
        self.within = Some((def, self.tcx.parent_module_from_def_id(def)));
    }

    /// Tells Cortex which body the next questions are about. Most bodies have none that is not answered already.
    fn introduce(&mut self) {
        let Surroundings { environment, last_resort, modules, root } = self.surroundings.expect("the body is prepared");
        self.nature.enter(environment, modules);
        self.nature.enter_last_resort(last_resort);
        for (closure, types) in self.captures.get(&root).into_iter().flatten() {
            self.nature.capture(*closure, types.clone());
        }
        self.is_introduced = true;
    }

    fn within(&self) -> (LocalDefId, LocalModId) {
        self.within.expect("a body is entered")
    }

    pub fn len(&self) -> usize {
        self.types.len()
    }

    pub fn number(&mut self, ty: Ty<'tcx>) -> body::Ty {
        if let Some(&number) = self.numbers.get(&ty) {
            return body::Ty(number);
        }
        let erased = self.tcx.erase_and_anonymize_regions(ty);
        let number = match self.numbers.get(&erased) {
            Some(&number) => number,
            None => {
                let number = self.types.len() as u32;
                self.types.push(Entry {
                    ty: erased,
                    term: None,
                    depends_on_body: erased.has_param() || erased.has_aliases(),
                    has_opaque: erased.has_opaque_types(),
                    is_nominal: matches!(erased.kind(), ty::Adt(..) | ty::Closure(..) | ty::Param(_) | ty::Alias(..)),
                    itself: None,
                    needs_drop: Answer::default(),
                    is_copy: Answer::default(),
                    can_exist: Answer::default(),
                    can_wait: Answer::default(),
                    has_cells: Answer::default(),
                    reference: NONE,
                    unique_reference: NONE,
                    pointer: NONE,
                    flagged: NONE,
                    behind: NONE,
                    element: NONE,
                    discriminant: NONE,
                    length: None,
                    limits: None,
                    discriminants: Vec::new(),
                    is_opaque: opaque(erased).is_some(),
                    has_values: Answer::default(),
                    shape: None,
                    plain_variants: None,
                });
                self.numbers.insert(erased, number);
                number
            }
        };
        self.numbers.insert(ty, number);
        body::Ty(number)
    }

    pub fn type_of(&self, ty: body::Ty) -> Ty<'tcx> {
        self.entry(ty).ty
    }

    pub fn constant(&mut self, constant: mir::Const<'tcx>) -> Constant {
        let erased = self.tcx.erase_and_anonymize_regions(constant);
        Constant(self.constants.insert_full(erased).0 as u32)
    }

    pub fn constant_of(&self, constant: Constant) -> mir::Const<'tcx> {
        self.constants[constant.0 as usize]
    }

    pub fn written(&mut self, written: &CanonicalUserType<'tcx>, inferred: Ty<'tcx>) -> u32 {
        let inferred = self.tcx.erase_and_anonymize_regions(inferred);
        self.written.insert_full((*written, inferred)).0 as u32
    }

    pub fn written_of(&self, written: u32) -> &(CanonicalUserType<'tcx>, Ty<'tcx>) {
        &self.written[written as usize]
    }

    #[inline]
    fn entry(&self, ty: body::Ty) -> &Entry<'tcx> {
        &self.types[ty.0 as usize]
    }

    #[inline]
    fn entry_mut(&mut self, ty: body::Ty) -> &mut Entry<'tcx> {
        &mut self.types[ty.0 as usize]
    }

    fn bits(&mut self, bits: u128, ty: Ty<'tcx>) -> Constant {
        let size = ty.primitive_size(self.tcx);
        self.constant(mir::Const::Val(ConstValue::Scalar(Scalar::from_uint(bits, size)), ty))
    }

    fn function(&mut self, item: DefId, args: &[GenericArg<'tcx>]) -> Constant {
        let ty = self.tcx.type_of(item).instantiate(self.tcx, args).skip_norm_wip();
        self.constant(mir::Const::zero_sized(ty))
    }

    /// What rustc has said and what still counts in this body.
    #[inline]
    fn known(&self, answer: Answer) -> Option<bool> {
        self.counts(answer.given_in).then_some(answer.is_so)
    }

    #[inline]
    fn counts(&self, given_in: u32) -> bool {
        given_in == self.body || given_in == ALWAYS && !self.has_own_facts
    }

    /// Where an answer about this type counts.
    fn given_in(&self, ty: body::Ty) -> u32 {
        if self.has_own_facts || self.entry(ty).depends_on_body { self.body } else { ALWAYS }
    }

    /// `needs_drop_raw` passes over whatever is `Copy`, so one of the two answers can save the other question. That is
    /// so only if both are asked in the same environment.
    fn saves(&self, entry: &Entry<'tcx>, answer: Answer) -> bool {
        entry.is_nominal && self.known(answer) == Some(true) && self.env == self.outer_env
    }

    #[cold]
    fn find_whether_it_needs_drop(&mut self, ty: body::Ty) -> bool {
        let entry = self.entry(ty);
        let needs_drop = !self.saves(entry, entry.is_copy)
            && self.ask(ty, Nature::needs_drop).unwrap_or_else(|why| {
                self.ask_rustc(why, |table| table.type_of(ty).needs_drop(table.tcx, table.outer_env))
            });
        self.entry_mut(ty).needs_drop = Answer { is_so: needs_drop, given_in: self.given_in(ty) };
        needs_drop
    }

    #[cold]
    fn find_whether_it_is_copy(&mut self, ty: body::Ty) -> bool {
        let entry = self.entry(ty);
        let is_copy = !self.saves(entry, entry.needs_drop)
            && self.look_into(ty).and_then(|()| self.ask(ty, Nature::is_copy)).unwrap_or_else(|why| {
                self.ask_rustc(why, |table| table.tcx.type_is_copy_modulo_regions(table.env, table.type_of(ty)))
            });
        self.entry_mut(ty).is_copy = Answer { is_so: is_copy, given_in: self.given_in(ty) };
        is_copy
    }

    #[cold]
    fn find_whether_it_can_wait(&mut self, ty: body::Ty) -> bool {
        let of = self.type_of(ty);
        let can_wait = of.is_coroutine()
            || self.ask_rustc("whether a drop may have to wait", |table| {
                of.is_async_drop(table.tcx, table.env) || of.needs_async_drop(table.tcx, table.env)
            });
        self.entry_mut(ty).can_wait = Answer { is_so: can_wait, given_in: self.given_in(ty) };
        can_wait
    }

    #[cold]
    fn find_itself(&mut self, ty: body::Ty) -> Type {
        let of = self.type_of(ty);
        let itself = Type {
            is_opaque: of.is_opaque(),
            has_variants: match of.kind() {
                ty::Adt(adt, _) => adt.is_enum() && (adt.variants().len() > 1 || adt.is_variant_list_non_exhaustive()),
                _ => false,
            },
            number: match of.kind() {
                ty::Int(_) => Number::Signed,
                ty::Uint(_) => Number::Unsigned,
                _ => Number::Other,
            },
            pointer: match of.kind() {
                ty::Ref(_, _, ty::Mutability::Not) => Some(Pointer::Shared),
                ty::Ref(_, _, ty::Mutability::Mut) => Some(Pointer::Unique),
                ty::RawPtr(_, ty::Mutability::Not) => Some(Pointer::RawConst),
                ty::RawPtr(_, ty::Mutability::Mut) => Some(Pointer::RawMut),
                _ => of.is_box().then_some(Pointer::Box),
            },
        };
        self.entry_mut(ty).itself = Some(itself);
        itself
    }

    /// Cortex does not look into an `impl Trait`. If this body can, that is an error with the reason.
    fn look_into(&self, ty: body::Ty) -> Result<(), &'static str> {
        let is_known = self.entry(ty).has_opaque && self.env != self.outer_env;
        if is_known { Err(KNOWN) } else { Ok(()) }
    }

    #[cold]
    fn find_whether_it_can_exist(&mut self, ty: body::Ty) -> bool {
        // A field may be an `impl Trait` without the type saying so.
        let is_known = self.env != self.outer_env;
        let answer = if is_known { Err(KNOWN) } else { self.ask(ty, Nature::can_exist) };
        let answer = match answer {
            // For types that consist of others it can depend on what this module can see.
            Ok(is_so) => {
                let is_same = !matches!(self.type_of(ty).kind(), ty::Adt(..) | ty::Tuple(_) | ty::Array(..));
                Answer { is_so, given_in: if is_same { ALWAYS } else { self.body } }
            }
            Err(why) => self.ask_rustc(why, |table| match table.type_of(ty).inhabited_predicate(table.tcx) {
                InhabitedPredicate::True => Answer { is_so: true, given_in: ALWAYS },
                InhabitedPredicate::False => Answer { is_so: false, given_in: ALWAYS },
                // It depends on parameters, or on whether this module can see a private field.
                other => Answer { is_so: other.apply(table.tcx, table.env, table.within().1), given_in: table.body },
            }),
        };
        self.entry_mut(ty).can_exist = answer;
        answer.is_so
    }

    // What only patterns need.

    /// What this body knows an `impl Trait` to be.
    fn hidden(&self, key: OpaqueTypeKey<'tcx>) -> Option<Ty<'tcx>> {
        let hidden = self.tcx.typeck(self.within().0).hidden_types.get(&key.def_id)?;
        Some(hidden.ty.instantiate(self.tcx, key.args).skip_norm_wip())
    }

    /// The same as `can_exist`, but it looks into each `impl Trait` that this body knows.
    fn apply(&self, predicate: InhabitedPredicate<'tcx>) -> Answer {
        match predicate {
            InhabitedPredicate::True => Answer { is_so: true, given_in: ALWAYS },
            InhabitedPredicate::False => Answer { is_so: false, given_in: ALWAYS },
            other => {
                let module = self.within().1;
                let is_so = other.apply_revealing_opaque(self.tcx, self.env, module, &|key| self.hidden(key));
                Answer { is_so, given_in: self.body }
            }
        }
    }

    #[cold]
    fn find_whether_it_has_values(&mut self, ty: body::Ty) -> bool {
        let answer = if self.entry(ty).has_opaque {
            let why = "whether an `impl Trait` has values";
            self.ask_rustc(why, |table| table.apply(table.type_of(ty).inhabited_predicate(table.tcx)))
        } else {
            self.can_exist(ty);
            self.entry(ty).can_exist
        };
        self.entry_mut(ty).has_values = answer;
        answer.is_so
    }

    fn variant_has_values(&mut self, ty: body::Ty, variant: VariantIdx) -> bool {
        let key = (ty.0, variant.as_u32());
        if let Some(is_so) = self.variants.get(&key).and_then(|&answer| self.known(answer)) {
            return is_so;
        }
        let ty::Adt(adt, args) = self.type_of(ty).kind() else { unreachable!("only enums have variants") };
        let answer = self.ask_rustc("whether a variant has values", |table| {
            table.apply(adt.variant(variant).inhabited_predicate(table.tcx).instantiate(table.tcx, args))
        });
        self.variants.insert(key, answer);
        answer.is_so
    }

    /// Without the names that this body can look through, such as `<Vec<T> as Deref>::Target`.
    pub fn normal(&self, ty: Unnormalized<'tcx, Ty<'tcx>>) -> Ty<'tcx> {
        self.tcx.try_normalize_erasing_regions(self.env, ty).unwrap_or_else(|_| ty.skip_norm_wip())
    }

    fn field(&mut self, ty: body::Ty, variant: u32, field: u32) -> body::Ty {
        let key = (ty.0, variant, field);
        if let Some(&(number, given_in)) = self.fields.get(&key)
            && self.counts(given_in)
        {
            return number;
        }
        let found = match self.type_of(ty).kind() {
            ty::Tuple(types) => types[field as usize],
            ty::Adt(adt, args) => {
                let field = &adt.variant(VariantIdx::from_u32(variant)).fields[FieldIdx::from_u32(field)];
                self.ask_rustc("the type of a field in a pattern", |table| table.normal(field.ty(table.tcx, args)))
            }
            _ => unreachable!("it has fields"),
        };
        let number = self.number(found);
        self.fields.insert(key, (number, self.given_in(ty)));
        number
    }

    /// See `ctors_for_ty` in `compiler/rustc_pattern_analysis/src/rustc.rs`.
    #[cold]
    fn find_shape(&mut self, ty: body::Ty) -> Shape {
        let of = self.type_of(ty);
        let integer = |is_signed| Shape::Integer {
            bits: of.primitive_size(self.tcx).bits() as u32,
            has_ends: !of.is_ptr_sized_integral(),
            is_signed,
        };
        let shape = match of.kind() {
            ty::Bool => Shape::Bool,
            ty::Char => Shape::Char,
            ty::Int(_) => integer(true),
            ty::Uint(_) => integer(false),
            ty::Slice(_) => Shape::List(None),
            ty::Array(_, len) => Shape::List(len.try_to_target_usize(self.tcx)),
            ty::Adt(adt, _) if adt.is_enum() => Shape::Enum {
                variants: adt.variants().len() as u32,
                is_open: adt.variant_list_has_applicable_non_exhaustive(),
            },
            ty::Adt(adt, _) if adt.is_union() => Shape::Union,
            ty::Adt(..) | ty::Tuple(_) => Shape::Struct,
            ty::Ref(..) => Shape::Reference,
            ty::Never => Shape::Never,
            _ => Shape::Other,
        };
        self.entry_mut(ty).shape = Some(shape);
        shape
    }

    /// Another type that belongs to this one. It is looked up once.
    #[inline]
    fn related(
        &mut self,
        ty: body::Ty,
        slot: for<'e> fn(&'e mut Entry<'tcx>) -> &'e mut u32,
        find: impl FnOnce(TyCtxt<'tcx>, Ty<'tcx>) -> Ty<'tcx>,
    ) -> body::Ty {
        let known = *slot(self.entry_mut(ty));
        if known != NONE {
            return body::Ty(known);
        }
        let found = find(self.tcx, self.type_of(ty));
        let found = self.number(found);
        *slot(self.entry_mut(ty)) = found.0;
        found
    }
}

impl<'tcx> Types for Table<'tcx> {
    #[inline]
    fn of(&mut self, ty: body::Ty) -> Type {
        self.entry(ty).itself.unwrap_or_else(|| self.find_itself(ty))
    }

    #[inline]
    fn needs_drop(&mut self, ty: body::Ty) -> bool {
        self.known(self.entry(ty).needs_drop).unwrap_or_else(|| self.find_whether_it_needs_drop(ty))
    }

    #[inline]
    fn is_copy(&mut self, ty: body::Ty) -> bool {
        self.known(self.entry(ty).is_copy).unwrap_or_else(|| self.find_whether_it_is_copy(ty))
    }

    #[inline]
    fn can_wait(&mut self, ty: body::Ty) -> bool {
        self.known(self.entry(ty).can_wait).unwrap_or_else(|| self.find_whether_it_can_wait(ty))
    }

    /// Only bodies with `#![feature(unsized_fn_params)]` ask this.
    fn is_sized(&mut self, ty: body::Ty) -> bool {
        self.ask_rustc("whether a type has a size", |table| table.type_of(ty).is_sized(table.tcx, table.outer_env))
    }

    fn common(&mut self) -> Common {
        if let Some(common) = self.common {
            return common;
        }
        let tcx = self.tcx;
        let types = &tcx.types;
        let common = Common {
            unit: self.number(types.unit),
            never: self.number(types.never),
            bool: self.number(types.bool),
            usize: self.number(types.usize),
            i32: self.number(types.i32),
            byte_pointer: self.number(Ty::new_imm_ptr(tcx, types.u8)),
            unit_value: self.constant(mir::Const::zero_sized(types.unit)),
            yes: self.constant(mir::Const::from_bool(tcx, true)),
            no: self.constant(mir::Const::from_bool(tcx, false)),
            int_to_int: cast(CastKind::IntToInt),
            pointer_to_pointer: cast(CastKind::PtrToPtr),
            transmute: cast(CastKind::Transmute),
            unsize: pointer(PointerCoercion::Unsize),
        };
        self.common = Some(common);
        common
    }

    #[inline]
    fn reference(&mut self, ty: body::Ty) -> body::Ty {
        self.related(ty, |entry| &mut entry.reference, |tcx, ty| Ty::new_imm_ref(tcx, tcx.lifetimes.re_erased, ty))
    }

    #[inline]
    fn pointer(&mut self, ty: body::Ty) -> body::Ty {
        self.related(ty, |entry| &mut entry.pointer, Ty::new_imm_ptr)
    }

    #[inline]
    fn flagged(&mut self, ty: body::Ty) -> body::Ty {
        self.related(ty, |entry| &mut entry.flagged, |tcx, ty| Ty::new_tup(tcx, &[ty, tcx.types.bool]))
    }

    #[inline]
    fn behind(&mut self, ty: body::Ty) -> body::Ty {
        self.related(ty, |entry| &mut entry.behind, |_, ty| ty.builtin_deref(true).expect("it points to something"))
    }

    #[inline]
    fn element(&mut self, ty: body::Ty) -> body::Ty {
        self.related(ty, |entry| &mut entry.element, |_, ty| ty.builtin_index().expect("it has elements"))
    }

    fn unlimited(&mut self, ty: body::Ty) -> Option<body::Ty> {
        let ty::Pat(number, _) = self.type_of(ty).kind() else { return None };
        Some(self.number(number))
    }

    fn length(&mut self, ty: body::Ty) -> Option<Length> {
        if let Some(length) = self.entry(ty).length {
            return length;
        }
        let length = match self.type_of(ty).kind() {
            ty::Array(_, len) => {
                let constant = self.constant(mir::Const::Ty(self.tcx.types.usize, len));
                Some(Length { constant, number: len.try_to_target_usize(self.tcx) })
            }
            _ => None,
        };
        self.entry_mut(ty).length = Some(length);
        length
    }

    fn limits(&mut self, ty: body::Ty) -> Limits {
        if let Some(limits) = self.entry(ty).limits {
            return limits;
        }
        let of = self.type_of(ty);
        let zero = self.bits(0, of);
        let mut limits = Limits { zero, minus_one: zero, least: zero };
        if matches!(of.kind(), ty::Int(_)) {
            let size = of.primitive_size(self.tcx);
            limits.minus_one = self.bits(size.unsigned_int_max(), of);
            limits.least = self.bits(1 << (size.bits() - 1), of);
        }
        self.entry_mut(ty).limits = Some(limits);
        limits
    }

    fn shift(&mut self, value: body::Ty, amount: body::Ty) -> Shift {
        if let Some(&shift) = self.shifts.get(&(value.0, amount.0)) {
            return shift;
        }
        let of = self.type_of(amount);
        let unsigned = match of.kind() {
            ty::Int(int) => Some(Ty::new_uint(self.tcx, int.to_unsigned())),
            _ => None,
        };
        let bits = self.type_of(value).primitive_size(self.tcx).bits();
        let shift = Shift {
            unsigned: unsigned.map(|unsigned| self.number(unsigned)),
            bits: self.bits(bits.into(), unsigned.unwrap_or(of)),
        };
        self.shifts.insert((value.0, amount.0), shift);
        shift
    }

    fn usize(&mut self, number: u64) -> Constant {
        if let Some(&constant) = self.sizes.get(&number) {
            return constant;
        }
        let constant = self.constant(mir::Const::from_usize(self.tcx, number));
        self.sizes.insert(number, constant);
        constant
    }

    #[inline]
    fn discriminant(&mut self, ty: body::Ty) -> body::Ty {
        let find = |tcx, ty: Ty<'tcx>| {
            let adt = ty.ty_adt_def().expect("only enums have a discriminant");
            adt.repr().discr_type().to_ty(tcx)
        };
        self.related(ty, |entry| &mut entry.discriminant, find)
    }

    fn discriminant_of(&mut self, ty: body::Ty, variant: u32) -> u128 {
        if self.entry(ty).discriminants.is_empty() {
            let adt = self.type_of(ty).ty_adt_def().expect("only enums have a discriminant");
            let all = adt.discriminants(self.tcx).map(|(_, discriminant)| discriminant.val).collect();
            self.entry_mut(ty).discriminants = all;
        }
        self.entry(ty).discriminants[variant as usize]
    }

    #[inline]
    fn can_exist(&mut self, ty: body::Ty) -> bool {
        self.known(self.entry(ty).can_exist).unwrap_or_else(|| self.find_whether_it_can_exist(ty))
    }

    fn str_equal(&mut self) -> Constant {
        if let Some(constant) = self.str_equal {
            return constant;
        }
        let tcx = self.tcx;
        let method = method(tcx, tcx.require_lang_item(LangItem::PartialEq, DUMMY_SP), sym::eq);
        let str = tcx.types.str_;
        let constant = self.function(method, &[str.into(), str.into()]);
        self.str_equal = Some(constant);
        constant
    }

    fn array_equal(&mut self, ty: body::Ty) -> Constant {
        if let Some(&constant) = self.array_equal.get(&ty.0) {
            return constant;
        }
        let item = self.tcx.require_lang_item(LangItem::RawEq, DUMMY_SP);
        let of = self.type_of(ty);
        let constant = self.function(item, &[of.into()]);
        self.array_equal.insert(ty.0, constant);
        constant
    }

    fn compare_bytes(&mut self) -> Constant {
        if let Some(constant) = self.compare_bytes {
            return constant;
        }
        let item = self.tcx.require_lang_item(LangItem::CompareBytes, DUMMY_SP);
        let constant = self.function(item, &[]);
        self.compare_bytes = Some(constant);
        constant
    }
}

impl<'tcx> Values for Table<'tcx> {
    #[inline]
    fn reveal(&mut self, ty: body::Ty) -> body::Ty {
        if !self.entry(ty).is_opaque {
            return ty;
        }
        let hidden = opaque(self.type_of(ty)).and_then(|key| self.hidden(key));
        hidden.map_or(ty, |hidden| self.number(hidden))
    }

    #[inline]
    fn shape(&mut self, ty: body::Ty) -> Shape {
        self.entry(ty).shape.unwrap_or_else(|| self.find_shape(ty))
    }

    #[inline]
    fn has_values(&mut self, ty: body::Ty) -> bool {
        self.known(self.entry(ty).has_values).unwrap_or_else(|| self.find_whether_it_has_values(ty))
    }

    fn fields(&mut self, ty: body::Ty, variant: u32) -> u32 {
        let len = match self.type_of(ty).kind() {
            ty::Tuple(types) => types.len(),
            ty::Adt(adt, _) => adt.variant(VariantIdx::from_u32(variant)).fields.len(),
            _ => unreachable!("it has fields"),
        };
        len as u32
    }

    fn field_has_values(&mut self, ty: body::Ty, variant: u32, field: u32) -> bool {
        let of = self.field(ty, variant, field);
        if self.has_values(of) {
            return true;
        }
        match self.type_of(ty).kind() {
            ty::Adt(adt, _) if !adt.is_enum() => {
                let field = &adt.non_enum_variant().fields[FieldIdx::from_u32(field)];
                !field.vis.is_accessible_from(self.within().1, self.tcx)
            }
            _ => false,
        }
    }

    fn rest(&mut self, ty: body::Ty, seen: &[u64]) -> Rest {
        let ty::Adt(adt, _) = self.type_of(ty).kind() else { unreachable!("only enums have variants") };
        let is_unseen = |n: VariantIdx| seen[n.as_usize() / 64] >> (n.as_usize() % 64) & 1 == 0;
        let unseen = || adt.variants().iter_enumerated().filter(|&(n, _)| is_unseen(n));
        if unseen().any(|(_, variant)| variant.fields.is_empty()) {
            return Rest::Values;
        }
        let mut rest = Rest::Nothing;
        for (n, _) in unseen() {
            if self.variant_has_values(ty, n) {
                return Rest::Values;
            }
            rest = Rest::Empty;
        }
        rest
    }

    fn has_variant(&mut self, ty: body::Ty, name: u32) -> bool {
        if let Some(names) = &self.entry(ty).plain_variants {
            return names.contains(&name);
        }
        let names: Box<[u32]> = match self.type_of(ty).peel_refs().kind() {
            ty::Adt(adt, _) if adt.is_enum() => {
                let plain = adt.variants().iter().filter(|variant| variant.ctor_kind() == Some(CtorKind::Const));
                plain.map(|variant| variant.name.as_u32()).collect()
            }
            _ => Box::default(),
        };
        let has_variant = names.contains(&name);
        self.entry_mut(ty).plain_variants = Some(names);
        has_variant
    }
}

/// An `impl Trait` that some bodies can look into.
fn opaque(ty: Ty<'_>) -> Option<OpaqueTypeKey<'_>> {
    let ty::Alias(ty::IsRigid::No, ty::AliasTy { kind: ty::Opaque { def_id }, args, .. }) = ty.kind() else {
        return None;
    };
    Some(OpaqueTypeKey { def_id: def_id.as_local()?, args })
}

fn method(tcx: TyCtxt<'_>, item: DefId, name: Symbol) -> DefId {
    let mut found = tcx.associated_items(item).filter_by_name_unhygienic(name);
    found.find(|item| item.is_fn()).expect("the trait has this method").def_id
}
