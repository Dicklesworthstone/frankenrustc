//! Checks the borrows of all bodies of a crate with Custody as well, and compares verdicts and loans with rustc's. This is
//! spike K8 (plan §12.10).
//!
//! For each loan, rustc and Custody have to agree on every point where its region ends. Bodies with something that Custody
//! cannot do yet are left out on both sides, with everything else in the same function, and counted by reason.
//!
//! The clock covers rustc's `mir_borrowck`, and Custody's check of the converted bodies. What it costs to make facts about
//! types and to find out what a signature implies has columns of its own, by kind of [`Work`], because rustc does that
//! work in the same time. A second file ending in `.facts` lists all facts, so that those that several crates need can be
//! counted once.
//!
//! The bodies are rustc's, or with `FRC_IGOR_OWN_BODIES` those that Custody builds itself from rustc's THIR. Then rustc's
//! are only read to say where the loans of both sides are. No column has the time that building them takes.

mod ours;

use std::fmt::Write;
use std::hint::black_box;
use std::time::Instant;

use frc_custody::body::{
    self, Action, Ascription, Block, Body, Borrow, Capture, Coroutine, Operand, Outlives, Part, Place, Plan, Point,
    STATIC, SUBTYPE, Slot, SlotKind, Step, Value, Variable, Variance, Written,
};
use frc_custody::build::graph::Built;
use frc_custody::{Accepted, Checker, Fault, Needs, Tiers};
use rustc_borrowck::consumers::{
    BodyWithBorrowckFacts, ConsumerOptions, calculate_borrows_out_of_scope_at_location, get_bodies_with_borrowck_facts,
};
use rustc_data_structures::fx::{FxHashMap, FxIndexMap};
use rustc_errors::ErrorGuaranteed;
use rustc_hir::Movability;
use rustc_hir::def::DefKind;
use rustc_hir::def_id::LocalDefId;
use rustc_index::IndexVec;
use rustc_infer::infer::InferCtxt;
use rustc_infer::infer::outlives::env::RegionBoundPairs;
use rustc_infer::infer::outlives::explicit_outlives_bounds;
use rustc_infer::infer::region_constraints::GenericKind;
use rustc_middle::mir::{self, PlaceTy, Rvalue, StatementKind, TerminatorKind};
use rustc_middle::traits::query::OutlivesBound;
use rustc_middle::traits::query::type_op::{ImpliedOutlivesBounds, Normalize};
use rustc_middle::ty::{self, CallerBoundsIterator, Ty, TyCtxt, TypeVisitableExt, Unnormalized};
use rustc_span::DUMMY_SP;
use rustc_trait_selection::traits::query::type_op::TypeOp;

use crate::bodies::table::Table;
use crate::bodies::table::constants::constants_in_order;
use crate::bodies::{Custody, Missing};
use crate::clock::{self, Class, Spent};
use crate::plans::{DEFINES_HIDDEN, Demands, Named, Planner, Result, Root, Work, regions, says_same};
use crate::structure::{CoroutineParts, Spelled, Web, coroutine_parts, count};

/// rustc's borrow check of a function and of the closures in it.
pub type Provider = for<'tcx> fn(
    TyCtxt<'tcx>,
    LocalDefId,
) -> std::result::Result<
    &'tcx FxIndexMap<LocalDefId, ty::DefinitionSiteHiddenType<'tcx>>,
    ErrorGuaranteed,
>;

/// How often each side checks a function. The shortest time counts.
const TRIES: usize = 5;

/// Why a function is left out.
const ASYNC_CLOSURE: &str = "an async closure";

/// Set for the control that has to be noticed: the plan of every call then lacks one of its pairs.
pub fn wrong() -> bool {
    std::env::var_os("FRC_IGOR_WRONG_BORROWS").is_some()
}

/// What happened to a function with everything inside of it.
enum Outcome {
    LeftOut(String),
    /// The reason and a place in the code.
    Different(String, String),
    /// Neither side accepts it.
    Rejected(String),
    Same(Same),
}

#[derive(Default)]
struct Same {
    bodies: u64,
    points: u64,
    loans: u64,
    tiers: Tiers,
    /// Bodies by the dearest tier that one of their loans needed: none, classes, directions, flow.
    accepted: [u64; 4],
    /// Nanoseconds: Custody, rustc for the first time, and rustc with everything it asked for in its caches.
    times: [u64; 3],
    /// Where rustc's first time goes.
    first: Spent,
}

fn nanoseconds(start: Instant) -> u64 {
    start.elapsed().as_nanos() as u64
}

/// The texts of two files. In the second one, each line is a fact: its kind, its name, and nanoseconds. The first one has
/// one line for the crate, then up to twenty examples for each reason why functions were left out or
/// differ. The first one of a reason has their number. Columns are separated by tabs.
pub fn texts(tcx: TyCtxt<'_>, crate_name: &str, provider: Provider) -> [String; 2] {
    let mut planner = Planner::default();
    let mut checker = Checker::default();
    checker.is_flow_sensitive = tcx.sess.opts.unstable_opts.polonius.is_next_enabled();
    let mut reasons: FxIndexMap<String, Vec<String>> = FxIndexMap::default();
    let mut total = Same::default();
    let mut functions = [0_u64; 2];
    // rustc lowers and computes a constant inside of a type together with the type, before it checks any body. And it
    // crashes if it is asked for the body of an intrinsic that has none that means anything.
    let is_function = |def: LocalDefId| {
        let is_child = tcx.is_typeck_child(def.to_def_id());
        !is_child && tcx.def_kind(def) != DefKind::AnonConst && !tcx.is_intrinsic_that_must_be_overridden(def)
    };
    let mut builder = std::env::var_os("FRC_IGOR_OWN_BODIES").is_some().then(|| Builder::new(tcx));
    if let Some(builder) = &mut builder {
        // Functions ask what the values of constants have in them. And rustc consumes the body of a constant to compute it.
        for def in constants_in_order(tcx).into_iter().filter(|&def| is_function(def)) {
            let bodies = builder.build(tcx, def);
            builder.constants.insert(def, bodies);
        }
    }
    for def in tcx.hir_body_owners().filter(|&def| is_function(def)) {
        let ours = builder.as_mut().map(|builder| {
            let bodies = builder.constants.remove(&def).unwrap_or_else(|| builder.build(tcx, def));
            (&mut builder.custody, bodies)
        });
        // Of a trivial constant, rustc keeps only the value. It has to lower the body to find that out.
        if tcx.is_trivial_const(def) {
            continue;
        }
        functions[0] += 1;
        let name = tcx.def_path_str(def);
        let (reason, example) = match function(tcx, def, &mut planner, &mut checker, provider, ours) {
            Outcome::Same(same) => {
                functions[1] += 1;
                total.bodies += same.bodies;
                total.points += same.points;
                total.loans += same.loans;
                total.tiers.ignored += same.tiers.ignored;
                total.tiers.untouched += same.tiers.untouched;
                total.tiers.by_class += same.tiers.by_class;
                total.tiers.by_direction += same.tiers.by_direction;
                total.tiers.by_flow += same.tiers.by_flow;
                total.accepted = std::array::from_fn(|n| total.accepted[n] + same.accepted[n]);
                total.times = std::array::from_fn(|n| total.times[n] + same.times[n]);
                total.first = std::array::from_fn(|n| total.first[n] + same.first[n]);
                continue;
            }
            Outcome::LeftOut(why) => (format!("left out: {why}"), name),
            Outcome::Different(why, place) => (format!("different: {why}"), format!("{name}: {place}")),
            Outcome::Rejected(why) => (format!("rejected by both: {why}"), name),
        };
        reasons.entry(reason).or_default().push(example);
    }

    let Same { bodies, points, loans, tiers, accepted, times, first } = total;
    let facts = &planner.facts;
    let mut out = format!("{crate_name}\t{} functions\t{} compared\t{bodies} bodies", functions[0], functions[1]);
    let _ = write!(out, "\t{points} points\t{loans} loans\t{}", tiers.ignored);
    let _ = write!(out, "\t{}\t{}\t{}\t{}", tiers.untouched, tiers.by_class, tiers.by_direction, tiers.by_flow);
    for time in times.into_iter().chain(planner.clock.spent) {
        let _ = write!(out, "\t{time}");
    }
    let _ = write!(out, "\t{} types\t{} constants", facts.types.len(), facts.constants.len());
    let _ = write!(out, "\t{} calls\t{} casts", facts.calls.len(), facts.casts.len());
    let _ = write!(out, "\t{} asked", planner.asked.iter().sum::<u64>());
    for (count, tier) in accepted.into_iter().zip(["no tier", "classes", "directions", "flow"]) {
        let _ = write!(out, "\t{count} bodies by {tier}");
    }
    for (class, time) in Class::ALL.into_iter().zip(first) {
        let _ = write!(out, "\t{time} of the first time for {class:?}");
    }
    out.push('\n');
    for (why, examples) in reasons {
        for (n, example) in examples.iter().enumerate().take(20) {
            let count = if n == 0 { examples.len() } else { 0 };
            let _ = writeln!(out, "{count}\t{why}\t{}", example.replace(['\t', '\n'], " "));
        }
    }
    for (what, (count, examples)) in &planner.remarks {
        for (n, example) in examples.iter().enumerate() {
            let _ =
                writeln!(out, "{}\t{what}\t{}", if n == 0 { *count } else { 0 }, example.replace(['\t', '\n'], " "));
        }
    }
    let mut made = String::new();
    for (work, name, time) in &planner.made {
        let _ = writeln!(made, "{work:?}\t{name}\t{time}");
    }
    [out, made]
}

/// The bodies of a function that Custody has built, or why there are none.
type OwnBodies = std::result::Result<Vec<Built>, Missing>;

/// Builds bodies with Custody, so that they can be checked in place of rustc's.
struct Builder<'tcx> {
    custody: Custody<'tcx>,
    constants: FxHashMap<LocalDefId, OwnBodies>,
}

impl<'tcx> Builder<'tcx> {
    fn new(tcx: TyCtxt<'tcx>) -> Self {
        Builder { custody: Custody::for_borrows(tcx), constants: FxHashMap::default() }
    }

    fn build(&mut self, tcx: TyCtxt<'tcx>, def: LocalDefId) -> OwnBodies {
        with_everything_inside(tcx, def).into_iter().map(|def| self.custody.finished(tcx, def)).collect()
    }
}

/// The bodies that rustc checks together. Those inside come first.
fn with_everything_inside(tcx: TyCtxt<'_>, def: LocalDefId) -> Vec<LocalDefId> {
    tcx.nested_bodies_within(def).iter().chain([def]).collect()
}

/// Where the points of a body are in rustc's.
struct Places {
    locations: Vec<mir::Location>,
    /// The same the other way round, in rustc's order.
    points: Vec<(mir::Location, Point)>,
}

impl Places {
    fn new(locations: Vec<mir::Location>) -> Self {
        let mut points: Vec<_> = locations.iter().copied().zip(0..).collect();
        points.sort_unstable();
        Places { locations, points }
    }

    /// For a body that was converted from rustc's one by one.
    fn same(body: &Body) -> Self {
        let blocks = body.blocks.iter().enumerate();
        let locations = blocks.flat_map(|(block, Block { points, .. })| {
            let block = mir::BasicBlock::from_usize(block);
            (0..points.len()).map(move |statement_index| mir::Location { block, statement_index })
        });
        Places::new(locations.collect())
    }

    /// Custody has no point for a statement that does nothing. A loan that ends there ends at the next point.
    fn point(&self, body: &mir::Body<'_>, mut at: mir::Location) -> Point {
        loop {
            let next = self.points.partition_point(|&(location, _)| location < at);
            match self.points.get(next) {
                Some(&(location, point)) if location.block == at.block => return point,
                _ => {
                    let mut behind = body.basic_blocks[at.block].terminator.successors();
                    at = behind.next().expect("only a block that leads somewhere is left out").start_location();
                }
            }
        }
    }
}

fn function<'tcx>(
    tcx: TyCtxt<'tcx>,
    def: LocalDefId,
    planner: &mut Planner<'tcx>,
    checker: &mut Checker,
    provider: Provider,
    ours: Option<(&mut Custody<'tcx>, OwnBodies)>,
) -> Outcome {
    let defs = with_everything_inside(tcx, def);
    if defs.iter().any(|&def| tcx.mir_promoted(def).0.is_stolen()) {
        return Outcome::LeftOut("rustc has consumed the body to compute a constant".into());
    }
    let is_tainted = |&def: &LocalDefId| {
        let body = tcx.mir_promoted(def).0.borrow();
        body.tainted_by_errors.is_some() || body.should_skip()
    };
    if defs.iter().any(is_tainted) || tcx.ensure_result().check_coroutine_obligations(def).is_err() {
        return Outcome::LeftOut("a body that rustc does not check either".into());
    }
    // Only in this function does the solver look behind the type, so no fact from here may be kept for others.
    if !tcx.opaque_types_defined_by(def).is_empty() {
        return Outcome::LeftOut(DEFINES_HIDDEN.into());
    }
    let mut ours = match ours {
        Some((custody, Ok(bodies))) => Some((custody, bodies)),
        Some((_, Err(Missing::LeftOut(why)))) => return Outcome::LeftOut(format!("not built: {why}")),
        Some((_, Err(Missing::Bug(why)))) => return Outcome::Different(why, String::new()),
        None => None,
    };

    let rustc = || {
        let start = Instant::now();
        let (is_right, spent) = clock::measure(|| provider(tcx, def).is_ok());
        (is_right, nanoseconds(start), spent)
    };
    // Whoever goes first fills the caches of rustc's solver for the other one.
    let is_second = std::env::var_os("FRC_IGOR_BORROWS_FIRST").is_some();
    let before = (!is_second).then(rustc);
    let mut root = Root::new(tcx, def, planner);
    let built = ours.as_ref().map(|(custody, bodies)| (custody.table(), &bodies[..]));
    let act = |root: &mut Root<'_, 'tcx>| {
        let bodies = convert(root, &defs, built)?;
        Ok::<_, String>((check(root, checker, &bodies)?, bodies))
    };
    let (checked, _) = root.spend(Work::Bodies, act);
    let (is_right, first, spent) = before.unwrap_or_else(rustc);
    let ((accepted, needs), bodies) = match checked {
        Ok(checked) => checked,
        Err(why) => return Outcome::LeftOut(why),
    };
    if !is_right {
        return match accepted {
            Ok(_) => Outcome::Different("only rustc rejects it".into(), String::new()),
            Err((_, fault)) => Outcome::Rejected(kind(fault).into()),
        };
    }
    let places = match &mut ours {
        None => Ok(bodies.iter().map(Places::same).collect()),
        Some((custody, built)) => {
            let places = |(&def, built)| custody.places(tcx, def, built).map(Places::new);
            defs.iter().zip(&*built).map(places).collect::<std::result::Result<Vec<_>, _>>()
        }
    };
    let places = match places {
        Ok(places) => places,
        Err((what, example)) => return Outcome::Different(format!("another body: {what}"), example),
    };
    let place = |n: usize, point: Point| {
        let (body, _) = tcx.mir_promoted(defs[n]);
        let body = body.borrow();
        let span = body.source_info(places[n].locations[point as usize]).span;
        tcx.sess.source_map().span_to_diagnostic_string(span)
    };
    let accepted = match accepted {
        Ok(accepted) => accepted,
        Err((n, fault)) => {
            let at = match fault {
                Fault::Impossible(at) | Fault::Moved(at) | Fault::NotMovable(at) | Fault::NotMutable(at) => {
                    place(n, at)
                }
                Fault::Conflict { loan, at } => format!("{} and {}", place(n, loan), place(n, at)),
                _ => String::new(),
            };
            return Outcome::Different(format!("only Custody rejects it: {}", kind(fault)), format!("{at} {fault:?}"));
        }
    };

    let facts = get_bodies_with_borrowck_facts(tcx, def, ConsumerOptions::RegionInferenceContext);
    let planner = &*root.planner;
    let mut same = Same::default();
    for (n, body) in bodies.iter().enumerate() {
        let ours = checker.scopes(&planner.facts, &needs, body).expect("it was accepted before");
        let ours: FxHashMap<Point, Vec<Point>> = ours.into_iter().collect();
        for (loan, theirs) in scopes(&places[n], &facts[&defs[n]]) {
            same.loans += 1;
            let Some(ours) = ours.get(&loan) else {
                return Outcome::Different("a loan that Custody does not know".into(), place(n, loan));
            };
            if *ours != theirs {
                let only = |these: &[Point], others: &[Point]| {
                    let points = these.iter().filter(|point| !others.contains(point)).take(3);
                    let show =
                        |&point: &Point| format!("{} {:?}", place(n, point), places[n].locations[point as usize]);
                    points.map(show).collect::<Vec<_>>().join(", ")
                };
                let (ours, theirs) = (only(ours, &theirs), only(&theirs, ours));
                let what = format!("{}: only ours [{ours}], only rustc's [{theirs}]", place(n, loan));
                return Outcome::Different("another end of a loan".into(), format!("{what} {:?}", (n, loan)));
            }
        }
        same.points += body.actions.len() as u64;
    }
    same.bodies = bodies.len() as u64;
    for Accepted { tiers, .. } in &accepted {
        same.tiers.ignored += tiers.ignored;
        same.tiers.untouched += tiers.untouched;
        same.tiers.by_class += tiers.by_class;
        same.tiers.by_direction += tiers.by_direction;
        same.tiers.by_flow += tiers.by_flow;
        let needed = [tiers.by_class, tiers.by_direction, tiers.by_flow].iter().rposition(|&count| count > 0);
        same.accepted[needed.map_or(0, |tier| tier + 1)] += 1;
    }
    same.first = spent;
    same.times = [u64::MAX, first, u64::MAX];
    for _ in 0..TRIES {
        let start = Instant::now();
        for body in &bodies {
            let _ = black_box(checker.check(&planner.facts, &needs, body).is_ok());
        }
        same.times[0] = same.times[0].min(nanoseconds(start));
        let start = Instant::now();
        let _ = black_box(provider(tcx, def).is_ok());
        same.times[2] = same.times[2].min(nanoseconds(start));
    }
    Outcome::Same(same)
}

fn kind(fault: Fault) -> &'static str {
    match fault {
        Fault::NotRelated(..) => "types that are not related",
        Fault::NotCallable(_) => "something that cannot be called",
        Fault::Impossible(_) => "types with regions that do not exist",
        Fault::Moved(_) => "moved",
        Fault::NotMovable(_) => "not movable",
        Fault::NotMutable(_) => "not mutable",
        Fault::Outlives(..) => "a region of the signature is too short",
        Fault::Generic(..) => "a generic type may not live long enough",
        Fault::Conflict { .. } => "a conflict with a loan",
    }
}

/// The verdict on a function: what each body was accepted with, or the number of the first one with a fault.
type Verdict = std::result::Result<Vec<Accepted>, (usize, Fault)>;

/// Checks the bodies of a function. If a fact about types is missing that only this shows, it is made.
fn check(root: &mut Root<'_, '_>, checker: &mut Checker, bodies: &[Body]) -> Result<(Verdict, Vec<Needs>)> {
    let mut needs = Vec::new();
    let mut accepted = Vec::new();
    let mut last = None;
    for (n, body) in bodies.iter().enumerate() {
        loop {
            match checker.check(&root.planner.facts, &needs, body) {
                Ok(result) => {
                    needs.push(result.needs.clone());
                    accepted.push(result);
                    break;
                }
                Err(Fault::NotRelated(SUBTYPE, from, to)) if last != Some((from, to)) => {
                    root.subtype(from, to)?;
                    last = Some((from, to));
                }
                Err(Fault::NotRelated(_, from, to)) => {
                    let [from, to] = [from, to].map(|ty| root.type_of(ty));
                    return Err(format!("types that differ in depth, such as {from} and {to}"));
                }
                Err(fault) => return Ok((Err((n, fault)), needs)),
            }
        }
    }
    Ok((Ok(accepted), needs))
}

/// Where rustc's loans end because of their regions, by the point where they begin.
fn scopes(places: &Places, facts: &BodyWithBorrowckFacts<'_>) -> Vec<(Point, Vec<Point>)> {
    let mut ends: FxHashMap<_, Vec<Point>> = FxHashMap::default();
    let borrows = &facts.borrow_set;
    let all = calculate_borrows_out_of_scope_at_location(&facts.body, &facts.region_inference_context, borrows);
    for (at, borrows) in &all {
        for &borrow in borrows {
            ends.entry(borrow).or_default().push(places.point(&facts.body, *at));
        }
    }
    let mut scopes = Vec::new();
    for (borrow, data) in borrows.iter_enumerated() {
        let mut ends = ends.remove(&borrow).unwrap_or_default();
        ends.sort_unstable();
        ends.dedup();
        scopes.push((places.point(&facts.body, data.reserve_location()), ends));
    }
    scopes
}

/// What a body itself says about its signature.
struct Frame<'tcx> {
    /// The types of the result and the arguments.
    types: Vec<Ty<'tcx>>,
    /// What it hands out as a coroutine, if it says that.
    yields: Option<Ty<'tcx>>,
}

/// Brings all bodies of a function into the form that Custody checks. They are those of rustc, or those that Custody has
/// built itself.
fn convert<'tcx>(
    root: &mut Root<'_, 'tcx>,
    defs: &[LocalDefId],
    ours: Option<(&Table<'tcx>, &[Built])>,
) -> Result<Vec<Body>> {
    let numbers: FxHashMap<_, _> = (0..).zip(defs).map(|(n, &def)| (def, n)).collect();
    let mut bodies = Vec::new();
    let tcx = root.tcx;
    // A closure has to prove the bounds of the function around it. They are given, but rustc does not look at those that
    // say what outlives the regions behind a `for`. Where an associated type is given for each of these regions, its own
    // bounds may demand the same.
    let is_open = |clause: ty::Binder<'tcx, ty::ClauseKind<'tcx>>| match clause.skip_binder() {
        ty::ClauseKind::TypeOutlives(_) => clause.no_bound_vars().is_none(),
        ty::ClauseKind::Projection(bound) => {
            clause.no_bound_vars().is_none() && !tcx.clauses_of(bound.def_id()).clauses.is_empty()
        }
        _ => false,
    };
    if defs.len() > 1 && root.env.caller_bounds().all_clauses(tcx).iter().any(is_open) {
        return Err("a closure below a type that has to outlive the region of a `for`".into());
    }
    for (n, &def) in defs.iter().enumerate() {
        let ours = ours.map(|(table, bodies)| (table, &bodies[n]));
        let frame = match ours {
            Some((table, built)) => Frame { types: ours::types(table, &built.body), yields: None },
            None => {
                let body = tcx.mir_promoted(def).0.borrow();
                let types = body.local_decls.iter().take(1 + body.arg_count).map(|local| local.ty).collect();
                Frame { types, yields: body.yield_ty() }
            }
        };
        let Signature { body: mut out, universals, bounds } = root
            .spend(Work::Signatures, |root| {
                let read = |root: &mut Root<'_, 'tcx>| signature_from_structure(root, def, &frame);
                root.derive(
                    "signature",
                    &def,
                    read,
                    |root| signature_by_solver(root, def, &frame),
                    |_, one, other| one.says_same(other, tcx),
                )
            })
            .0?;
        root.universals = universals;
        match ours {
            Some((table, built)) => ours::convert(root, table, &numbers, def, built, &mut out)?,
            None => convert_theirs(root, &numbers, def, &mut out)?,
        }
        let is_known = |known, region| {
            let is_same = known == Slot::universal(region);
            is_same || known == STATIC || outlives(&out.universals, known, Slot::universal(region))
        };
        for ty::OutlivesClause(kind, _) in &bounds {
            let ty = kind.to_ty(tcx);
            if ty.has_free_regions() && root.planner.split.contains(&root.erased(ty)) {
                return Err("an associated type with regions has to outlive a region".into());
            }
        }
        // The function comes last. Wherever a closure is made, the lifetimes are those of the function around it, so the
        // function can prove its bounds for all closures. Only then is it known which generic types are asked about.
        let proven = if def == root.def && bodies.iter().chain([&out]).any(makes_closure) {
            root.spend(Work::Signatures, |root| root.own_bounds()).0?
        } else {
            Plan::default()
        };
        out.generics = root.spend(Work::Signatures, |root| root.known_generics(&bounds, is_known)).0;
        out.required.outlives.extend(proven.outlives);
        out.required.generics.extend(proven.generics);
        out.required.is_impossible |= proven.is_impossible;
        bodies.push(out);
    }
    Ok(bodies)
}

fn makes_closure(body: &Body) -> bool {
    let is_one = |action: &Action| matches!(action, Action::Assign(_, Value::Closure { .. }));
    body.actions.iter().any(is_one) || body.promoted.iter().any(makes_closure)
}

/// Fills in everything but the signature from rustc's body.
fn convert_theirs<'tcx>(
    root: &mut Root<'_, 'tcx>,
    numbers: &FxHashMap<LocalDefId, u32>,
    def: LocalDefId,
    out: &mut Body,
) -> Result<()> {
    let (body, promoted) = root.tcx.mir_promoted(def);
    let (body, promoted) = (&*body.borrow(), &*promoted.borrow());
    let mut converter = Converter { root, numbers, annotations: &body.user_type_annotations };
    converter.body(body, out)?;
    for body in promoted {
        let mut one = Body::default();
        converter.body(body, &mut one)?;
        out.promoted.push(one);
    }
    out.captures = captures(root.tcx, def);
    Ok(())
}

/// What a closure or a coroutine has captured.
fn captures(tcx: TyCtxt<'_>, def: LocalDefId) -> Vec<Capture> {
    if !tcx.is_closure_like(def.to_def_id()) {
        return Vec::new();
    }
    let capture = |captured: &&ty::CapturedPlace<'_>| Capture {
        is_mutable: captured.mutability.is_mut(),
        by_reference: captured.is_by_ref(),
    };
    tcx.closure_captures(def).iter().map(capture).collect()
}

/// What rustc demands from the regions of a constant depends on what kind of constant it is.
fn named<'tcx>(tcx: TyCtxt<'tcx>, constant: mir::Const<'tcx>) -> Result<Named<'tcx>> {
    let ty = constant.ty();
    let named = match constant {
        mir::Const::Unevaluated(item, _) => Named::Item(item.def, item.args, ty),
        mir::Const::Ty(_, value) if matches!(value.kind(), ty::ConstKind::Alias(..)) => {
            return Err("a constant in a type".into());
        }
        // The declaration says what these regions are.
        mir::Const::Ty(_, value)
            if matches!(value.kind(), ty::ConstKind::Param(_))
                && (ty.has_free_regions() || ty.has_erased_regions()) =>
        {
            return Err("a constant parameter with regions in its type".into());
        }
        _ => {
            let operand = mir::ConstOperand { span: DUMMY_SP, user_ty: None, const_: constant };
            match operand.check_static_ptr(tcx) {
                Some(item) => Named::Static(item, ty),
                None => Named::Value(ty),
            }
        }
    };
    if let Named::Item(item, ..) = named
        && tcx.is_typeck_child(item)
    {
        return Err("an inline constant".into());
    }
    Ok(named)
}

/// Whether the type that the program wrote for a constant says more than the constant's own type.
fn says_more(written: &ty::CanonicalUserType<'_>) -> bool {
    let written = written.value;
    let has_self = matches!(written.kind, ty::UserTypeKind::TypeOf(_, args) if args.user_self_ty.is_some());
    written.has_free_regions() || written.has_aliases() || has_self
}

fn outlives(universals: &[Vec<Slot>], longer: Slot, shorter: Slot) -> bool {
    let SlotKind::Universal(longer) = longer.kind() else { return false };
    let known = &universals[longer as usize];
    known.contains(&shorter) || known.contains(&STATIC)
}

fn closure_type<'tcx>(tcx: TyCtxt<'tcx>, def: LocalDefId) -> Ty<'tcx> {
    tcx.erase_and_anonymize_regions(tcx.type_of(def).instantiate_identity().skip_norm_wip())
}

/// The regions that a caller chooses for each call of an item, as in `rustc_borrowck/src/universal_regions.rs` at the same
/// commit as [`Signature`].
fn late_bound<'tcx>(tcx: TyCtxt<'tcx>, def: LocalDefId) -> Vec<ty::Region<'tcx>> {
    let bound = match tcx.def_kind(def) {
        DefKind::Fn | DefKind::AssocFn => tcx.fn_sig(def).skip_binder().bound_vars(),
        // The names of these regions do not matter, and differ from those in the types of other closures.
        DefKind::Closure => match closure_type(tcx, def).kind() {
            ty::Closure(_, args) => args.as_closure().sig().bound_vars(),
            _ => return Vec::new(),
        },
        _ => return Vec::new(),
    };
    let region = |(n, bound)| match bound {
        ty::BoundVariableKind::Region(kind) => {
            let kind = ty::LateParamRegionKind::from_bound(ty::BoundVar::from_usize(n), kind);
            Some(ty::Region::new_late_param(tcx, def.to_def_id(), kind))
        }
        _ => None,
    };
    bound.iter().enumerate().filter_map(region).collect()
}

/// The regions of a signature and what the caller promises about them, as in
/// `rustc_borrowck/src/type_check/free_region_relations.rs` at 6f5af70d5 (MIT or Apache-2.0).
#[derive(Debug)]
struct Signature<'tcx> {
    /// Without any code.
    body: Body,
    universals: Vec<ty::Region<'tcx>>,
    /// What the caller promises about generic parameters.
    bounds: RegionBoundPairs<'tcx>,
}

impl<'tcx> Signature<'tcx> {
    fn says_same(&self, other: &Self, tcx: TyCtxt<'tcx>) -> bool {
        let relations = |body: &Body| {
            let sorted = |known: &Vec<Slot>| {
                let mut known = if known.contains(&STATIC) { vec![STATIC] } else { known.clone() };
                known.sort_unstable();
                known
            };
            body.universals.iter().map(sorted).collect::<Vec<_>>()
        };
        let counts = |body: &Body| (body.late, body.outer, body.inherited, body.ends_locals);
        // Where the signature demands that two regions are the same, it may name either.
        let demanded = &self.body.required.outlives;
        // Nobody demands that `'static` outlives something, because it does.
        let has = |longer: Slot, shorter: Slot| longer == STATIC || demanded.contains(&(longer, shorter));
        let is_same = |(&one, &other): (&Slot, &Slot)| one == other || has(one, other) && has(other, one);
        let (one, two) = (&self.body.signature, &other.body.signature);
        let has_same_types = one.len() == two.len()
            && one.iter().zip(two).all(|((local, slots), (its_local, its_slots))| {
                local == its_local && slots.len() == its_slots.len() && slots.iter().zip(its_slots).all(is_same)
            });
        relations(&self.body) == relations(&other.body)
            && counts(&self.body) == counts(&other.body)
            && has_same_types
            && self.body.coroutine == other.body.coroutine
            && says_same(&self.body.required, &other.body.required)
            && self.sorted_bounds(tcx) == other.sorted_bounds(tcx)
    }

    /// The regions in types of closures are others each time, so they are told apart by their places.
    fn sorted_bounds(&self, tcx: TyCtxt<'tcx>) -> Vec<(String, Vec<Option<usize>>)> {
        let place = |region: ty::Region<'tcx>| self.universals.iter().position(|&other| other == region);
        let one = |bound: &ty::OutlivesClause<'tcx, GenericKind<'tcx>>| {
            let ty = bound.0.to_ty(tcx);
            let places = regions(tcx, ty).into_iter().chain([bound.1]).map(place).collect();
            (format!("{:?}", tcx.erase_and_anonymize_regions(ty)), places)
        };
        let mut all: Vec<_> = self.bounds.iter().map(one).collect();
        all.sort_unstable();
        all.dedup();
        all
    }
}

/// Reads a signature off its types. The solver is only asked about associated types.
fn signature_from_structure<'tcx>(
    root: &mut Root<'_, 'tcx>,
    def: LocalDefId,
    frame: &Frame<'tcx>,
) -> Result<Signature<'tcx>> {
    let tcx = root.tcx;
    let kind = tcx.def_kind(def);
    let own = late_bound(tcx, def);
    let mut out = Body::default();
    let mut web = Web::implied();
    let universal = |first: usize, len: usize| (first..first + len).map(Slot::universal).collect::<Vec<_>>();
    root.universals.clone_from(&root.early);
    out.late = root.early.len() as u32;
    let types = match kind {
        DefKind::Fn | DefKind::AssocFn => {
            let signature = tcx.fn_sig(def).instantiate_identity().skip_norm_wip();
            if signature.c_variadic() {
                return Err("a function with variable arguments".into());
            }
            let late = universal(root.early.len(), own.len());
            root.universals.extend(own);
            root.own_types(&mut web, signature.skip_binder().inputs_and_output, &late, &[])?
        }
        DefKind::Closure => {
            let closure = closure_type(tcx, def);
            let len = count(closure);
            root.universals = (0..len).map(|_| root.variable()).collect();
            out.late = len as u32;
            let mut around = def;
            let mut outer = Vec::new();
            while tcx.is_typeck_child(around.to_def_id()) {
                around = tcx.local_parent(around);
                outer.push(late_bound(tcx, around));
            }
            root.universals.extend(outer.into_iter().rev().flatten());
            let first = root.universals.len();
            out.outer = Some(first as u32);
            let captured = universal(0, len);
            match closure.kind() {
                ty::Closure(_, args) => {
                    let args = args.as_closure();
                    let late = universal(first, own.len());
                    root.universals.extend(own);
                    let env = Slot::universal(root.universals.len());
                    let kind = ty::LateParamRegionKind::ClosureEnv;
                    root.universals.push(ty::Region::new_late_param(tcx, def.to_def_id(), kind));
                    let mut slots = if args.kind() == ty::ClosureKind::FnOnce { Vec::new() } else { vec![env] };
                    slots.extend_from_slice(&captured);
                    let ty = tcx.closure_env_ty(closure, args.kind(), tcx.lifetimes.re_erased);
                    root.formed(&mut web, ty, &slots)?;
                    let mut types = vec![Spelled { ty, slots }];
                    let signature = args.sig().skip_binder();
                    let inputs = signature.inputs()[0].tuple_fields();
                    // The arguments of the function around it and the kind of the closure come first in its type.
                    let first = args.parent_args().iter().map(|&arg| count(arg)).sum::<usize>() + count(args.kind_ty());
                    types.extend(root.own_types(
                        &mut web,
                        inputs.iter().chain([signature.output()]),
                        &late,
                        &captured[first..],
                    )?);
                    types
                }
                ty::Coroutine(..) => {
                    root.formed(&mut web, closure, &captured)?;
                    let CoroutineParts { resumes_with, yields, returns, .. } = coroutine_parts(closure, &captured);
                    let mut own = |of: Spelled<'tcx>| root.own_types(&mut web, [of.ty], &[], &of.slots);
                    let mut types = vec![Spelled { ty: closure, slots: captured }];
                    types.extend(own(resumes_with)?);
                    types.extend(own(returns)?);
                    let yields = own(yields)?;
                    out.coroutine = Some(coroutine(root, def, frame, &yields[0], &types[1])?);
                    types
                }
                _ => return Err(ASYNC_CLOSURE.into()),
            }
        }
        _ if tcx.is_typeck_child(def.to_def_id()) => return Err("an inline constant".into()),
        _ => {
            let ty = tcx.type_of(def).instantiate_identity().skip_norm_wip();
            root.own_types(&mut web, [ty], &[], &[])?
        }
    };
    if matches!(kind, DefKind::AssocFn | DefKind::AssocConst) {
        root.around(&mut web, tcx.local_parent(def))?;
    }
    out.inherited = root.early.len() as u32;
    out.ends_locals = tcx.hir_body_owner_kind(def).is_fn_or_closure();

    let named = |slot: Slot| (!matches!(slot.kind(), SlotKind::Local(_))).then_some(slot);
    let mut known = with_names(&std::mem::take(&mut web.outlives), &web.proven.outlives, named);
    for bound in explicit_outlives_bounds(root.env) {
        if let OutlivesBound::RegionSubRegion(shorter, longer) = bound {
            known.extend(root.named(longer).zip(root.named(shorter)));
        }
    }
    let mut bounds = RegionBoundPairs::default();
    for (spelled, region) in std::mem::take(&mut web.types) {
        let region = root.region(region)?;
        let kind = match root.with_regions(&spelled)?.kind() {
            ty::Param(param) => GenericKind::Param(param),
            ty::Alias(_, alias) => GenericKind::Alias(alias),
            _ => return Err("something else that has to outlive a region".into()),
        };
        bounds.insert(ty::OutlivesClause(kind, region));
    }
    out.universals = relations(root.universals.len(), &known);
    out.required = root.finish(web)?;
    if kind == DefKind::Closure && root.writes_regions(def) {
        let types: Vec<_> = types[1..].iter().map(|ty| root.with_regions(ty)).collect::<Result<_>>()?;
        let plan = root.written_signature(def, &types)?;
        out.required.outlives.extend(plan.outlives);
        out.required.generics.extend(plan.generics);
        out.required.is_impossible |= plan.is_impossible;
    }
    let (output, inputs) = types.split_last().expect("there is a result");
    for (n, Spelled { ty, slots }) in [output].into_iter().chain(inputs).enumerate() {
        if root.erased(frame.types[n]) != *ty {
            return Err("a signature with other types than the body".into());
        }
        if slots.iter().any(|slot| matches!(slot.kind(), SlotKind::Local(_))) {
            return Err("a type with regions of its own".into());
        }
        out.signature.push((body::Local(n as u32), slots.clone()));
    }
    Ok(Signature { body: out, universals: root.universals.clone(), bounds })
}

/// What a coroutine hands out and is given when it stops, and whether it may move then.
fn coroutine<'tcx>(
    root: &mut Root<'_, 'tcx>,
    def: LocalDefId,
    frame: &Frame<'tcx>,
    yields: &Spelled<'tcx>,
    resumes_with: &Spelled<'tcx>,
) -> Result<Coroutine> {
    if frame.yields.is_some_and(|ty| root.erased(ty) != yields.ty) {
        return Err("a signature with other types than the body".into());
    }
    let is_movable = root.tcx.coroutine_movability(def.to_def_id()) == Movability::Movable;
    let mut part = |of: &Spelled<'tcx>| {
        if of.slots.iter().any(|slot| matches!(slot.kind(), SlotKind::Local(_))) {
            return Err("a type with regions of its own".to_owned());
        }
        Ok(Part { ty: root.ty(of.ty)?, slots: of.slots.clone() })
    };
    Ok(Coroutine { yields: part(yields)?, resumes_with: part(resumes_with)?, is_movable })
}

fn signature_by_solver<'tcx>(
    root: &mut Root<'_, 'tcx>,
    def: LocalDefId,
    frame: &Frame<'tcx>,
) -> Result<Signature<'tcx>> {
    let mut out = Body::default();
    let tcx = root.tcx;
    let kind = tcx.def_kind(def);
    let ty = |ty: ty::EarlyBinder<'tcx, Ty<'tcx>>| ty.instantiate_identity().skip_norm_wip();
    let mut own = late_bound(tcx, def);
    let mut yields = None;
    let types: Vec<Ty<'tcx>> = match kind {
        DefKind::Fn | DefKind::AssocFn => {
            root.universals.clone_from(&root.early);
            out.late = root.early.len() as u32;
            let signature = tcx.fn_sig(def).instantiate_identity().skip_norm_wip();
            if signature.c_variadic() {
                return Err("a function with variable arguments".into());
            }
            tcx.liberate_late_bound_regions(def.to_def_id(), signature.inputs_and_output()).to_vec()
        }
        DefKind::Closure => {
            let closure = root.marked(closure_type(tcx, def));
            root.universals = regions(tcx, closure);
            out.late = root.universals.len() as u32;
            let mut around = def;
            let mut outer = Vec::new();
            while tcx.is_typeck_child(around.to_def_id()) {
                around = tcx.local_parent(around);
                outer.push(late_bound(tcx, around));
            }
            root.universals.extend(outer.into_iter().rev().flatten());
            out.outer = Some(root.universals.len() as u32);
            match closure.kind() {
                ty::Closure(_, args) => {
                    let env = ty::Region::new_late_param(tcx, def.to_def_id(), ty::LateParamRegionKind::ClosureEnv);
                    own.push(env);
                    let args = args.as_closure();
                    let types = tcx.liberate_late_bound_regions(def.to_def_id(), args.sig().inputs_and_output());
                    let (&output, inputs) = types.split_last().expect("there is a result");
                    let inputs = inputs[0].tuple_fields();
                    let env = tcx.closure_env_ty(closure, args.kind(), env);
                    [env].into_iter().chain(inputs).chain([output]).collect()
                }
                ty::Coroutine(_, args) => {
                    let ty::GenSig { resume_ty, yield_ty, return_ty } = args.as_coroutine().sig();
                    yields = Some(yield_ty);
                    vec![closure, resume_ty, return_ty]
                }
                _ => return Err(ASYNC_CLOSURE.into()),
            }
        }
        _ if tcx.is_typeck_child(def.to_def_id()) => return Err("an inline constant".into()),
        _ => {
            root.universals.clone_from(&root.early);
            out.late = root.early.len() as u32;
            vec![ty(tcx.type_of(def))]
        }
    };
    root.universals.extend(own);
    out.inherited = root.early.len() as u32;
    out.ends_locals = tcx.hir_body_owner_kind(def).is_fn_or_closure();

    let mut known = Known {
        root,
        known: Vec::new(),
        demands: Demands::default(),
        required: Demands::default(),
        bounds: RegionBoundPairs::default(),
    };
    known.add(explicit_outlives_bounds(known.root.env));
    let mut normalized = Vec::new();
    for ty in types {
        known.implied(ty)?;
        let result = known.normalized(ty)?;
        if result != ty {
            known.implied(result)?;
        }
        normalized.push(result);
    }
    if matches!(kind, DefKind::AssocFn | DefKind::AssocConst) {
        for &(ty, _) in tcx.assumed_wf_types(tcx.local_parent(def)) {
            let ty = known.normalized(ty)?;
            known.implied(ty)?;
        }
    }
    let yields = yields.map(|ty| known.normalized(ty)).transpose()?;
    let Known { known, demands, required, bounds, .. } = known;

    let known = with_names(&known, &demands.outlives, |region| root.named(region));
    out.universals = relations(root.universals.len(), &known);
    out.required = root.required(&required)?;
    if kind == DefKind::Closure {
        let plan = root.written_signature(def, &normalized[1..])?;
        out.required.outlives.extend(plan.outlives);
        out.required.generics.extend(plan.generics);
        out.required.is_impossible |= plan.is_impossible;
    }
    if let Some(yields) = yields {
        let named = |ty| Ok::<_, String>(Spelled { ty: root.erased(ty), slots: root.names(&[], ty, &demands)? });
        let (yields, resumes_with) = (named(yields)?, named(normalized[1])?);
        out.coroutine = Some(coroutine(root, def, frame, &yields, &resumes_with)?);
    }
    let output = normalized.pop().expect("there is a result");
    for (n, ty) in [output].into_iter().chain(normalized).enumerate() {
        if root.ty(frame.types[n])? != root.ty(ty)? {
            return Err("a signature with other types than the body".into());
        }
        out.signature.push((body::Local(n as u32), root.names(&[], ty, &demands)?));
    }
    Ok(Signature { body: out, universals: root.universals.clone(), bounds })
}

/// What a signature lets its function take for granted, with a named region in the place of every variable that is equal to
/// one. That two named regions are equal is never taken for granted here: if a type of the signature can only be looked up
/// when they are, the function has to prove it. A variable without a name says nothing.
fn with_names<R: Copy + Eq>(known: &[(R, R)], proven: &[(R, R)], named: impl Fn(R) -> Option<Slot>) -> Vec<Outlives> {
    let name = |region: R| {
        let mut same = vec![region];
        let mut next = 0;
        while let Some(&one) = same.get(next) {
            if let Some(slot) = named(one) {
                return Some(slot);
            }
            next += 1;
            for &(longer, shorter) in proven {
                if longer == one && !same.contains(&shorter) && proven.contains(&(shorter, longer)) {
                    same.push(shorter);
                }
            }
        }
        None
    };
    known.iter().filter_map(|&(longer, shorter)| Some((name(longer)?, name(shorter)?))).collect()
}

/// Collects what is known about the regions of a signature.
struct Known<'a, 'p, 'tcx> {
    root: &'a Root<'p, 'tcx>,
    /// Which region outlives which other one, as the signature implies it.
    known: Vec<(ty::Region<'tcx>, ty::Region<'tcx>)>,
    /// The same, and which variables stand for the same region.
    demands: Demands<'tcx>,
    /// What has to hold for the signature to make sense.
    required: Demands<'tcx>,
    bounds: RegionBoundPairs<'tcx>,
}

impl<'tcx> Known<'_, '_, 'tcx> {
    fn add(&mut self, bounds: impl IntoIterator<Item = OutlivesBound<'tcx>>) {
        for bound in bounds {
            match bound {
                OutlivesBound::RegionSubRegion(shorter, longer) => {
                    self.known.push((longer, shorter));
                    self.demands.outlives.push((longer, shorter));
                }
                OutlivesBound::RegionSubParam(region, param) => {
                    self.bounds.insert(ty::OutlivesClause(GenericKind::Param(param), region));
                }
                OutlivesBound::RegionSubAlias(region, alias) => {
                    self.bounds.insert(ty::OutlivesClause(GenericKind::Alias(alias), region));
                }
            }
        }
    }

    fn infcx(&self) -> &InferCtxt<'tcx> {
        self.root.infcx()
    }

    /// What has to hold for a type to exist.
    fn implied(&mut self, ty: Ty<'tcx>) -> Result<()> {
        if !ty.has_free_regions() && !ty.has_param() && !ty.has_aliases() {
            return Ok(());
        }
        let question = self.root.env.and(ImpliedOutlivesBounds { ty });
        let answer = question.fully_perform(self.infcx(), self.root.def, DUMMY_SP);
        self.root.defines_nothing()?;
        let answer = answer.map_err(|_| "a signature without implied bounds".to_owned())?;
        self.add(answer.output.into_iter().filter(|bound| !bound.has_placeholders()));
        self.equal(answer.constraints);
        Ok(())
    }

    fn normalized(&mut self, ty: Ty<'tcx>) -> Result<Ty<'tcx>> {
        let question = self.root.env.and(Normalize { value: Unnormalized::new_wip(ty) });
        let answer = question.fully_perform(self.infcx(), self.root.def, DUMMY_SP);
        self.root.defines_nothing()?;
        let answer = answer.map_err(|_| "a signature that cannot be normalized".to_owned())?;
        self.equal(answer.constraints);
        Ok(answer.output)
    }

    /// Takes over which variables stand for the same region, and what has to hold but is not known.
    fn equal(&mut self, constraints: Option<&rustc_infer::infer::canonical::QueryRegionConstraints<'tcx>>) {
        let demands = constraints.map(|all| self.root.demands(all, &self.bounds)).unwrap_or_default();
        for &(one, other) in &demands.outlives {
            if demands.outlives.contains(&(other, one)) {
                self.demands.outlives.push((one, other));
            }
        }
        self.required.append(demands);
    }
}

/// For each region of a signature, all others that it is known to outlive.
fn relations(len: usize, pairs: &[Outlives]) -> Vec<Vec<Slot>> {
    let mut known: Vec<Vec<Slot>> = vec![Vec::new(); len];
    if pairs.is_empty() {
        return known;
    }
    for (n, known) in known.iter_mut().enumerate() {
        let own = Slot::universal(n);
        let mut stack = vec![own];
        while let Some(region) = stack.pop() {
            for &(_, shorter) in pairs.iter().filter(|&&(longer, _)| longer == region) {
                if shorter != own && !known.contains(&shorter) {
                    known.push(shorter);
                    stack.push(shorter);
                }
            }
        }
    }
    known
}

struct Converter<'a, 'p, 'tcx> {
    root: &'a mut Root<'p, 'tcx>,
    /// The bodies of closures, in the order in which they are checked.
    numbers: &'a FxHashMap<LocalDefId, u32>,
    annotations: &'a IndexVec<ty::UserTypeAnnotationIndex, ty::CanonicalUserTypeAnnotation<'tcx>>,
}

fn variance(variance: ty::Variance) -> Variance {
    match variance {
        ty::Covariant => Variance::Covariant,
        ty::Contravariant => Variance::Contravariant,
        ty::Invariant => Variance::Invariant,
        ty::Bivariant => Variance::Bivariant,
    }
}

impl<'tcx> Converter<'_, '_, 'tcx> {
    fn body(&mut self, mir: &mir::Body<'tcx>, out: &mut Body) -> Result<()> {
        let tcx = self.root.tcx;
        out.arguments = mir.arg_count as u32;
        for local in &mir.local_decls {
            out.locals.push(Variable {
                ty: self.root.ty(local.ty)?,
                is_mutable: local.mutability.is_mut(),
                is_thread_local: local.is_ref_to_thread_local(),
            });
        }
        if mir.source.promoted.is_none() {
            for annotation in self.annotations {
                let ty = self.root.ty(annotation.inferred_ty)?;
                let plan = self.root.written(annotation.inferred_ty, &annotation.user_ty)?;
                out.written.push(Written { ty, plan });
            }
            for (local, declaration) in mir.local_decls.iter_enumerated() {
                for written in declaration.user_ty.iter().flat_map(|all| all.projections()) {
                    let mut place = mir::Place::from(local);
                    if !declaration.is_nonref_binding() {
                        place = place.project_deeper(&[mir::ProjectionElem::Deref], tcx);
                    }
                    let ascription = self.ascription(mir, out, place, written, Variance::Invariant)?;
                    out.ascriptions.push(ascription);
                }
            }
            out.declared = out.ascriptions.len() as u32;
        }
        for data in mir.basic_blocks.iter() {
            let (first, first_successor) = (out.actions.len() as u32, out.successors.len() as u32);
            for statement in &data.statements {
                let action = self.statement(mir, out, &statement.kind)?;
                out.actions.push(action);
            }
            let action = self.terminator(mir, out, &data.terminator.kind)?;
            out.actions.push(action);
            out.blocks.push(Block {
                points: first..out.actions.len() as u32,
                successors: first_successor..out.successors.len() as u32,
            });
        }
        Ok(())
    }

    /// Notes a use of a type that the program wrote down.
    fn ascription(
        &mut self,
        mir: &mir::Body<'tcx>,
        out: &mut Body,
        place: mir::Place<'tcx>,
        written: &mir::UserTypeProjection<'tcx>,
        variance: Variance,
    ) -> Result<Ascription> {
        let tcx = self.root.tcx;
        let place = self.place(mir, out, place)?;
        let mut ty = PlaceTy::from_ty(self.annotations[written.base].inferred_ty);
        let first = out.steps.len() as u32;
        for step in &written.projs {
            let step = match *step {
                mir::ProjectionElem::Field(field, ()) => {
                    let number = self.root.field(ty.ty, ty.variant_index, field)?;
                    ty = PlaceTy::from_ty(self.root.type_of(number));
                    Step::Field(field.as_u32(), number)
                }
                ref other => {
                    ty = ty.projection_ty_core(tcx, other, |ty, _, _, ()| ty, |()| unreachable!("no body has one"));
                    self.root.ty(ty.ty)?;
                    self.step(other, ty.ty)?
                }
            };
            out.steps.push(step);
        }
        let len = out.steps.len() as u32 - first;
        Ok(Ascription { place, variance, written: written.base.as_u32(), first, len })
    }

    /// A step that is no field, and the type behind it.
    fn step<V, T>(&mut self, step: &mir::ProjectionElem<'tcx, V, T>, ty: Ty<'tcx>) -> Result<Step> {
        Ok(match *step {
            mir::ProjectionElem::Deref => Step::Deref,
            mir::ProjectionElem::Downcast(_, variant) => Step::Variant(variant.as_u32()),
            mir::ProjectionElem::ConstantIndex { offset, min_length, from_end } => {
                Step::Element { offset, least: min_length, from_end }
            }
            mir::ProjectionElem::Subslice { from, to, from_end } => {
                Step::Elements { from, to, from_end, ty: self.root.ty(ty)? }
            }
            _ => return Err("an unusual place".into()),
        })
    }

    fn place(&mut self, mir: &mir::Body<'tcx>, out: &mut Body, place: mir::Place<'tcx>) -> Result<Place> {
        let tcx = self.root.tcx;
        let mut ty = PlaceTy::from_ty(mir.local_decls[place.local].ty);
        // The steps of an index are not among those of a place, so nothing comes between these.
        let first = out.steps.len() as u32;
        for step in place.projection {
            let of = ty;
            ty = ty.projection_ty(tcx, step);
            let step = match step {
                mir::ProjectionElem::Field(field, wanted) => {
                    let number = self.root.field(of.ty, of.variant_index, field)?;
                    if number != self.root.ty(wanted)? {
                        return Err("a field with another type than in the body".into());
                    }
                    Step::Field(field.as_u32(), number)
                }
                mir::ProjectionElem::Index(local) => Step::Index(body::Local(local.as_u32())),
                ref other => self.step(other, ty.ty)?,
            };
            out.steps.push(step);
        }
        Ok(Place { local: body::Local(place.local.as_u32()), first, len: out.steps.len() as u32 - first })
    }

    fn operand(&mut self, mir: &mir::Body<'tcx>, out: &mut Body, operand: &mir::Operand<'tcx>) -> Result<Operand> {
        let tcx = self.root.tcx;
        let constant = match operand {
            mir::Operand::Copy(place) => {
                self.root.copied(place.ty(mir, tcx).ty)?;
                return Ok(Operand::Copy(self.place(mir, out, *place)?));
            }
            mir::Operand::Move(place) => return Ok(Operand::Move(self.place(mir, out, *place)?)),
            mir::Operand::RuntimeChecks(_) => {
                return Ok(Operand::Constant(self.root.constant(Named::Value(tcx.types.bool))?, None));
            }
            mir::Operand::Constant(constant) => constant,
        };
        if let mir::Const::Unevaluated(mir::UnevaluatedConst { promoted: Some(n), .. }, _) = constant.const_ {
            return Ok(Operand::Promoted(n.as_u32()));
        }
        let written = self.written(constant).map(|n| n.as_u32());
        Ok(Operand::Constant(self.root.constant(named(tcx, constant.const_)?)?, written))
    }

    /// The type that the program wrote for a constant, if it says more than the constant's own type.
    fn written(&self, constant: &mir::ConstOperand<'tcx>) -> Option<ty::UserTypeAnnotationIndex> {
        constant.user_ty.filter(|&n| says_more(&self.annotations[n].user_ty))
    }

    fn operands<'o>(
        &mut self,
        mir: &mir::Body<'tcx>,
        out: &mut Body,
        operands: impl IntoIterator<Item = &'o mir::Operand<'tcx>>,
    ) -> Result<body::Operands>
    where
        'tcx: 'o,
    {
        let first = out.operands.len() as u32;
        for operand in operands {
            let operand = self.operand(mir, out, operand)?;
            out.operands.push(operand);
        }
        Ok((first, out.operands.len() as u32 - first))
    }

    fn statement(&mut self, mir: &mir::Body<'tcx>, out: &mut Body, statement: &StatementKind<'tcx>) -> Result<Action> {
        Ok(match statement {
            StatementKind::Assign(assignment) => {
                let (to, value) = &**assignment;
                let ty = to.ty(mir, self.root.tcx).ty;
                let value = self.value(mir, out, value, ty)?;
                Action::Assign(self.place(mir, out, *to)?, value)
            }
            StatementKind::FakeRead(read) => Action::Look(self.place(mir, out, read.1)?),
            StatementKind::PlaceMention(place) => Action::Mention(self.place(mir, out, **place)?),
            StatementKind::StorageLive(local) => Action::StorageLive(body::Local(local.as_u32())),
            StatementKind::StorageDead(local) => Action::StorageDead(body::Local(local.as_u32())),
            StatementKind::AscribeUserType(ascription, how) => {
                let (place, written) = &**ascription;
                let ascription = self.ascription(mir, out, *place, written, variance(*how))?;
                out.ascriptions.push(ascription);
                Action::Ascribe(out.ascriptions.len() as u32 - 1)
            }
            StatementKind::Intrinsic(intrinsic) => match &**intrinsic {
                mir::NonDivergingIntrinsic::Assume(operand) => Action::Consume(self.operand(mir, out, operand)?),
                mir::NonDivergingIntrinsic::CopyNonOverlapping(_) => return Err("a copy of memory".into()),
            },
            StatementKind::Coverage(_)
            | StatementKind::ConstEvalCounter
            | StatementKind::Nop
            | StatementKind::BackwardIncompatibleDropHint { .. } => Action::Nothing,
            StatementKind::SetDiscriminant { .. } | StatementKind::StorageAlloc(_) => {
                return Err("a statement of later forms".into());
            }
        })
    }

    fn value(&mut self, mir: &mir::Body<'tcx>, out: &mut Body, value: &Rvalue<'tcx>, to: Ty<'tcx>) -> Result<Value> {
        let tcx = self.root.tcx;
        Ok(match value {
            Rvalue::Use(operand, _) => Value::Use(self.operand(mir, out, operand)?),
            Rvalue::Repeat(operand, len) => {
                let has_copies = len.try_to_target_usize(tcx).is_none_or(|len| len > 1);
                // Constants can be repeated even if their type cannot be copied.
                if has_copies && let mir::Operand::Move(place) = operand {
                    self.root.copied(place.ty(mir, tcx).ty)?;
                }
                self.root.built(to)?;
                Value::Repeat { operand: self.operand(mir, out, operand)?, has_copies }
            }
            Rvalue::Ref(_, kind, place) => {
                let borrow = match kind {
                    mir::BorrowKind::Shared => Borrow::Shared,
                    mir::BorrowKind::Fake(kind) => Borrow::Fake { shallow: *kind == mir::FakeBorrowKind::Shallow },
                    mir::BorrowKind::Mut { kind: mir::MutBorrowKind::Default } => Borrow::Unique,
                    mir::BorrowKind::Mut { kind: mir::MutBorrowKind::TwoPhaseBorrow } => Borrow::TwoPhase,
                    mir::BorrowKind::Mut { kind: mir::MutBorrowKind::ClosureCapture } => Borrow::Captured,
                };
                Value::Ref(borrow, self.place(mir, out, *place)?)
            }
            Rvalue::RawPtr(kind, place) => {
                let place = self.place(mir, out, *place)?;
                match kind {
                    mir::RawPtrKind::Mut => Value::Raw(true, place),
                    mir::RawPtrKind::Const => Value::Raw(false, place),
                    mir::RawPtrKind::FakeForPtrMetadata => Value::Length(place),
                }
            }
            Rvalue::ThreadLocalRef(_) => Value::ThreadLocal,
            Rvalue::Cast(kind, operand, ty) => {
                let kind = self.root.cast(*kind, operand.ty(mir, tcx), *ty)?;
                Value::Cast(kind, self.operand(mir, out, operand)?, self.root.ty(*ty)?)
            }
            Rvalue::BinaryOp(_, operands) => Value::Compute(self.operands(mir, out, [&operands.0, &operands.1])?),
            Rvalue::UnaryOp(_, operand) => Value::Compute(self.operands(mir, out, [operand])?),
            Rvalue::Discriminant(place) => Value::Discriminant(self.place(mir, out, *place)?),
            Rvalue::Aggregate(kind, operands) => return self.aggregate(mir, out, kind, operands, to),
            Rvalue::CopyForDeref(_) | Rvalue::WrapUnsafeBinder(..) | Rvalue::Reborrow(..) => {
                return Err("an unusual value".into());
            }
        })
    }

    fn aggregate(
        &mut self,
        mir: &mir::Body<'tcx>,
        out: &mut Body,
        kind: &mir::AggregateKind<'tcx>,
        operands: &IndexVec<rustc_abi::FieldIdx, mir::Operand<'tcx>>,
        to: Ty<'tcx>,
    ) -> Result<Value> {
        let tcx = self.root.tcx;
        let (ty, variant, field, written) = match *kind {
            mir::AggregateKind::Array(element) => {
                (Ty::new_array(tcx, element, operands.len() as u64), None, None, None)
            }
            mir::AggregateKind::Tuple => (to, None, None, None),
            mir::AggregateKind::Adt(item, variant, args, written, field) => {
                let adt = tcx.adt_def(item);
                let ty = Ty::new_adt(tcx, adt, args);
                self.root.built(ty)?;
                (ty, adt.is_enum().then_some(variant), field, written)
            }
            mir::AggregateKind::Closure(def, args) => (Ty::new_closure(tcx, def, args), None, None, None),
            mir::AggregateKind::Coroutine(def, args) => (Ty::new_coroutine(tcx, def, args), None, None, None),
            mir::AggregateKind::CoroutineClosure(..) => return Err(ASYNC_CLOSURE.into()),
            mir::AggregateKind::RawPtr(..) => return Err("a pointer made of its parts".into()),
        };
        if self.root.ty(ty)? != self.root.ty(to)? {
            let why = if to.has_opaque_types() { DEFINES_HIDDEN } else { "a value with another type than its place" };
            return Err(why.into());
        }
        if !matches!(kind, mir::AggregateKind::Array(_)) {
            for n in operands.indices() {
                self.root.field(to, variant, field.unwrap_or(n))?;
            }
        }
        let operands = self.operands(mir, out, operands)?;
        Ok(match kind {
            mir::AggregateKind::Closure(def, _) | mir::AggregateKind::Coroutine(def, _) => {
                Value::Closure { body: self.numbers[&def.expect_local()], operands }
            }
            _ => Value::Aggregate {
                variant: variant.map_or(0, |variant| variant.as_u32()),
                field: field.map(|field| field.as_u32()),
                operands,
                written: written.map(|n| n.as_u32()),
            },
        })
    }

    fn terminator(
        &mut self,
        mir: &mir::Body<'tcx>,
        out: &mut Body,
        terminator: &TerminatorKind<'tcx>,
    ) -> Result<Action> {
        let action = match terminator {
            TerminatorKind::Goto { .. }
            | TerminatorKind::Unreachable
            | TerminatorKind::UnwindTerminate(_)
            | TerminatorKind::FalseEdge { .. }
            | TerminatorKind::FalseUnwind { .. } => Action::Nothing,
            TerminatorKind::UnwindResume => Action::Resume,
            TerminatorKind::Return => Action::Return,
            TerminatorKind::SwitchInt { discr, .. } => Action::Switch(self.operand(mir, out, discr)?),
            TerminatorKind::Drop { place, replace, drop, .. } => {
                if place.projection.is_empty() {
                    self.root.dropped(mir.local_decls[place.local].ty)?;
                }
                let place = self.place(mir, out, *place)?;
                Action::Drop { place, is_replaced: *replace, has_way_out: drop.is_some() }
            }
            TerminatorKind::Assert { cond, msg, .. } => Action::Assert(match &**msg {
                mir::AssertKind::BoundsCheck { len, index } => self.operands(mir, out, [cond, len, index])?,
                _ => self.operands(mir, out, [cond])?,
            }),
            TerminatorKind::Call { func, args, destination, target, unwind, .. } => {
                let ty = func.ty(mir, self.root.tcx);
                let is_named = matches!(ty.kind(), ty::FnDef(..))
                    && func.constant().is_some_and(|callee| self.written(callee).is_none());
                let callee = if is_named {
                    Operand::Constant(self.root.constant(Named::Called(ty))?, None)
                } else {
                    self.operand(mir, out, func)?
                };
                self.root.call(ty, !is_named)?;
                let arguments = self.operands(mir, out, args.iter().map(|argument| &argument.node))?;
                let destination = self.place(mir, out, *destination)?;
                out.successors.extend(target.map(|target| target.as_u32()));
                if let mir::UnwindAction::Cleanup(target) = unwind {
                    out.successors.push(target.as_u32());
                }
                return Ok(Action::Call { callee, arguments, destination, returns: target.is_some() });
            }
            TerminatorKind::InlineAsm { .. } => return Err("inline assembly".into()),
            TerminatorKind::TailCall { .. } => return Err("a tail call".into()),
            TerminatorKind::Yield { value, resume_arg, .. } => {
                let value = self.operand(mir, out, value)?;
                Action::Yield { value, given: self.place(mir, out, *resume_arg)? }
            }
            TerminatorKind::CoroutineDrop => Action::Dropped,
        };
        out.successors.extend(terminator.successors().map(|block| block.as_u32()));
        Ok(action)
    }
}
