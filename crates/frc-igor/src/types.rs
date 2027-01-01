//! Checks all bodies of a crate with Cortex's checker as well, and compares every type with rustc's. This is spike K7
//! (plan §26.3). In a crate with errors, it compares which bodies are right.
//!
//! The clock covers rustc's type checking and Cortex's of the same bodies, each with everything loaded that it asks for.
//! rustc does more in that time: it looks at what closures capture and at lints, and it converts the types that are
//! written in the body. Neither side checks borrows here.
//!
//! With `FRC_IGOR_REPLAY=6`, Cortex also checks the bodies six times on Spark's compute lane, with each of [`WORKERS`]. See
//! [`replay`] for what that adds to the file. Its workers take all cores, so use `cargo -j 1` and a quiet machine.

mod own;

use std::collections::HashMap;
use std::fmt::Write;
use std::hint::black_box;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::mpsc::{Sender, channel};
use std::sync::{Mutex, PoisonError};
use std::time::{Duration, Instant};

use asupersync::cx::Cx;
use asupersync::cx::scoped_cpu::ScopedCpuError;
use asupersync::runtime::RuntimeBuilder;
use asupersync::types::Budget;
use frc_base::{Flags, Interner, Term, Terms};
use frc_cortex::check::{Checker, Output};
use frc_cortex::facts::{
    Adt, Bounds, Clause, DynRules, DynShape, Fast, Generics, Impl, Impls, Loader, Lookup, Member, Signature, Trait,
    TypeHead, World,
};
use frc_cortex::infer::{Checks, Stop};
use frc_cortex::tree::{Body, Expr, ExprId, Unary};
use frc_cortex::types::{Def, Kind, Name, Types};
use frc_spark::{Config, Topology, Worker, par_map, session};
use rustc_data_structures::fx::{FxHashSet, FxIndexMap};
use rustc_hir::HirId;
use rustc_hir::def::DefKind;
use rustc_hir::def_id::LocalDefId;
use rustc_middle::ty::adjustment::{Adjust, AutoBorrow};
use rustc_middle::ty::{self, TyCtxt};
use rustc_type_ir::search_graph::Cx as _;

use crate::facts::{Aliases, Items, known};
use crate::nature;
use crate::outline;
use crate::resolve;
use crate::tree::{Converted, convert};

/// The numbers of workers for the replay. Those that are more than the machine has cores are left out.
const WORKERS: [usize; 4] = [1, 8, 36, 64];

/// How often each side checks a body with each kind of cache. The shortest time counts. More tries find a shorter one on a
/// busy machine, so both sides have the same number. `FRC_IGOR_TRIES=0` leaves the times out: they take most of a run.
fn tries() -> usize {
    std::env::var("FRC_IGOR_TRIES").map_or(5, |tries| tries.parse().expect("FRC_IGOR_TRIES is a number of tries"))
}

/// After how many bodies the run in reverse order starts again with empty caches, as each worker of a team does.
const FRESH_AFTER: usize = 500;

/// The reason for a body that rustc rejects and Cortex does not.
const ACCEPTED: &str = "accepted, and not by rustc";

/// A guess at the nanoseconds for an expression. It tells the lane when bodies are worth sharing, and nothing else.
const EXPR_COST: u32 = 400;

/// Set for the control that has to be noticed: numbers without a type then become `i64`. The value says in which run:
/// `backwards`, `replay`, or `1` for all of them. With `nature`, only the answers in [`nature`] become wrong, and with
/// `tree`, one borrow in each body that is read off Scalpel's tree.
fn wrong(run: &str) -> bool {
    std::env::var("FRC_IGOR_WRONG_TYPES").is_ok_and(|value| value == "1" || value == run)
}

/// How many rounds the replay has, if there is one.
fn rounds() -> Option<usize> {
    let rounds = std::env::var("FRC_IGOR_REPLAY").ok()?;
    Some(rounds.parse().expect("FRC_IGOR_REPLAY is a number of rounds"))
}

fn checker<'w, 's, L: Loader>(world: &'w World<L>, terms: &'s Terms, wrong: bool) -> Checker<'w, 's, L> {
    let mut checker = Checker::new(world, Interner::new(terms));
    if wrong {
        let types = checker.types_mut();
        types.common.i32 = types.leaf(Kind::Int, 8);
    }
    checker
}

/// The facts about the items of a crate, none of them loaded yet.
fn new_world<'tcx, 's>(tcx: TyCtxt<'tcx>, terms: &'s Terms) -> World<Items<'tcx, 's>> {
    // Like rustc, which tries again with twice the limit and then only warns.
    let depth = 2 * tcx.recursion_limit().0;
    World::new(Items::new(tcx, terms), depth, |items, one| known(items.tcx, one).map(|item| items.def(item)))
}

/// The text of a file: one line for the crate, what [`memory`] says and the lines of the replay if there is one, then up to
/// twenty examples for each reason why bodies were left out. The first one of a reason has their number. Columns are
/// separated by tabs.
pub fn text(tcx: TyCtxt<'_>, crate_name: &str) -> String {
    let terms = Terms::new(None);
    let mut world = new_world(tcx, &terms);
    let items = &world.loader;

    let mut left_out: FxIndexMap<String, Vec<String>> = FxIndexMap::default();
    let mut leave_out = |why: String, example: String| left_out.entry(why).or_default().push(example);
    let is_rejected = |def| tcx.typeck(def).tainted_by_errors.is_some();
    // A constant such as the length of an array has a type only once rustc has checked the item or the body around it.
    let _ = tcx.ensure_result().check_type_wf(());
    let owners = tcx.hir_body_owners().filter(|&def| !tcx.is_typeck_child(def.to_def_id()));
    let (inner, mut all): (Vec<_>, Vec<_>) = owners.partition(|&def| tcx.def_kind(def) == DefKind::AnonConst);
    all.extend(inner);
    let mut bodies = Vec::new();
    for &def in &all {
        match convert(items, def) {
            Ok(converted) => bodies.push((def, converted)),
            Err(why) if is_rejected(def) => leave_out(format!("rejected, not converted: {why}"), tcx.def_path_str(def)),
            Err(why) => leave_out(format!("not converted: {why}"), tcx.def_path_str(def)),
        }
    }

    let own = resolve::kept().and_then(|kept| {
        if let Some(feature) = outline::unknown_feature(tcx) {
            leave_out(format!("read from rustc: the feature `{feature}`"), "all bodies".into());
            return None;
        }
        let is_spoiled = std::env::var("FRC_IGOR_WRONG_TYPES").is_ok_and(|value| value == "tree");
        Some(own::replace(&world, &terms, &kept, &mut bodies, is_spoiled, &mut leave_out))
    });
    let own = own.map_or_else(String::new, |own| format!("\t{} from Scalpel\t{}", own.count, own.time));

    // The first run asks for all facts.
    let mut first = checker(&world, &terms, wrong("first"));
    let mut compared = 0;
    let mut right = Vec::new();
    for (def, converted) in &bodies {
        let place = |id: HirId| tcx.sess.source_map().span_to_diagnostic_string(tcx.hir_span(id));
        if let Err((stop, at)) = first.check(&converted.body) {
            let kind = match stop {
                Stop::Unsupported(why) => format!("unsupported: {why}"),
                Stop::Unknown(why) => format!("unknown: {why}"),
                Stop::Mismatch(why) => format!("mismatch: {why}"),
            };
            let failed: Vec<_> = first.failed(stop).iter().map(|&term| items.show(first.types(), term)).collect();
            let what = format!("{}: {}", tcx.def_path_str(*def), failed.join(" || "));
            let kind = if is_rejected(*def) { format!("rejected, {kind}") } else { kind };
            leave_out(kind, format!("{what} at {}", place(converted.exprs[at.index()])));
            continue;
        }
        if is_rejected(*def) {
            let span = tcx.sess.source_map().span_to_diagnostic_string(tcx.hir_body_owned_by(*def).value.span);
            leave_out(ACCEPTED.into(), format!("{} at {span}", tcx.def_path_str(*def)));
            continue;
        }
        let mut comparison = Comparison { items, typeck: tcx.typeck(*def), converted, compared: 0, wrong: None };
        comparison.all(&first);
        compared += comparison.compared;
        match comparison.wrong {
            None => right.push((*def, &converted.body, found(first.output()))),
            Some((id, what)) => leave_out("another type".into(), format!("{what} at {}", place(id))),
        }
    }
    drop(first);
    if tcx.dcx().has_errors().is_some() {
        // How long something takes is asked for correct programs only.
        let mut out = format!("{crate_name}\t{} bodies\t{} the same{own}\n", all.len(), right.len());
        write_reasons(&mut out, &left_out);
        return out;
    }
    let shown = Types::new(Interner::new(&terms));

    // What a body gets must not depend on the bodies before it.
    for some in right.rchunks(FRESH_AFTER) {
        let mut backwards = checker(&world, &terms, wrong("backwards"));
        for (def, body, expected) in some.iter().rev() {
            if let Some(change) = change(&mut backwards, body, expected) {
                leave_out("another type in reverse order".into(), change.text(tcx, items, &shown, *def));
            }
        }
    }

    let mut shortest = vec![[u64::MAX; 2]; right.len()];
    for _ in 0..tries() {
        let mut checker = checker(&world, &terms, wrong("first"));
        for pass in 0..2 {
            for ((_, body, _), shortest) in right.iter().zip(&mut shortest) {
                let start = Instant::now();
                let _ = black_box(checker.check(body).is_ok());
                shortest[pass] = shortest[pass].min(start.elapsed().as_nanos() as u64);
            }
        }
    }
    let ours = sums(&shortest);
    let is_right: FxHashSet<_> = right.iter().map(|(def, _, _)| *def).collect();
    let (theirs, whole) = {
        let whole = time_rustc(tcx, &all);
        let compared = all.iter().zip(&whole).filter(|(def, _)| is_right.contains(def)).map(|(_, times)| *times);
        (sums(&compared.collect::<Vec<_>>()), sums(&whole))
    };
    let asked = {
        let bodies = bodies.iter().filter(|(def, _)| is_right.contains(def)).map(|(def, body)| (*def, body));
        nature::compare(&world, &terms, &bodies.collect::<Vec<_>>(), wrong("nature"), &mut leave_out)
    };

    let defs: Vec<_> = right.iter().map(|(def, _, _)| *def).collect();
    let (bodies, expected): (Vec<_>, Vec<_>) = right.into_iter().map(|(_, body, found)| (body, found)).unzip();
    let exprs: usize = bodies.iter().map(|body| body.tree.exprs.len()).sum();
    let mut out = format!("{crate_name}\t{} bodies\t{} compared\t{exprs} expressions", all.len(), bodies.len());
    let _ = write!(out, "\t{compared} types");
    for [empty, full] in [ours, theirs, whole] {
        let _ = write!(out, "\t{empty}\t{full}");
    }
    let [first, second] = asked.ours;
    let _ = write!(out, "\t{} questions\t{first}\t{second}\t{}{own}", asked.questions, asked.theirs);
    out.push('\n');
    if let Some(rounds) = rounds() {
        if let [Some(ours), Some(theirs)] = memory(tcx, &defs) {
            let _ = writeln!(out, "memory\t{ours}\t{theirs}");
        }
        // The items have the numbers of all definitions, so the replay needs these and no new ones.
        let items = std::mem::replace(&mut world.loader, Items::new(tcx, &terms));
        let Replayed { lines, changes } = replay(world, &items, &Work { terms: &terms, bodies, expected, rounds });
        out.push_str(&lines);
        for (n, change) in changes {
            leave_out("another type in the replay".into(), change.text(tcx, &items, &shown, defs[n]));
        }
    }
    write_reasons(&mut out, &left_out);
    out
}

fn write_reasons(out: &mut String, left_out: &FxIndexMap<String, Vec<String>>) {
    for (why, examples) in left_out {
        for (n, example) in examples.iter().enumerate().take(20) {
            let count = if n == 0 { examples.len() } else { 0 };
            let _ = writeln!(out, "{count}\t{why}\t{}", example.replace(['\t', '\n'], " "));
        }
    }
}

/// Zero if nothing was measured.
fn sums(shortest: &[[u64; 2]]) -> [u64; 2] {
    [0, 1].map(|pass| shortest.iter().map(|body| body[pass]).filter(|&time| time < u64::MAX).sum())
}

/// Nanoseconds that rustc takes for each of these bodies: starting with an empty cache of the solver, and with a full one.
fn time_rustc(tcx: TyCtxt<'_>, bodies: &[LocalDefId]) -> Vec<[u64; 2]> {
    let mut shortest = vec![[u64::MAX; 2]; bodies.len()];
    for _ in 0..tries() {
        tcx.with_global_cache(std::mem::take);
        for pass in 0..2 {
            for (def, shortest) in bodies.iter().zip(&mut shortest) {
                let start = Instant::now();
                black_box(rustc_hir_typeck::inspect_typeck(tcx, *def, |_, _, _| {}));
                shortest[pass] = shortest[pass].min(start.elapsed().as_nanos() as u64);
            }
        }
    }
    shortest
}

/// How many kilobytes Cortex and rustc add to this process while they check these bodies and keep the results. Cortex
/// starts with nothing and also loads its facts and converts the bodies. rustc has loaded what it needs, and starts with
/// an empty cache of its solver. Only Linux tells.
///
/// Memory that was free before does not count, so both numbers can be too small.
fn memory(tcx: TyCtxt<'_>, bodies: &[LocalDefId]) -> [Option<u64>; 2] {
    let ours = peak(|| {
        let terms = Terms::new(None);
        let world = new_world(tcx, &terms);
        let bodies: Vec<_> = bodies.iter().filter_map(|&def| convert(&world.loader, def).ok()).collect();
        let mut checker = checker(&world, &terms, false);
        let results = bodies.iter().map(|body| checker.check(&body.body).is_ok().then(|| found(checker.output())));
        black_box(results.collect::<Vec<_>>());
    });
    // What the old cache has must not become free, or the new one would use that memory.
    let old = tcx.with_global_cache(std::mem::take);
    let theirs = peak(|| {
        for &def in bodies {
            black_box(rustc_hir_typeck::inspect_typeck(tcx, def, |_, _, _| {}));
        }
    });
    tcx.with_global_cache(|cache| *cache = old);
    [ours, theirs]
}

/// How many kilobytes the process has at most during the work, more than before.
fn peak(work: impl FnOnce()) -> Option<u64> {
    let resident = |field| {
        let status = std::fs::read_to_string("/proc/self/status").ok()?;
        status.lines().find_map(|line| line.strip_prefix(field))?.split_whitespace().next()?.parse::<u64>().ok()
    };
    // From now on the system looks for a new peak.
    std::fs::write("/proc/self/clear_refs", "5").ok()?;
    let before = resident("VmRSS:")?;
    work();
    Some(resident("VmHWM:")?.saturating_sub(before))
}

/// Everything that the checker finds in a body.
type Found = (Vec<Option<Term>>, Vec<Option<Term>>, Vec<Option<Term>>, Vec<(ExprId, Term)>);

fn found(out: &Output) -> Found {
    (out.exprs.clone(), out.adjusted.clone(), out.pats.clone(), out.items.clone())
}

/// Where a check of a body first differs from the first run.
#[derive(Clone, Copy)]
enum Change {
    Stopped(Stop),
    /// The type now and the type in the first run. It is missing if it has open variables, which only their body knows.
    Term(&'static str, [Option<Term>; 2]),
    Number(&'static str),
}

/// Checks a body and compares the result with that of the first run.
fn change<'w, L: Loader>(checker: &mut Checker<'w, '_, L>, body: &'w Body, expected: &Found) -> Option<Change> {
    if let Err((stop, _)) = checker.check(body) {
        return Some(Change::Stopped(stop));
    }
    let now = found(checker.output());
    if now == *expected {
        return None;
    }
    let closed = |term: Option<Term>| term.filter(|&term| !checker.types().has(term, Flags::INFER));
    let first = |what, now: &[Option<Term>], expected: &[Option<Term>]| {
        let (now, expected) = now.iter().zip(expected).find(|(now, expected)| now != expected)?;
        Some(Change::Term(what, [closed(*now), closed(*expected)]))
    };
    let items = |all: &[(ExprId, Term)]| all.iter().map(|&(_, item)| Some(item)).collect::<Vec<_>>();
    first("type", &now.0, &expected.0)
        .or_else(|| first("adjusted type", &now.1, &expected.1))
        .or_else(|| first("type of a pattern", &now.2, &expected.2))
        .or_else(|| first("item", &items(&now.3), &items(&expected.3)))
        .or(Some(Change::Number("other items")))
}

impl Change {
    fn text(self, tcx: TyCtxt<'_>, items: &Items<'_, '_>, types: &Types<'_>, def: LocalDefId) -> String {
        let show = |term: Option<Term>| term.map_or("something open".into(), |term| items.show(types, term));
        let what = match self {
            Change::Stopped(stop) => format!("{stop:?}"),
            Change::Term(what, [now, expected]) => format!("{what}: {} and not {}", show(now), show(expected)),
            Change::Number(what) => what.into(),
        };
        format!("{}: {what}", tcx.def_path_str(def))
    }
}

/// What the replay found out: a line for each measurement, and the bodies that got other types, by their number.
#[derive(Default)]
struct Replayed {
    lines: String,
    changes: Vec<(usize, Change)>,
}

/// What the replay does.
struct Work<'a> {
    terms: &'a Terms,
    bodies: Vec<&'a Body>,
    /// What the first run found in each body. This was compared with rustc.
    expected: Vec<Found>,
    rounds: usize,
}

/// Checks the bodies on the compute lane. Returns a line for each measurement, with these columns:
///
/// 1. `replay`, the round, the number of workers, and `a` or `b`. Each number of workers is measured twice in a round.
///    Both do the same, so their difference is what the machine adds. Every second round goes backwards.
/// 2. How many workers got a thread.
/// 3. Nanoseconds for all bodies, by the clock and as the sum over the workers, and for the longest body, if every
///    worker starts without answers to goals. Workers do not share such answers. The more there are, the more often a
///    common goal is answered, and the sum shows this. The clock cannot be faster than the longest body.
/// 4. The same three numbers with all answers that a worker has collected, divided by the number of repetitions.
/// 5. In how many bodies a worker found other types than the first run, or stopped. It has to be zero.
/// 6. How many facts were loaded during the measurement. The first run has loaded nearly all, and the interner is full
///    too, so the times do not show what it costs to fill them.
///
/// If something goes wrong, the last line says `replay`, `failed` and why.
#[expect(clippy::result_large_err, reason = "asupersync chose the size of its error type")]
fn replay(world: World<Items<'_, '_>>, items: &Items<'_, '_>, work: &Work<'_>) -> Replayed {
    if work.bodies.is_empty() {
        return Replayed::default();
    }
    let cores = Topology::detect().choose(None).len();
    // One more for the thread that measures.
    let runtime = RuntimeBuilder::new().worker_threads(1).enable_platform_reactor(false);
    let runtime = runtime.scoped_cpu_worker_limit(cores + 1).build().expect("a runtime");
    let cx = runtime.handle().request_cx_with_budget(Budget::INFINITE);
    let (questions, inbox) = channel();
    let world = world.with_loader(Remote { questions, asked: AtomicUsize::new(0) });
    let replayed = Mutex::new(Replayed::default());
    let (cx, slot) = (&cx, &replayed);
    let result = cx.scoped_cpu(1, |threads| {
        threads.spawn(move |_| measure(cx, &world, work, cores, slot))?;
        // Ends when the other thread is done with the world, or has panicked.
        for question in inbox {
            question(items);
        }
        Ok(())
    });
    let mut replayed = replayed.into_inner().unwrap_or_else(PoisonError::into_inner);
    let result: Result<(), ScopedCpuError> = result.and_then(|started| started);
    if let Err(error) = result {
        let _ = writeln!(replayed.lines, "replay\tfailed\t{}", error.to_string().replace(['\t', '\n'], " "));
    }
    replayed
}

fn measure<Caps: Send + Sync + 'static>(
    cx: &Cx<Caps>,
    world: &World<Remote>,
    work: &Work<'_>,
    cores: usize,
    replayed: &Mutex<Replayed>,
) {
    let Work { terms, bodies, expected, rounds } = work;
    let teams = WORKERS.into_iter().filter(|&team| team <= cores);
    let teams: Vec<_> = teams.flat_map(|team| [(team, "a"), (team, "b")]).collect();
    let exprs: usize = bodies.iter().map(|body| body.tree.exprs.len()).sum();
    let once: Vec<usize> = (0..bodies.len()).collect();
    let cost = |&n: &usize| (bodies[n].tree.exprs.len() as u32).saturating_mul(EXPR_COST);

    for round in 0..*rounds {
        for step in 0..teams.len() {
            let (team, name) = teams[if round % 2 == 0 { step } else { teams.len() - 1 - step }];
            // A small crate is over before all workers have woken up, so it is repeated.
            let times = (200_000 * team / exprs.max(1)).clamp(1, 1_000);
            let many: Vec<usize> = std::iter::repeat_n(&once, times).flatten().copied().collect();
            let config = Config { workers: Some(team), unpinned: false };
            let asked = world.loader.asked.load(Ordering::Relaxed);
            let measured = session(cx, &config, |w| {
                let checkers: Vec<_> = (0..team).map(|_| Mutex::new(checker(world, terms, wrong("replay")))).collect();
                let own = |w: &Worker| checkers[w.index()].lock().expect("no check panics");
                let check = |w: &Worker, &n: &usize| {
                    let mut checker = own(w);
                    let start = Instant::now();
                    let _ = black_box(checker.check(bodies[n]).is_ok());
                    start.elapsed().as_nanos() as u64
                };
                let pass = |numbers: &[usize]| {
                    let start = Instant::now();
                    let each = par_map(w, numbers, cost, check);
                    let clock = start.elapsed().as_nanos() as u64;
                    let times = (numbers.len() / bodies.len()) as u64;
                    [clock, each.iter().sum(), each.iter().copied().max().unwrap_or(0)].map(|time| time / times)
                };
                start_all(w, team);
                let [empty, full] = [pass(&once), pass(&many)];
                let changes = par_map(w, &once, cost, |w, &n| Some((n, change(&mut own(w), bodies[n], &expected[n])?)));
                (empty, full, changes.into_iter().flatten().collect::<Vec<_>>())
            });
            let mut replayed = replayed.lock().unwrap_or_else(PoisonError::into_inner);
            let Replayed { lines, changes } = &mut *replayed;
            let ((empty, full, different), report) = match measured {
                Ok(measured) => measured,
                Err(error) => {
                    let _ = writeln!(lines, "replay\tfailed\t{}", error.to_string().replace(['\t', '\n'], " "));
                    return;
                }
            };
            let asked = world.loader.asked.load(Ordering::Relaxed) - asked;
            let _ = write!(lines, "replay\t{round}\t{team}\t{name}\t{}", report.workers.len());
            for nanoseconds in empty.into_iter().chain(full) {
                let _ = write!(lines, "\t{nanoseconds}");
            }
            let _ = writeln!(lines, "\t{}\t{asked}", different.len());
            changes.extend(different);
        }
    }
}

/// Keeps the lane busy for a moment. It starts its threads only when there is work for them.
pub(crate) fn start_all(w: &Worker, team: usize) {
    const MOMENT: Duration = Duration::from_micros(200);
    let wait = |_: &Worker, _: &u8| {
        let start = Instant::now();
        while start.elapsed() < MOMENT {
            std::hint::spin_loop();
        }
        start.elapsed()
    };
    black_box(par_map(w, &vec![0; 8 * team], |_| MOMENT.as_nanos() as u32, wait));
}

/// Something that a worker wants to know from the thread that has rustc's tables.
type Question = Box<dyn FnOnce(&Items<'_, '_>) + Send>;

/// The loader of a replay: asks the thread that has rustc's tables, because no other may read them.
///
/// The first run has not loaded everything. Goals for auto traits can form a cycle, and which facts a cycle needs depends
/// on the goal that it is entered from. So a worker that starts with another body may get to facts that are still missing.
struct Remote {
    questions: Sender<Question>,
    asked: AtomicUsize,
}

impl Remote {
    fn ask<T: Send + 'static>(&self, question: impl FnOnce(&Items<'_, '_>) -> T + Send + 'static) -> T {
        self.asked.fetch_add(1, Ordering::Relaxed);
        let (answer, inbox) = channel();
        // The worker waits for the answer, so it is there to receive it.
        let question = move |items: &Items<'_, '_>| drop(answer.send(question(items)));
        self.questions.send(Box::new(question)).expect("questions are answered until the replay is over");
        inbox.recv().expect("every question has an answer")
    }
}

impl Loader for Remote {
    fn generics(&self, of: Def) -> Generics {
        self.ask(move |items| items.generics(of))
    }

    fn clauses(&self, of: Def) -> Vec<Clause> {
        self.ask(move |items| items.clauses(of))
    }

    fn signature(&self, of: Def) -> Signature {
        self.ask(move |items| items.signature(of))
    }

    fn type_of(&self, of: Def) -> Term {
        self.ask(move |items| items.type_of(of))
    }

    fn adt(&self, of: Def) -> Adt {
        self.ask(move |items| items.adt(of))
    }

    fn a_trait(&self, of: Def) -> Trait {
        self.ask(move |items| items.a_trait(of))
    }

    fn implementation(&self, of: Def) -> Impl {
        self.ask(move |items| items.implementation(of))
    }

    fn impls(&self, of: Def) -> Impls {
        self.ask(move |items| items.impls(of))
    }

    fn inherent(&self, of: TypeHead) -> HashMap<Name, Vec<Member>, Fast> {
        self.ask(move |items| items.inherent(of))
    }

    fn in_scope(&self, of: Lookup) -> Vec<Member> {
        self.ask(move |items| items.in_scope(of))
    }

    fn bounds(&self, of: Def) -> Bounds {
        self.ask(move |items| items.bounds(of))
    }

    fn shape(&self, of: u32) -> DynShape {
        self.ask(move |items| items.shape(of))
    }

    fn const_types(&self, of: Def) -> Vec<Term> {
        self.ask(move |items| items.const_types(of))
    }

    fn dyn_rules(&self, of: Def) -> Checks<DynRules> {
        self.ask(move |items| items.dyn_rules(of))
    }

    fn is_local(&self, of: Def) -> bool {
        self.ask(move |items| items.is_local(of))
    }
}

struct Comparison<'a, 'tcx, 's> {
    items: &'a Items<'tcx, 's>,
    typeck: &'tcx ty::TypeckResults<'tcx>,
    converted: &'a Converted,
    compared: u64,
    /// The first difference.
    wrong: Option<(HirId, String)>,
}

impl Comparison<'_, '_, '_> {
    fn one(&mut self, types: &Types<'_>, id: HirId, what: &str, ours: Term, theirs: Term) {
        self.compared += 1;
        if ours != theirs && self.wrong.is_none() {
            let (ours, theirs) = (self.items.show(types, ours), self.items.show(types, theirs));
            self.wrong = Some((id, format!("{what}: {ours} and not {theirs}")));
        }
    }

    fn all<L: Loader>(&mut self, checker: &Checker<'_, '_, L>) {
        let (out, types) = (checker.output(), checker.types());
        let Converted { body, exprs, pats } = self.converted;
        let items = self.items;
        let ty = |ty| items.ty(ty, Aliases::Rigid);
        // rustc borrows the operands of overloaded operators, and notes it as an adjustment.
        let mut is_operand = vec![false; exprs.len()];
        let mut is_callee = vec![false; exprs.len()];
        let mut mark = |id: &ExprId| is_operand[id.index()] = true;
        for expr in &body.tree.exprs {
            match expr {
                Expr::Binary(operator, one, two) if operator.is_comparison() => {
                    mark(one);
                    mark(two);
                }
                Expr::AssignOp(_, one, _) | Expr::Index(one, _) => mark(one),
                Expr::Unary(Unary::Deref, on) => mark(on),
                Expr::Call(callee, _) => is_callee[callee.index()] = true,
                _ => {}
            }
        }
        for (n, &id) in exprs.iter().enumerate() {
            let (Some(ours), Some(theirs)) = (out.exprs[n], self.typeck.node_type_opt(id)) else {
                self.wrong.get_or_insert_with(|| (id, "an expression without a type".into()));
                continue;
            };
            self.one(types, id, "type", ours, ty(theirs));
            let adjusted = out.adjusted[n].unwrap_or(ours);
            // How rustc borrows a closure for a call depends on what the closure captures. Cortex does not find that out.
            let is_called_closure = is_callee[n] && types.kind(adjusted) == Kind::Closure;
            let mut adjustments = self.typeck.adjustments().get(id).map_or(&[][..], |all| all);
            if (is_operand[n] || is_called_closure)
                && let [before @ .., last] = adjustments
                && let Adjust::Borrow(AutoBorrow::Ref(_)) = last.kind
            {
                adjustments = before;
            }
            let theirs = adjustments.last().map_or(theirs, |last| last.target);
            self.one(types, id, "adjusted type", adjusted, ty(theirs));
        }
        for (ours, &id) in out.pats.iter().zip(pats) {
            let (Some(ours), Some(theirs)) = (*ours, self.typeck.node_type_opt(id)) else {
                self.wrong.get_or_insert_with(|| (id, "a pattern without a type".into()));
                continue;
            };
            self.one(types, id, "type of a pattern", ours, ty(theirs));
        }
        for &(expr, ours) in &out.items {
            let id = exprs[expr.index()];
            let Some(item) = self.typeck.type_dependent_def_id(id) else {
                self.wrong.get_or_insert_with(|| (id, "an item that rustc did not look up".into()));
                continue;
            };
            let args = items.args(self.typeck.node_args(id), Aliases::Rigid);
            let item = items.def(item);
            let theirs = items.with_types(|types| types.make(Kind::FnDef, item.0, &args));
            self.one(types, id, "item", ours, theirs);
        }
    }
}
