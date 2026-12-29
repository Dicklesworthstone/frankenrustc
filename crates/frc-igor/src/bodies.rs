//! Custody and rustc build the same bodies, and the results are compared (plan §26.3, spike K10).
//!
//! Custody starts from rustc's THIR here, which [`convert`] brings into the form that Custody expects of a type checker.
//! That is on no clock. What rustc spends is reported by query: `thir_body` lowers patterns and applies what the type
//! checker found, `check_match` checks that patterns are exhaustive, and `mir_built` builds the body, removes what cannot
//! be reached and runs seven lints that Custody does not have. `mir_promoted` comes after that. It checks what constants
//! may do and gives constants inside of functions bodies of their own. Custody does not do that yet, so its time only
//! shows how much is missing.
//!
//! Custody asks Cortex what types are like, and Custody's clock covers the answers. Before a body is on the clock, a second
//! Custody goes ahead with tables of its own, so that everything Cortex has to know about items is loaded, as it is for
//! rustc after type checking. Whatever rustc has to answer in Cortex's place is reported with the reason.
//!
//! Two bodies count as the same if every block, action, variable, constant and written type is, except for the numbers of
//! blocks and variables. Not compared: places in the source, names for the debugger, the operands of messages other than
//! those of index checks, whether the program or the compiler asked for a coercion or a call, and `Nop`. What both sides
//! find wrong with the patterns has to be the same too, see [`patterns`].

mod convert;
mod patterns;
mod table;
mod theirs;
mod walk;

use std::cell::{Cell, RefCell};
use std::fmt::Write;
use std::panic::AssertUnwindSafe;
use std::sync::{Mutex, OnceLock, PoisonError};

use frc_custody::body::{Action, Operand, Value};
use frc_custody::build::Room;
use frc_custody::build::graph::Built;
use frc_custody::build::tree::{Kind, Tree};
use frc_custody::patterns::{Finding, Patterns, Rules};
use rustc_data_structures::fx::{FxHashSet, FxIndexMap};
use rustc_hir::def::DefKind;
use rustc_hir::def_id::LocalDefId;
use rustc_middle::mir;
use rustc_middle::thir::{ExprId, Thir};
use rustc_middle::ty::TyCtxt;
use rustc_middle::util::Providers;

use crate::clock::with_share;
use convert::Origins;
use table::{Asked, Facts, Table};

/// How often each side builds a body again, now that rustc knows the answers to all questions about types.
const ROUNDS: usize = 3;

static ORIGINAL: OnceLock<Providers> = OnceLock::new();
/// Bodies that rustc has begun to build. If that was for a constant in some type, it does not happen on our clock.
static BEGUN: Mutex<Option<FxHashSet<LocalDefId>>> = Mutex::new(None);

fn begin(def: LocalDefId) -> &'static Providers {
    BEGUN.lock().unwrap_or_else(PoisonError::into_inner).get_or_insert_default().insert(def);
    ORIGINAL.get().expect("set together with this function")
}

fn has_begun(def: LocalDefId) -> bool {
    BEGUN.lock().unwrap_or_else(PoisonError::into_inner).as_ref().is_some_and(|all| all.contains(&def))
}

/// Notes when rustc builds a body.
pub fn install(providers: &mut Providers) {
    ORIGINAL.get_or_init(|| *providers);
    providers.queries.thir_body = |tcx, def| (begin(def).queries.thir_body)(tcx, def);
    providers.queries.mir_built = |tcx, def| (begin(def).queries.mir_built)(tcx, def);
}

thread_local! {
    static IS_OURS: Cell<bool> = const { Cell::new(false) };
    static PANIC: RefCell<String> = const { RefCell::new(String::new()) };
    /// What the clock adds to each time.
    static COST: Cell<u64> = const { Cell::new(0) };
}

/// Nanoseconds that this thread ran for something.
fn cpu<T>(act: impl FnOnce() -> T) -> (T, u64) {
    let (result, time, share) = with_share(act);
    (result, ((time as f64 * share) as u64).saturating_sub(COST.get()))
}

/// A bug of ours must look like one, and not like one of rustc's.
fn catch(act: impl FnOnce()) -> Result<(), String> {
    IS_OURS.set(true);
    let result = std::panic::catch_unwind(AssertUnwindSafe(act));
    IS_OURS.set(false);
    result.map_err(|_| format!("a bug in Custody: {}", PANIC.take()))
}

fn watch_panics() {
    let theirs = std::panic::take_hook();
    std::panic::set_hook(Box::new(move |info| {
        if IS_OURS.get() {
            let message = info.payload_as_str().unwrap_or("no message").to_owned();
            let place = info.location().map(|at| format!("{}:{}", at.file(), at.line())).unwrap_or_default();
            PANIC.set(format!("{message} at {place}"));
        } else {
            theirs(info);
        }
    }));
}

/// Nanoseconds for one body: rustc's three queries, then Custody's check of patterns and its builder.
type Times = [u64; 5];

#[derive(Default)]
struct Sum {
    /// How many bodies have patterns that were compared, and how many of these rustc rejects for them.
    checked: u64,
    rejected: u64,
    bodies: u64,
    actions: u64,
    blocks: u64,
    variables: u64,
    /// How many bodies the times are about.
    timed: u64,
    first: Times,
    fastest: Times,
    /// Nanoseconds in `mir_promoted`. It consumes the body, so there is only one round.
    promoted: u64,
    /// Who answered questions about types in Custody's first round, for patterns and for the body.
    asked: [Asked; 2],
}

enum Outcome {
    Same,
    LeftOut(String),
    Different(String, String),
}

/// Custody, with memory that every body uses.
struct Custody<'tcx> {
    table: Table<'tcx>,
    patterns: Patterns,
    rules: Rules,
    room: Room,
    tree: Tree,
    built: Built,
    wrong: Option<Wrong>,
}

/// What Custody made of a body. The nanoseconds and the questions are those for its patterns, then those for its blocks.
struct Done {
    found: Vec<Finding>,
    /// Whether the body was built, or which bug prevented that.
    result: Result<(), String>,
    times: [u64; 2],
    asked: [Asked; 2],
}

struct Desk<'tcx> {
    /// Loads what Cortex has to know, on no clock.
    scout: Custody<'tcx>,
    custody: Custody<'tcx>,
    theirs: Built,
}

/// What `FRC_IGOR_WRONG_BODIES` makes wrong in every body that has such a thing.
#[derive(Clone, Copy)]
enum Wrong {
    /// The first drop becomes a jump.
    Drop,
    /// The last block with several successors has the first two the other way round.
    Edge,
    /// The last statement that moves something copies it.
    Move,
    /// The last variable is `mut` if it was not, or the other way round.
    Mut,
    /// Custody does not see the last arm of each `match` as it checks patterns.
    Arm,
    /// Custody does not see guards as it checks patterns.
    Guard,
    /// Cortex does not hear of the clauses of a body.
    Clauses,
}

fn wrong(tcx: TyCtxt<'_>) -> Option<Wrong> {
    let name = std::env::var("FRC_IGOR_WRONG_BODIES").ok()?;
    let all = [
        ("drop", Wrong::Drop),
        ("edge", Wrong::Edge),
        ("move", Wrong::Move),
        ("mut", Wrong::Mut),
        ("arm", Wrong::Arm),
        ("guard", Wrong::Guard),
        ("clauses", Wrong::Clauses),
    ];
    let Some(&(_, wrong)) = all.iter().find(|(known, _)| *known == name) else {
        let names = all.map(|(known, _)| known).join(", ");
        tcx.dcx().fatal(format!("FRC_IGOR_WRONG_BODIES is `{name}`, but has to be one of {names}"));
    };
    Some(wrong)
}

/// One line for the crate, then up to twenty examples for each reason why bodies were left out or differ. The first one
/// of a reason has their number. After them comes why rustc had to answer questions about types, how often, and how many
/// nanoseconds that took, and then what Custody found wrong with patterns, each with its name in rustc and its place.
/// Columns are separated by tabs.
pub fn text(tcx: TyCtxt<'_>, crate_name: &str) -> String {
    watch_panics();
    COST.set((0..1000).map(|_| cpu(|| ()).1).min().unwrap_or(0));
    let facts = Facts::new(tcx);
    let mut desk = Desk {
        scout: Custody::new(tcx, facts, None),
        custody: Custody::new(tcx, facts, wrong(tcx)),
        theirs: Built::default(),
    };
    let mut reasons: FxIndexMap<String, Vec<String>> = FxIndexMap::default();
    let mut total = Sum::default();
    let mut findings = String::new();
    let mut bodies = 0_u64;
    for def in tcx.hir_body_owners() {
        // rustc lowers and computes a constant inside of a type together with the type, before it checks any body.
        if tcx.def_kind(def) == DefKind::AnonConst {
            continue;
        }
        // It crashes if it is asked for the body of an intrinsic that has none that means anything.
        if tcx.is_intrinsic_that_must_be_overridden(def) {
            continue;
        }
        bodies += 1;
        let (reason, example) = match body(tcx, def, &mut desk, &mut total, &mut findings) {
            Outcome::Same => continue,
            Outcome::LeftOut(why) => (format!("left out: {why}"), tcx.def_path_str(def)),
            Outcome::Different(what, example) => (format!("different: {what}"), example),
        };
        reasons.entry(reason).or_default().push(example);
    }
    let Sum { checked, rejected, bodies: same, actions, blocks, variables, timed, first, fastest, promoted, asked } =
        total;
    let mut out = format!("{crate_name}\t{bodies} bodies\t{same} the same\t{actions} actions\t{blocks} blocks");
    let _ = write!(out, "\t{variables} variables\t{timed} timed\t{} types", desk.custody.table.len());
    let _ = write!(out, "\t{checked} checked\t{rejected} rejected");
    for time in first.into_iter().chain(fastest).chain([promoted]) {
        let _ = write!(out, "\t{time}");
    }
    let mut to_rustc = String::new();
    for (what, Asked { cortex, rustc }) in ["patterns", "bodies"].into_iter().zip(asked) {
        let sum = |n: usize| rustc.values().map(|numbers| numbers[n]).sum::<u64>();
        let _ = write!(out, "\t{cortex} by Cortex\t{} by rustc\t{}", sum(0), sum(1));
        for (why, [questions, nanoseconds]) in rustc {
            let _ = writeln!(to_rustc, "0\tasked rustc for {what}: {why}\t{questions}\t{nanoseconds}");
        }
    }
    out.push('\n');
    for (why, examples) in reasons {
        for (n, example) in examples.iter().enumerate().take(20) {
            let count = if n == 0 { examples.len() } else { 0 };
            let _ = writeln!(out, "{count}\t{why}\t{}", example.replace(['\t', '\n'], " "));
        }
    }
    out + &to_rustc + &findings
}

impl<'tcx> Custody<'tcx> {
    fn new(tcx: TyCtxt<'tcx>, facts: Facts<'tcx>, wrong: Option<Wrong>) -> Self {
        Custody {
            table: Table::new(tcx, facts, matches!(wrong, Some(Wrong::Clauses))),
            patterns: Patterns::default(),
            rules: Rules { ignores_empty: tcx.features().exhaustive_patterns(), limit: tcx.pattern_complexity_limit().0 },
            room: Room::default(),
            tree: Tree::default(),
            built: Built::default(),
            wrong,
        }
    }

    /// Gets a body from rustc's type checker. That is on no clock.
    fn receive(
        &mut self,
        tcx: TyCtxt<'tcx>,
        def: LocalDefId,
        thir: (&Thir<'tcx>, ExprId),
    ) -> Result<Origins<'tcx>, String> {
        self.tree.clear();
        let origins = convert::convert(tcx, def, thir, &mut self.table, &mut self.tree)?;
        self.table.prepare(def);
        Ok(origins)
    }

    /// Checks the patterns of the body that was received, and builds it. An error is a bug in the check of patterns.
    fn work(&mut self, def: LocalDefId) -> Result<Done, String> {
        let mut found = Vec::new();
        let (result, checking) = cpu(|| {
            catch(|| {
                self.table.enter(def);
                found = self.check();
            })
        });
        if result.is_err() {
            self.patterns = Patterns::default();
        }
        result?;
        let asked = self.table.take_asked();
        let (result, building) =
            cpu(|| catch(|| self.room.build(&self.tree, &mut self.table, &mut self.built)));
        if result.is_err() {
            self.room = Room::default();
        }
        Ok(Done { found, result, times: [checking, building], asked: [asked, self.table.take_asked()] })
    }

    /// What is wrong with the patterns.
    fn check(&mut self) -> Vec<Finding> {
        let mut spoiled = None;
        if let Some(wrong @ (Wrong::Arm | Wrong::Guard)) = self.wrong {
            let tree = spoiled.insert(self.tree.clone());
            if matches!(wrong, Wrong::Guard) {
                tree.arms.iter_mut().for_each(|arm| arm.guard = None);
            }
            for expr in tree.exprs.iter_mut().filter(|_| matches!(wrong, Wrong::Arm)) {
                if let Kind::Match { arms, .. } = &mut expr.kind {
                    arms.len = arms.len.saturating_sub(1);
                }
            }
        }
        self.patterns.check(spoiled.as_ref().unwrap_or(&self.tree), &mut self.table, self.rules).to_vec()
    }
}

fn body<'tcx>(
    tcx: TyCtxt<'tcx>,
    def: LocalDefId,
    desk: &mut Desk<'tcx>,
    total: &mut Sum,
    findings: &mut String,
) -> Outcome {
    let left_out = |why: &str| Outcome::LeftOut(why.to_owned());
    if matches!(tcx.def_kind(def), DefKind::Const | DefKind::AssocConst) && tcx.const_of_item(def).is_some() {
        return left_out("a constant that rustc keeps as a part of the type system");
    }
    if tcx.typeck(def).tainted_by_errors.is_some() {
        return left_out("a body with errors in it");
    }
    let is_timed = !has_begun(def);
    let (thir, lower) = cpu(|| tcx.thir_body(def));
    let Ok((thir, value)) = thir else { return left_out("a body with errors in it") };
    if thir.is_stolen() {
        return left_out("rustc has consumed the body to compute a constant");
    }

    let Desk { scout, custody, theirs } = desk;
    if let Err(why) = scout.receive(tcx, def, (&thir.borrow(), value)) {
        return Outcome::LeftOut(why);
    }
    // If there is a bug, the other one finds it too, and it is reported then.
    let _ = scout.work(def);
    let origins = match custody.receive(tcx, def, (&thir.borrow(), value)) {
        Ok(origins) => origins,
        Err(why) => return Outcome::LeftOut(why),
    };
    let rustc = || {
        let (verdict, check) = cpu(|| tcx.ensure_result().check_match(def));
        let (mir, build) = cpu(|| tcx.mir_built(def));
        (verdict.is_err(), mir, check, build)
    };
    // If rustc has to answer a question about a type, whoever goes first fills a cache for the other one.
    static IS_FIRST: OnceLock<bool> = OnceLock::new();
    let is_first = *IS_FIRST.get_or_init(|| std::env::var_os("FRC_IGOR_BUILT_FIRST").is_some());
    let before = (!is_first).then(rustc);
    let done = custody.work(def);
    let (is_rejected, mir, check, build) = before.unwrap_or_else(rustc);
    let Done { found, result: built, times: [checking, building], asked } = match done {
        Ok(done) => done,
        Err(why) => return Outcome::Different(why, tcx.def_path_str(def)),
    };
    let mut fastest = [lower, check, build, checking, building];
    let first = fastest;
    let tree = &custody.tree;

    for &finding in &found {
        let _ = writeln!(findings, "0\tfound: {}", patterns::describe(tcx, finding, &origins, tree));
    }
    let expected = patterns::theirs(tcx, def, (&thir.borrow(), value), &origins);
    let comparable: Vec<_> = found.iter().copied().filter(patterns::is_comparable).collect();
    // For a conflict or a wrong `!`, `check_match` prints an error and still returns `Ok`.
    let is_told = |finding: &Finding| finding.is_error() && !matches!(finding, Finding::NotNever(_));
    if comparable != expected || comparable.iter().any(is_told) != is_rejected {
        let all = |all: &[Finding]| {
            let all = all.iter().map(|&finding| patterns::describe(tcx, finding, &origins, tree));
            all.collect::<Vec<_>>().join(", ")
        };
        let verdict = if is_rejected { "rejects" } else { "accepts" };
        let example =
            format!("{}: ours [{}] | rustc {verdict} it [{}]", tcx.def_path_str(def), all(&comparable), all(&expected));
        return Outcome::Different("what is wrong with patterns".into(), example);
    }
    total.checked += 1;
    total.rejected += u64::from(is_rejected);
    if mir.is_stolen() {
        return left_out("rustc has consumed the body to compute a constant");
    }
    // rustc reads the value of such a constant from its body and does nothing else with that. It would only flatter us.
    let is_timed = is_timed && !tcx.is_trivial_const(def);
    let mir = mir.borrow();
    if mir.tainted_by_errors.is_some() || mir.should_skip() {
        return left_out("a body that rustc does not check either");
    }
    if let Err(why) = built {
        return Outcome::Different(why, tcx.def_path_str(def));
    }
    let original = &ORIGINAL.get().expect("the queries are installed").queries;
    for _ in 0..ROUNDS {
        let lower = cpu(|| (original.thir_body)(tcx, def)).1;
        let check = cpu(|| (original.check_match)(tcx, def)).1;
        let build = cpu(|| (original.mir_built)(tcx, def)).1;
        let [checking, building] = custody.work(def).expect("it worked before").times;
        let again = [lower, check, build, checking, building];
        fastest = std::array::from_fn(|n| fastest[n].min(again[n]));
    }

    if let Err(why) = theirs::read(tcx, &mir, &mut custody.table, theirs) {
        return Outcome::LeftOut(why);
    }
    if let Some(wrong) = custody.wrong {
        spoil(&mut custody.built, wrong);
    }
    let compared = walk::compare(&custody.table, &custody.built, theirs);
    if let Err(walk::Difference { what, at, sides: [our, their] }) = compared {
        let place = at.map_or(mir.span, |(block, n)| {
            let data = &mir.basic_blocks[mir::BasicBlock::from_usize(block)];
            data.statements.get(n).map_or(data.terminator.source_info.span, |statement| statement.source_info.span)
        });
        let place = tcx.sess.source_map().span_to_diagnostic_string(place);
        let name = tcx.def_path_str(def);
        return Outcome::Different(what.into(), format!("{name} at {place}: ours {our} | rustc's {their}"));
    }
    total.bodies += 1;
    total.actions += theirs.body.actions.len() as u64;
    total.blocks += theirs.body.blocks.len() as u64;
    total.variables += theirs.body.locals.len() as u64;
    if is_timed {
        total.timed += 1;
        total.first = std::array::from_fn(|n| total.first[n] + first[n]);
        total.fastest = std::array::from_fn(|n| total.fastest[n] + fastest[n]);
        for (total, Asked { cortex, rustc }) in total.asked.iter_mut().zip(asked) {
            total.cortex += cortex;
            for (why, [questions, nanoseconds]) in rustc {
                let total = total.rustc.entry(why).or_default();
                total[0] += questions;
                total[1] += nanoseconds;
            }
        }
        drop(mir);
        total.promoted += cpu(|| tcx.mir_promoted(def)).1;
    }
    Outcome::Same
}

fn spoil(built: &mut Built, wrong: Wrong) {
    let body = &mut built.body;
    match wrong {
        Wrong::Drop => {
            let is_drop = |action: &Action| matches!(action, Action::Drop { .. });
            let Some(point) = body.actions.iter().position(is_drop) else { return };
            body.actions[point] = Action::Nothing;
            built.notes[point] = 1;
            let block = body.blocks.iter_mut().find(|block| block.points.end as usize == point + 1);
            let successors = &mut block.expect("a drop ends its block").successors;
            successors.end = successors.start + 1;
        }
        Wrong::Edge => {
            let all = &mut body.successors;
            let mut branches =
                body.blocks.iter().map(|block| block.successors.start as usize..block.successors.end as usize);
            if let Some(successors) =
                branches.rfind(|range| range.len() > 1 && all[range.start] != all[range.start + 1])
            {
                all.swap(successors.start, successors.start + 1);
            }
        }
        Wrong::Move => {
            let moved = body.actions.iter_mut().rev().find_map(|action| match action {
                Action::Assign(_, Value::Use(operand @ Operand::Move(_))) => Some(operand),
                _ => None,
            });
            if let Some(operand) = moved
                && let Operand::Move(place) = *operand
            {
                *operand = Operand::Copy(place);
            }
        }
        Wrong::Mut => {
            let variable = body.locals.last_mut().expect("there is one for the result");
            variable.is_mutable = !variable.is_mutable;
        }
        // These have been wrong before the body was built.
        Wrong::Arm | Wrong::Guard | Wrong::Clauses => {}
    }
}
