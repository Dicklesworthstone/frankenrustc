//! Custody and rustc build the same bodies, and the results are compared (plan §26.3, spike K10).
//!
//! Custody starts from rustc's THIR here, which [`convert`] brings into the form that Custody expects of a type checker.
//! That is on no clock. What rustc spends is reported by query: `thir_body` lowers patterns and applies what the type
//! checker found, `check_match` checks that patterns are exhaustive, and `mir_built` builds the body, removes what cannot
//! be reached and runs seven lints that Custody does not have. `mir_promoted` comes after that and gives constants that a
//! body borrows a body of their own, as Custody does. rustc first checks what constants may do, and which calls may
//! unwind out of foreign functions. Custody only does a small part of that: it finds out what the value of a constant has
//! in it, on its clock. The time of rustc's checks is reported separately. `mir_promoted` consumes the body, so there is
//! only one round of it.
//!
//! Custody asks Cortex what types are like, and Custody's clock covers the answers. The facts about items behind them are
//! loaded before that, by questions about all types in the crate, because a compiler has them after type checking, as rustc
//! does. The time for this is reported too. It includes rustc's queries, which supply the facts here. If Cortex has no
//! answer, rustc gives it, and the reason is reported.
//!
//! In its first round rustc also computes the values of constants in patterns, and loads facts about items that nobody had
//! asked for. Custody gets both for nothing, so what they cost is reported as well, to be taken off rustc's time.
//!
//! Two bodies count as the same if every block, action, variable, constant and written type is, except for the numbers of
//! blocks and variables. Not compared: places in the source, names for the debugger, whether the program or the compiler
//! asked for a coercion or a call, and `Nop`. After constants have moved out, variables that nothing uses do not count
//! either, because rustc has taken out some of them. What both sides find wrong with the patterns has to be the same too,
//! see [`patterns`].

mod convert;
mod patterns;
pub mod table;
mod theirs;
mod walk;

use std::cell::{Cell, RefCell};
use std::fmt::Write;
use std::panic::AssertUnwindSafe;
use std::sync::{Mutex, OnceLock, PoisonError};

use frc_custody::body::{Action, Operand, Value};
use frc_custody::build::Room;
use frc_custody::build::flaws::{self, Flaw};
use frc_custody::build::graph::Built;
use frc_custody::build::promote;
use frc_custody::build::tree::{Kind, Tree};
use frc_custody::patterns::{Finding, Patterns, Rules};
use rustc_data_structures::fx::{FxHashSet, FxIndexMap};
use rustc_hir::def::DefKind;
use rustc_hir::def_id::LocalDefId;
use rustc_middle::mir;
use rustc_middle::thir::{ExprId, Thir};
use rustc_middle::ty::TyCtxt;
use rustc_middle::util::Providers;

use crate::clock::{Class, Spent, calibrate, measure, with_share};
use convert::Origins;
use table::constants::{constants_in_order, is_constant, is_in_a_type, purpose};
use table::{Asked, Facts, Table};
use walk::Unused;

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

/// Notes when rustc builds a body, and what it spends on the values of constants. [`crate::clock`] has to be installed.
pub fn install(providers: &mut Providers) {
    ORIGINAL.get_or_init(|| *providers);
    let queries = &mut providers.queries;
    queries.thir_body = |tcx, def| (begin(def).queries.thir_body)(tcx, def);
    queries.mir_built = |tcx, def| (begin(def).queries.mir_built)(tcx, def);
    queries.eval_to_allocation_raw =
        |tcx, key| evaluate(|original| (original.queries.eval_to_allocation_raw)(tcx, key));
    queries.eval_to_const_value_raw =
        |tcx, key| evaluate(|original| (original.queries.eval_to_const_value_raw)(tcx, key));
    queries.eval_to_valtree = |tcx, key| evaluate(|original| (original.queries.eval_to_valtree)(tcx, key));
}

/// Computes the value of a constant.
fn evaluate<T>(act: impl FnOnce(&'static Providers) -> T) -> T {
    let original = ORIGINAL.get().expect("set together with this function");
    if IS_CONSTANT.replace(true) {
        return act(original);
    }
    let (value, spent) = measure(|| act(original));
    IS_CONSTANT.set(false);
    CONSTANTS.set(CONSTANTS.get() + spent.iter().sum::<u64>() - facts(&spent));
    value
}

/// Nanoseconds in queries about items of this crate and others, such as what type a field has.
fn facts(spent: &Spent) -> u64 {
    let all = [Class::Signatures, Class::Consequences, Class::Coherence, Class::Metadata];
    all.iter().map(|&class| spent[class as usize]).sum()
}

thread_local! {
    static IS_CONSTANT: Cell<bool> = const { Cell::new(false) };
    /// Nanoseconds that went into constants, without [`facts`].
    static CONSTANTS: Cell<u64> = const { Cell::new(0) };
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

/// The same for a query of rustc. The last two numbers say how much of that went into constants and into facts about items.
/// Custody finds the values of constants in the bodies that it gets, and the facts are loaded before its clock starts.
fn cpu_of_rustc<T>(query: impl FnOnce() -> T) -> (T, u64, [u64; 2]) {
    let constants = CONSTANTS.get();
    let ((result, spent), time, share) = with_share(|| measure(query));
    let aside = [CONSTANTS.get() - constants, facts(&spent)];
    let time = ((time as f64 * share) as u64).saturating_sub(COST.get());
    (result, time, aside.map(|part| (part as f64 * share) as u64))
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
    /// The nanoseconds of rustc's first round that went into constants and into facts about items.
    aside: [u64; 2],
    /// How many bodies were compared again after constants had moved out, and how many constants these were.
    promoted: [u64; 2],
    /// Nanoseconds for that: rustc's two checks before it, `mir_promoted`, how much of both went into constants and into
    /// facts about items, and Custody's first and fastest round.
    promoting: [u64; 6],
    /// Who answered questions about types in Custody's first round, for patterns, for the body and for its constants.
    asked: [Asked; 3],
}

enum Outcome {
    Same,
    /// The body is the same, but what happens to its constants was not compared, for this reason.
    NotPromoted(&'static str),
    LeftOut(String),
    Different(String, String),
}

/// Why there is no body for the borrow checker.
pub enum Missing {
    LeftOut(String),
    /// A bug in Custody.
    Bug(String),
}

/// Custody, with memory that every body uses.
pub struct Custody<'tcx> {
    table: Table<'tcx>,
    patterns: Patterns,
    rules: Rules,
    room: Room,
    judge: flaws::Room,
    promoter: promote::Room,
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
    /// Places where the same type is written share an entry in [`Built::written`].
    Written,
    /// Custody does not see the last arm of each `match` as it checks patterns.
    Arm,
    /// Custody does not see guards as it checks patterns.
    Guard,
    /// Cortex does not hear of the clauses of a body.
    Clauses,
    /// Custody does not see that a value can change behind a shared reference as it moves constants out of a body.
    Cell,
}

fn wrong(tcx: TyCtxt<'_>) -> Option<Wrong> {
    let name = std::env::var("FRC_IGOR_WRONG_BODIES").ok()?;
    let all = [
        ("drop", Wrong::Drop),
        ("edge", Wrong::Edge),
        ("move", Wrong::Move),
        ("mut", Wrong::Mut),
        ("written", Wrong::Written),
        ("arm", Wrong::Arm),
        ("guard", Wrong::Guard),
        ("clauses", Wrong::Clauses),
        ("cell", Wrong::Cell),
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
    calibrate();
    COST.set((0..1000).map(|_| cpu(|| ()).1).min().unwrap_or(0));
    let facts = Facts::new(tcx);
    let loading = load(tcx, facts);
    let (mut custody, mut theirs) = (Custody::new(tcx, facts, wrong(tcx)), Built::default());
    let mut reasons: FxIndexMap<String, Vec<String>> = FxIndexMap::default();
    let mut total = Sum::default();
    let mut findings = String::new();
    let mut bodies = 0_u64;
    // Functions ask what the values of constants have in them.
    let constants = constants_in_order(tcx);
    let others = tcx.hir_body_owners().filter(|def| !constants.contains(def));
    for def in constants.iter().copied().chain(others) {
        // rustc crashes if it is asked for the body of an intrinsic that has none that means anything.
        if tcx.is_intrinsic_that_must_be_overridden(def) {
            continue;
        }
        bodies += 1;
        let (reason, example) = match body(tcx, def, &mut custody, &mut theirs, &mut total, &mut findings) {
            Outcome::Same => continue,
            Outcome::NotPromoted(why) => (format!("not promoted: {why}"), tcx.def_path_str(def)),
            Outcome::LeftOut(why) => (format!("left out: {why}"), tcx.def_path_str(def)),
            Outcome::Different(what, example) => (format!("different: {what}"), example),
        };
        reasons.entry(reason).or_default().push(example);
    }
    let Sum { checked, rejected, bodies: same, actions, blocks, variables, .. } = total;
    let Sum { timed, first, fastest, aside, promoted, promoting, asked, .. } = total;
    let mut out = format!("{crate_name}\t{bodies} bodies\t{same} the same\t{actions} actions\t{blocks} blocks");
    let _ = write!(out, "\t{variables} variables\t{timed} timed\t{} types", custody.table.len());
    let _ = write!(out, "\t{checked} checked\t{rejected} rejected");
    let _ = write!(out, "\t{} again\t{} promoted", promoted[0], promoted[1]);
    for time in first.into_iter().chain(fastest).chain(aside).chain(promoting).chain([loading]) {
        let _ = write!(out, "\t{time}");
    }
    let mut to_rustc = String::new();
    for (what, Asked { cortex, rustc }) in ["patterns", "bodies", "constants"].into_iter().zip(asked) {
        let sum = |n: usize| rustc.values().map(|numbers| numbers[n]).sum::<u64>();
        let _ = write!(out, "\t{cortex} for {what} by Cortex\t{} for {what} by rustc\t{}", sum(0), sum(1));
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

/// Loads the facts that Cortex needs for any type in the crate. The result is how many nanoseconds that took. The answers
/// themselves are forgotten.
fn load<'tcx>(tcx: TyCtxt<'tcx>, facts: Facts<'tcx>) -> u64 {
    let mut table = Table::new(tcx, facts, false);
    let mut time = 0;
    for def in tcx.hir_body_owners() {
        // Closures belong to the item around them.
        let is_root = tcx.typeck_root_def_id(def.to_def_id()) == def.to_def_id();
        if !is_root || is_in_a_type(tcx, def) || tcx.typeck(def).tainted_by_errors.is_some() {
            continue;
        }
        let types = table.receive(def);
        time += cpu(|| table.load(def, &types)).1;
    }
    time
}

impl<'tcx> Custody<'tcx> {
    fn new(tcx: TyCtxt<'tcx>, facts: Facts<'tcx>, wrong: Option<Wrong>) -> Self {
        let mut table = Table::new(tcx, facts, matches!(wrong, Some(Wrong::Clauses)));
        table.sees_no_cells = matches!(wrong, Some(Wrong::Cell));
        Custody {
            table,
            patterns: Patterns::default(),
            rules: Rules {
                ignores_empty: tcx.features().exhaustive_patterns(),
                limit: tcx.pattern_complexity_limit().0,
            },
            room: Room::default(),
            judge: flaws::Room::default(),
            promoter: promote::Room::default(),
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
        let (result, building) = cpu(|| catch(|| self.room.build(&self.tree, &mut self.table, &mut self.built)));
        if result.is_err() {
            self.room = Room::default();
        }
        Ok(Done { found, result, times: [checking, building], asked: [asked, self.table.take_asked()] })
    }

    /// Moves constants out of the body that [`Custody::work`] has built. For a constant, the first part of the result says
    /// whether its value may need a drop, and whether it may have a cell in it.
    fn promote(&mut self, tcx: TyCtxt<'tcx>, def: LocalDefId) -> (Result<Option<[bool; 2]>, String>, u64, Asked) {
        let (is_constant, purpose) = (is_constant(tcx, def), purpose(tcx, def));
        let mut flaws = None;
        let (result, time) = cpu(|| {
            catch(|| {
                if is_constant {
                    let mut has = |flaw| self.judge.result_has(&self.built, flaw, &mut self.table);
                    let found = [has(Flaw::Drop), has(Flaw::Cell)];
                    self.table.learn(def, found);
                    flaws = Some(found);
                }
                self.promoter.promote(&mut self.built, purpose, &mut self.table);
            })
        });
        if result.is_err() {
            (self.judge, self.promoter) = Default::default();
        }
        (result.map(|()| flaws), time, self.table.take_asked())
    }

    /// For [`Custody::finished`], where nothing is on a clock.
    pub fn for_borrows(tcx: TyCtxt<'tcx>) -> Self {
        watch_panics();
        Custody::new(tcx, Facts::new(tcx), wrong(tcx))
    }

    /// Knows what the numbers in the bodies stand for.
    pub fn table(&self) -> &Table<'tcx> {
        &self.table
    }

    /// Builds a body and moves constants out of it. This has to happen before rustc builds the same body.
    pub fn finished(&mut self, tcx: TyCtxt<'tcx>, def: LocalDefId) -> Result<Built, Missing> {
        let left_out = |why: &str| Err(Missing::LeftOut(why.to_owned()));
        if let Some(why) = why_not(tcx, def) {
            return left_out(why);
        }
        if tcx.is_intrinsic_that_must_be_overridden(def) {
            return left_out("an intrinsic without a body that means anything");
        }
        let Ok((thir, value)) = tcx.thir_body(def) else { return left_out("a body with errors in it") };
        if thir.is_stolen() {
            return left_out("rustc has already consumed the body");
        }
        self.receive(tcx, def, (&thir.borrow(), value)).map_err(Missing::LeftOut)?;
        self.work(def).and_then(|done| done.result).map_err(Missing::Bug)?;
        if let Some(wrong) = self.wrong {
            spoil(&mut self.built, wrong);
        }
        self.promote(tcx, def).0.map_err(Missing::Bug)?;
        Ok(std::mem::take(&mut self.built))
    }

    /// Where each action of a body that [`Custody::finished`] has made is in rustc's. An error says how they differ.
    pub fn places(
        &mut self,
        tcx: TyCtxt<'tcx>,
        def: LocalDefId,
        ours: &Built,
    ) -> Result<Vec<mir::Location>, (String, String)> {
        let (mir, promoted) = tcx.mir_promoted(def);
        let (mir, promoted) = (mir.borrow(), promoted.borrow());
        let mut theirs = Built::default();
        let known = theirs::read_promoted(tcx, (&mir, &promoted), &mut self.table, &mut theirs);
        let known = known.map_err(|why| (why, tcx.def_path_str(def)))?;
        let pairs = walk::compare(&self.table, ours, &theirs, Unused::DoNotCount);
        let pairs = pairs.map_err(|difference| (difference.what.to_owned(), show(tcx, def, &mir, difference)))?;
        let mut places = vec![mir::Location::START; ours.body.actions.len()];
        for (our, their) in pairs {
            let points = |built: &Built, block: u32| built.body.blocks[block as usize].points.clone();
            for (our, their) in points(ours, our).zip(points(&theirs, their)) {
                places[our as usize] = known[their as usize];
            }
        }
        Ok(places)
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

/// Why rustc cannot be asked for a body.
fn why_not(tcx: TyCtxt<'_>, def: LocalDefId) -> Option<&'static str> {
    if is_in_a_type(tcx, def) {
        return Some("a constant inside of a type");
    }
    if matches!(tcx.def_kind(def), DefKind::Const | DefKind::AssocConst) && tcx.const_of_item(def).is_some() {
        return Some("a constant that rustc keeps as a part of the type system");
    }
    tcx.typeck(def).tainted_by_errors.map(|_| "a body with errors in it")
}

fn body<'tcx>(
    tcx: TyCtxt<'tcx>,
    def: LocalDefId,
    custody: &mut Custody<'tcx>,
    theirs: &mut Built,
    total: &mut Sum,
    findings: &mut String,
) -> Outcome {
    let left_out = |why: &str| Outcome::LeftOut(why.to_owned());
    if let Some(why) = why_not(tcx, def) {
        return left_out(why);
    }
    let is_timed = !has_begun(def);
    let (thir, lower, aside) = cpu_of_rustc(|| tcx.thir_body(def));
    let Ok((thir, value)) = thir else { return left_out("a body with errors in it") };
    if thir.is_stolen() {
        return left_out("rustc has already consumed the body");
    }

    let origins = match custody.receive(tcx, def, (&thir.borrow(), value)) {
        Ok(origins) => origins,
        Err(why) => return Outcome::LeftOut(why),
    };
    let rustc = || {
        let (verdict, check, for_check) = cpu_of_rustc(|| tcx.ensure_result().check_match(def));
        let (mir, build, for_build) = cpu_of_rustc(|| tcx.mir_built(def));
        let aside = std::array::from_fn(|n| aside[n] + for_check[n] + for_build[n]);
        (verdict.is_err(), mir, check, build, aside)
    };
    // If rustc has to answer a question about a type, whoever goes first fills a cache for the other one.
    let before = (!is_first()).then(rustc);
    let done = custody.work(def);
    let (is_rejected, mir, check, build, aside): (_, _, _, _, [u64; 2]) = before.unwrap_or_else(rustc);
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
        return left_out("rustc has already consumed the body");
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
    if let Err(difference) = walk::compare(&custody.table, &custody.built, theirs, Unused::Count) {
        return Outcome::Different(difference.what.into(), show(tcx, def, &mir, difference));
    }
    total.bodies += 1;
    total.actions += theirs.body.actions.len() as u64;
    total.blocks += theirs.body.blocks.len() as u64;
    total.variables += theirs.body.locals.len() as u64;
    if is_timed {
        total.timed += 1;
        total.first = std::array::from_fn(|n| total.first[n] + first[n]);
        total.fastest = std::array::from_fn(|n| total.fastest[n] + fastest[n]);
        total.aside = std::array::from_fn(|n| total.aside[n] + aside[n]);
        total.asked.iter_mut().zip(asked).for_each(|(total, asked)| total.add(asked));
    }
    drop(mir);
    constants(tcx, def, custody, theirs, total, is_timed)
}

/// Whether Custody works before rustc. If rustc has to answer a question about a type, whoever goes first fills a cache for
/// the other one.
fn is_first() -> bool {
    static IS_FIRST: OnceLock<bool> = OnceLock::new();
    *IS_FIRST.get_or_init(|| std::env::var_os("FRC_IGOR_BUILT_FIRST").is_some())
}

fn show(tcx: TyCtxt<'_>, def: LocalDefId, mir: &mir::Body<'_>, difference: walk::Difference) -> String {
    let walk::Difference { at, sides: [our, their], .. } = difference;
    let place = at.map_or(mir.span, |(block, n)| {
        let data = &mir.basic_blocks[mir::BasicBlock::from_usize(block)];
        data.statements.get(n).map_or(data.terminator.source_info.span, |statement| statement.source_info.span)
    });
    let place = tcx.sess.source_map().span_to_diagnostic_string(place);
    format!("{} at {place}: ours {our} | rustc's {their}", tcx.def_path_str(def))
}

/// Compares what both sides move out of the body that Custody has built last.
fn constants<'tcx>(
    tcx: TyCtxt<'tcx>,
    def: LocalDefId,
    custody: &mut Custody<'tcx>,
    theirs: &mut Built,
    total: &mut Sum,
    is_timed: bool,
) -> Outcome {
    // Custody says what the value of a constant has in it, and rustc does too.
    let compare = |found: Option<[bool; 2]>| {
        let found = found?;
        let theirs = tcx.mir_const_qualif(def);
        let expected = [theirs.needs_drop, theirs.has_mut_interior];
        (theirs.tainted_by_errors.is_none() && found != expected).then(|| {
            let show = |[drop, cell]: [bool; 2]| format!("may need a drop: {drop}, may have a cell: {cell}");
            let example = format!("{}: ours {} | rustc's {}", tcx.def_path_str(def), show(found), show(expected));
            Outcome::Different("what the value of a constant has in it".into(), example)
        })
    };
    if tcx.is_trivial_const(def) {
        return match custody.promote(tcx, def).0 {
            Ok(found) => {
                compare(found).unwrap_or(Outcome::NotPromoted("rustc reads the value of the constant from its body"))
            }
            Err(why) => Outcome::Different(why, tcx.def_path_str(def)),
        };
    }
    let rustc = || {
        let ((), checks, for_checks) = cpu_of_rustc(|| {
            if tcx.hir_body_const_context(def).is_some() {
                tcx.ensure_done().mir_const_qualif(def);
            }
            tcx.ensure_done().has_ffi_unwind_calls(def);
        });
        let (bodies, moving, for_moving) = cpu_of_rustc(|| tcx.mir_promoted(def));
        (bodies, [checks, moving, for_checks[0] + for_moving[0], for_checks[1] + for_moving[1]])
    };
    let before = (!is_first()).then(rustc);
    let (result, first, asked) = custody.promote(tcx, def);
    let ((mir, promoted), [checks, moving, values, facts]) = before.unwrap_or_else(rustc);
    match result {
        Ok(found) => {
            if let Some(difference) = compare(found) {
                return difference;
            }
        }
        Err(why) => return Outcome::Different(why, tcx.def_path_str(def)),
    }
    let mut fastest = first;
    for _ in 0..ROUNDS {
        if let Err(why) = custody.work(def) {
            return Outcome::Different(why, tcx.def_path_str(def));
        }
        fastest = fastest.min(custody.promote(tcx, def).1);
    }
    if mir.is_stolen() || promoted.is_stolen() {
        return Outcome::NotPromoted("rustc has already consumed the body");
    }
    let (mir, promoted) = (mir.borrow(), promoted.borrow());
    if let Err(why) = theirs::read_promoted(tcx, (&mir, &promoted), &mut custody.table, theirs) {
        return Outcome::Different(format!("after constants have moved out: {why}"), tcx.def_path_str(def));
    }
    if let Err(difference) = walk::compare(&custody.table, &custody.built, theirs, Unused::DoNotCount) {
        let what = format!("after constants have moved out: {}", difference.what);
        return Outcome::Different(what, show(tcx, def, &mir, difference));
    }
    total.promoted[0] += 1;
    total.promoted[1] += promoted.len() as u64;
    if is_timed {
        let times = [checks, moving, values, facts, first, fastest];
        total.promoting = std::array::from_fn(|n| total.promoting[n] + times[n]);
        total.asked[2].add(asked);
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
        Wrong::Written => {
            let written = &built.written;
            for ascription in &mut body.ascriptions {
                let ty = written[ascription.written as usize];
                ascription.written = written.iter().position(|&other| other == ty).expect("it is in there") as u32;
            }
        }
        // These have been wrong before the body was built.
        Wrong::Arm | Wrong::Guard | Wrong::Clauses => {}
        // This gets wrong later.
        Wrong::Cell => {}
    }
}
