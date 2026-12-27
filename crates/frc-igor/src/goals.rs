//! Records the trait goals of type checking with rustc's answers, and tries the fast table of plan §11.13 on them.
//!
//! rustc calls [`inspect`] after each evaluation of a root goal. Two kinds of goals do not pass here: the last check of a
//! method candidate, and the normalization of an associated type outside of a pending goal. Goals that rustc's own fast
//! path answers are seen only with `-Zdisable-fast-paths`.
//!
//! The goal is recorded as it is after its evaluation. Inference variables that this evaluation resolved are resolved in
//! the record as well.

use std::cell::Cell;
use std::fmt::Write;
use std::hash::{Hash, Hasher};
use std::hint::black_box;
use std::sync::{Mutex, PoisonError};
use std::time::Instant;

use rustc_data_structures::fx::{FxHashMap, FxHasher};
use rustc_hir::def_id::{LOCAL_CRATE, LocalDefId};
use rustc_infer::infer::InferCtxt;
use rustc_infer::traits::{PredicateObligation, ScrubbedTraitError, TraitEngine};
use rustc_middle::traits::query::NoSolution;
use rustc_middle::traits::solve::Certainty;
use rustc_middle::ty::print::{with_no_trimmed_paths, with_resolve_crate_name};
use rustc_middle::ty::{self, TyCtxt, TypeVisitableExt};
use rustc_trait_selection::solve::FulfillmentCtxt;
use rustc_type_ir::search_graph::Cx;

use crate::table::{Answer, Table};

static GOALS: Mutex<Option<Goals>> = Mutex::new(None);

thread_local! {
    /// The measurements evaluate goals too, and those are not goals of the program.
    static MEASURING: Cell<bool> = const { Cell::new(false) };
}

#[derive(Default)]
struct Goals {
    rows: FxHashMap<Key, Row>,
    environments: FxHashMap<LocalDefId, u64>,
    bodies: u32,
    lines: usize,
    /// Nanoseconds for all bodies, see [`check_again`].
    again: Option<[u64; 2]>,
}

#[derive(PartialEq, Eq, Hash)]
struct Key {
    goal: String,
    /// Of the `where` clauses in scope, if the goal has type parameters.
    environment: u64,
    rustc: &'static str,
}

struct Row {
    kind: &'static str,
    subject: String,
    count: u64,
    shape: &'static str,
    table: &'static str,
    rule: &'static str,
    /// Nanoseconds, the shortest of all measurements of this goal.
    empty_cache: u64,
    full_cache: u64,
    lookup: u64,
}

pub fn typeck_root(tcx: TyCtxt<'_>, def: LocalDefId) -> &ty::TypeckResults<'_> {
    let mut goals = GOALS.lock().unwrap_or_else(PoisonError::into_inner);
    let of_crate = goals.get_or_insert_default();
    of_crate.bodies += 1;
    if of_crate.lines == 0 {
        let files = tcx.sess.source_map().files();
        of_crate.lines = files.iter().filter(|file| file.cnum == LOCAL_CRATE).map(|file| file.count_lines()).sum();
    }
    drop(goals);
    rustc_hir_typeck::inspect_typeck(tcx, def, inspect)
}

/// Checks the types of all bodies again: starting with an empty cache of the solver, then with the one this left behind.
/// The difference is what first evaluations cost, including those that [`inspect`] is not told about.
pub fn check_again(tcx: TyCtxt<'_>) {
    let bodies: Vec<_> = tcx.hir_body_owners().filter(|&def| !tcx.is_typeck_child(def.to_def_id())).collect();
    let mut shortest = vec![[u64::MAX; 2]; bodies.len()];
    for _ in 0..3 {
        tcx.with_global_cache(std::mem::take);
        for pass in 0..2 {
            for (def, shortest) in bodies.iter().zip(&mut shortest) {
                let start = Instant::now();
                black_box(rustc_hir_typeck::inspect_typeck(tcx, *def, |_, _, _| {}));
                shortest[pass] = shortest[pass].min(start.elapsed().as_nanos() as u64);
            }
        }
    }
    let mut goals = GOALS.lock().unwrap_or_else(PoisonError::into_inner);
    goals.get_or_insert_default().again = Some([0, 1].map(|pass| shortest.iter().map(|body| body[pass]).sum()));
}

fn inspect<'tcx>(
    infcx: &InferCtxt<'tcx>,
    obligation: &PredicateObligation<'tcx>,
    result: Result<Certainty, NoSolution>,
) {
    if MEASURING.get() {
        return;
    }
    let tcx = infcx.tcx;
    let rustc = match result {
        Ok(Certainty::Yes) => "yes",
        Ok(Certainty::Maybe(_)) => "maybe",
        Err(NoSolution) => "no",
    };
    let predicate = infcx.deeply_resolve_ignoring_regions(obligation.predicate);
    let (kind, asked) = classify(tcx, predicate);
    let (answer, lookup) = match asked {
        Some(asked) => {
            let ask = || Table::new(tcx, obligation.param_env).answer(black_box(asked), 0);
            let start = Instant::now();
            let answer = ask();
            let mut lookup = start.elapsed().as_nanos() as u64;
            if lookup < 2_000 {
                // Too short for the clock.
                let start = Instant::now();
                for _ in 0..16 {
                    black_box(ask());
                }
                lookup = start.elapsed().as_nanos() as u64 / 16;
            }
            (answer, lookup)
        }
        None => (Answer::Pass, 0),
    };
    let (table, rule) = match answer {
        Answer::Yes(rule) => ("yes", rule),
        Answer::No(rule) => ("no", rule),
        Answer::Pass => ("pass", "-"),
    };
    let shape = if predicate.has_non_region_infer() {
        "open"
    } else if predicate.has_param() {
        "generic"
    } else {
        "ground"
    };
    MEASURING.set(true);
    // As in rustc's own loop over pending goals: registering the goal and undoing its effects do not count.
    let solve = || {
        infcx.probe(|_| {
            let mut pending = FulfillmentCtxt::<ScrubbedTraitError<'tcx>>::new(infcx);
            pending.register_predicate_obligation(infcx, obligation.clone());
            let start = Instant::now();
            let _ = black_box(pending.try_evaluate_obligations(infcx));
            start.elapsed().as_nanos() as u64
        })
    };
    let known = tcx.with_global_cache(std::mem::take);
    let empty_cache = solve();
    tcx.with_global_cache(|cache| *cache = known);
    let full_cache = solve().min(solve());
    MEASURING.set(false);

    let goal = with_no_trimmed_paths!(with_resolve_crate_name!(predicate.to_string()));
    let subject = match asked {
        Some(asked) => with_no_trimmed_paths!(with_resolve_crate_name!(tcx.def_path_str(asked.def_id))),
        None => "-".into(),
    };
    let mut goals = GOALS.lock().unwrap_or_else(PoisonError::into_inner);
    let goals = goals.get_or_insert_default();
    let environment = if predicate.has_param() {
        *goals.environments.entry(obligation.cause.body_def_id).or_insert_with(|| {
            let mut hasher = FxHasher::default();
            format!("{:?}", obligation.param_env).hash(&mut hasher);
            hasher.finish()
        })
    } else {
        0
    };
    let row = goals.rows.entry(Key { goal, environment, rustc }).or_insert_with(|| Row {
        kind,
        subject,
        count: 0,
        shape,
        table,
        rule,
        empty_cache,
        full_cache,
        lookup,
    });
    row.count += 1;
    row.empty_cache = row.empty_cache.min(empty_cache);
    row.full_cache = row.full_cache.min(full_cache);
    row.lookup = row.lookup.min(lookup);
}

/// The kind of the goal, and for goals about a trait the question the table is asked.
fn classify<'tcx>(tcx: TyCtxt<'tcx>, predicate: ty::Predicate<'tcx>) -> (&'static str, Option<ty::TraitRef<'tcx>>) {
    use ty::{ClauseKind, PredicateKind};
    let unbound = |asked: ty::TraitRef<'tcx>| (!asked.has_escaping_bound_vars()).then_some(asked);
    match predicate.kind().skip_binder() {
        PredicateKind::Clause(ClauseKind::Trait(clause)) if clause.polarity == ty::ClausePolarity::Positive => {
            ("trait", unbound(clause.trait_ref))
        }
        PredicateKind::Clause(ClauseKind::Trait(_)) => ("negative trait", None),
        PredicateKind::Clause(ClauseKind::Projection(clause)) => match clause.projection_term.kind {
            ty::AliasTermKind::ProjectionTy { .. } | ty::AliasTermKind::ProjectionConst { .. } => {
                ("projection", unbound(clause.projection_term.trait_ref(tcx)))
            }
            // Opaque types, and aliases that belong to no trait.
            _ => ("other alias", None),
        },
        PredicateKind::Clause(ClauseKind::WellFormed(_)) => ("well-formed", None),
        PredicateKind::Clause(ClauseKind::RegionOutlives(_) | ClauseKind::TypeOutlives(_)) => ("outlives", None),
        PredicateKind::Clause(ClauseKind::ConstArgHasType(..)) => ("type of a constant", None),
        PredicateKind::Clause(ClauseKind::ConstEvaluatable(_)) => ("constant", None),
        PredicateKind::Clause(ClauseKind::HostEffect(_)) => ("const trait", None),
        PredicateKind::Clause(_) => ("other clause", None),
        PredicateKind::Subtype(_) => ("subtype", None),
        PredicateKind::Coerce(_) => ("coerce", None),
        PredicateKind::DynCompatible(_) => ("dyn compatible", None),
        PredicateKind::ConstEquate(..) => ("equal constants", None),
        _ => ("other", None),
    }
}

/// One line for the crate, with the times of [`check_again`], then one per distinct goal. Columns are separated by tabs.
pub fn text(crate_name: &str) -> String {
    let goals = GOALS.lock().unwrap_or_else(PoisonError::into_inner).take().unwrap_or_default();
    let [empty, full] = goals.again.unwrap_or_default();
    let mut out = format!("{crate_name}\t{} lines\t{} bodies\t{empty}\t{full}\n", goals.lines, goals.bodies);
    let mut rows: Vec<_> = goals.rows.into_iter().collect();
    rows.sort_by(|(a, _), (b, _)| (&a.goal, a.environment, a.rustc).cmp(&(&b.goal, b.environment, b.rustc)));
    for (key, row) in rows {
        let Row { kind, subject, count, shape, table, rule, empty_cache, full_cache, lookup } = row;
        let Key { goal, environment, rustc } = key;
        let goal = goal.replace(['\t', '\n'], " ");
        let _ = writeln!(
            out,
            "{kind}\t{count}\t{rustc}\t{table}\t{rule}\t{shape}\t{empty_cache}\t{full_cache}\t{lookup}\t{environment:x}\t\
             {subject}\t{goal}"
        );
    }
    out
}
