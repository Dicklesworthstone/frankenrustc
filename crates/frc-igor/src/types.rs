//! Checks all bodies of a crate with Cortex's checker as well, and compares every type with rustc's. This is spike K7
//! (plan §26.3).
//!
//! The clock covers rustc's type checking and Cortex's of the same bodies, each with everything loaded that it asks for.
//! rustc does more in that time: it looks at what closures capture, at whether types are well formed, at lints, and it
//! converts the types that are written in the body. Neither side checks borrows here.

use std::fmt::Write;
use std::hint::black_box;
use std::sync::Barrier;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

use frc_base::{Interner, Term, Terms};
use frc_cortex::check::Checker;
use frc_cortex::facts::{
    Adt, Clause, DynShape, Fast, Generics, Impl, Impls, Loader, Lookup, Member, Signature, Trait, TypeHead, World,
};
use frc_cortex::infer::Stop;
use frc_cortex::tree::{Body, Expr, ExprId, Unary};
use frc_cortex::types::{Def, Kind, Name, Types};
use rustc_data_structures::fx::FxIndexMap;
use rustc_hir::HirId;
use rustc_hir::def_id::LocalDefId;
use rustc_middle::ty::adjustment::{Adjust, AutoBorrow};
use rustc_middle::ty::{self, TyCtxt};
use rustc_type_ir::search_graph::Cx;

use crate::facts::{Aliases, Items, known};
use crate::tree::{Converted, convert};

/// The numbers of workers for the replay.
const WORKERS: [usize; 4] = [1, 8, 36, 64];

/// Set for the control that has to be noticed: numbers without a type then become `i64`.
fn wrong() -> bool {
    std::env::var_os("FRC_IGOR_WRONG_TYPES").is_some()
}

fn checker<'w, 's, L: Loader>(world: &'w World<L>, terms: &'s Terms) -> Checker<'w, 's, L> {
    let mut checker = Checker::new(world, Interner::new(terms));
    if wrong() {
        let types = checker.types_mut();
        types.common.i32 = types.leaf(Kind::Int, 8);
    }
    checker
}

/// The text of a file: one line for the crate, then up to twenty examples for each reason why bodies were left out. The
/// first one of a reason has their number. Columns are separated by tabs.
pub fn text(tcx: TyCtxt<'_>, crate_name: &str) -> String {
    let terms = Terms::new(None);
    let world = World::new(Items::new(tcx, &terms), |items, one| known(items.tcx, one).map(|item| items.def(item)));
    let items = &world.loader;

    let mut left_out: FxIndexMap<String, Vec<String>> = FxIndexMap::default();
    let mut leave_out = |why: String, example: String| left_out.entry(why).or_default().push(example);
    let mut bodies = Vec::new();
    let mut all = Vec::new();
    for def in tcx.hir_body_owners().filter(|&def| !tcx.is_typeck_child(def.to_def_id())) {
        all.push(def);
        match convert(items, def) {
            Ok(converted) => bodies.push((def, converted)),
            Err(why) => leave_out(format!("not converted: {why}"), tcx.def_path_str(def)),
        }
    }

    // The first run asks for all facts.
    let mut first = checker(&world, &terms);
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
            leave_out(kind, format!("{what} at {}", place(converted.exprs[at.index()])));
            continue;
        }
        let mut comparison = Comparison { items, typeck: tcx.typeck(*def), converted, compared: 0, wrong: None };
        comparison.all(&first);
        compared += comparison.compared;
        match comparison.wrong {
            None => right.push((*def, &converted.body)),
            Some((id, what)) => leave_out("another type".into(), format!("{what} at {}", place(id))),
        }
    }
    drop(first);

    let mut shortest = vec![[u64::MAX; 2]; right.len()];
    for _ in 0..5 {
        let mut checker = checker(&world, &terms);
        for pass in 0..2 {
            for ((_, body), shortest) in right.iter().zip(&mut shortest) {
                let start = Instant::now();
                let _ = black_box(checker.check(body).is_ok());
                shortest[pass] = shortest[pass].min(start.elapsed().as_nanos() as u64);
            }
        }
    }
    let ours = sums(&shortest);
    let theirs = time_rustc(tcx, &right.iter().map(|(def, _)| *def).collect::<Vec<_>>());
    let whole = time_rustc(tcx, &all);

    let bodies: Vec<_> = right.into_iter().map(|(_, body)| body).collect();
    let exprs: usize = bodies.iter().map(|body| body.tree.exprs.len()).sum();
    let mut out = format!("{crate_name}\t{} bodies\t{} compared\t{exprs} expressions", all.len(), bodies.len());
    let _ = write!(out, "\t{compared} types");
    for [empty, full] in [ours, theirs, whole] {
        let _ = write!(out, "\t{empty}\t{full}");
    }
    for nanoseconds in replay(world, &terms, &bodies) {
        let _ = write!(out, "\t{nanoseconds}");
    }
    out.push('\n');
    for (why, examples) in left_out {
        for (n, example) in examples.iter().enumerate().take(20) {
            let count = if n == 0 { examples.len() } else { 0 };
            let _ = writeln!(out, "{count}\t{why}\t{}", example.replace(['\t', '\n'], " "));
        }
    }
    out
}

fn sums(shortest: &[[u64; 2]]) -> [u64; 2] {
    [0, 1].map(|pass| shortest.iter().map(|body| body[pass]).sum())
}

/// Nanoseconds that rustc takes for these bodies: starting with an empty cache of the solver, and with a full one.
fn time_rustc(tcx: TyCtxt<'_>, bodies: &[LocalDefId]) -> [u64; 2] {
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
    sums(&shortest)
}

/// Checks the bodies on several workers at once. Returns the nanoseconds for one round, by the number of workers.
fn replay(world: World<Items<'_, '_>>, terms: &Terms, bodies: &[&Body]) -> [u64; WORKERS.len()] {
    let world = world.with_loader(Loaded);
    let exprs: usize = bodies.iter().map(|body| body.tree.exprs.len()).sum();
    WORKERS.map(|workers| {
        // Enough rounds that starting the threads does not count.
        let rounds = (500_000 * workers / exprs.max(1)).clamp(1, 10_000);
        let next = AtomicUsize::new(0);
        let barrier = Barrier::new(workers);
        let work = || {
            let mut checker = checker(&world, terms);
            barrier.wait();
            let start = Instant::now();
            loop {
                let at = next.fetch_add(8, Ordering::Relaxed);
                if at >= bodies.len() * rounds {
                    return start.elapsed().as_nanos() as u64;
                }
                for n in at..(at + 8).min(bodies.len() * rounds) {
                    assert!(checker.check(bodies[n % bodies.len()]).is_ok(), "the first run accepted it");
                }
            }
        };
        let slowest = std::thread::scope(|scope| {
            let all: Vec<_> = (0..workers).map(|_| scope.spawn(work)).collect();
            all.into_iter().map(|worker| worker.join().expect("no worker panics")).max()
        });
        slowest.unwrap_or(0) / rounds as u64
    })
}

/// Stands for rustc in a replay, in which every fact is known.
struct Loaded;

/// A replay without a fact would measure something else, so it ends here.
fn missing() -> ! {
    panic!("the first run has loaded all facts") // ubs:ignore[rust.ownership.panic-macro]
}

impl Loader for Loaded {
    fn generics(&self, _: Def) -> Generics {
        missing()
    }

    fn clauses(&self, _: Def) -> Vec<Clause> {
        missing()
    }

    fn signature(&self, _: Def) -> Signature {
        missing()
    }

    fn type_of(&self, _: Def) -> Term {
        missing()
    }

    fn adt(&self, _: Def) -> Adt {
        missing()
    }

    fn a_trait(&self, _: Def) -> Trait {
        missing()
    }

    fn implementation(&self, _: Def) -> Impl {
        missing()
    }

    fn impls(&self, _: Def) -> Impls {
        missing()
    }

    fn inherent(&self, _: TypeHead) -> std::collections::HashMap<Name, Vec<Member>, Fast> {
        missing()
    }

    fn in_scope(&self, _: Lookup) -> Vec<Member> {
        missing()
    }

    fn bounds(&self, _: Def) -> Vec<Clause> {
        missing()
    }

    fn shape(&self, _: u32) -> DynShape {
        missing()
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
            // How rustc calls a closure depends on what it captures.
            if is_callee[n] && types.kind(ours) == Kind::Closure {
                continue;
            }
            let mut adjustments = self.typeck.adjustments().get(id).map_or(&[][..], |all| all);
            if is_operand[n]
                && let [before @ .., last] = adjustments
                && let Adjust::Borrow(AutoBorrow::Ref(_)) = last.kind
            {
                adjustments = before;
            }
            let theirs = adjustments.last().map_or(theirs, |last| last.target);
            self.one(types, id, "adjusted type", out.adjusted[n].unwrap_or(ours), ty(theirs));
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
