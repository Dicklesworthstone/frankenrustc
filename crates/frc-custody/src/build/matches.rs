//! `match`, `let` and conditions: which tests are made in which order, and what the names in a pattern get.
//!
//! Ported from Rust commit 6f5af70d544a37fcfaffeca6e18b7dd13ba9deaf (MIT or Apache-2.0):
//! `rustc_mir_build/src/builder/matches/mod.rs`, `rustc_mir_build/src/builder/matches/match_pair.rs`,
//! `rustc_mir_build/src/builder/matches/buckets.rs`, `rustc_mir_build/src/builder/matches/test.rs`,
//! `rustc_mir_build/src/builder/matches/user_ty.rs` and `rustc_mir_build/src/builder/matches/util.rs`. Patterns, candidates
//! and results live in lists that are used again for the next `match`.

use std::cmp::Ordering;

use crate::body::{Action, Ascription, Borrow, Local, Operand, Place, Step, Ty, Value, Variance};

use super::expr::{Base, Open, Target, borrow, prefix, whole};
use super::graph::{At, Exit, Graph, NONE, Reason};
use super::regions::Scope;
use super::tree::{
    ArmId, Borrowing, Casting, Compare, ExprId, Interval, IntervalId, Kind, KnownId, List, Node, Operator, PatId,
    PatKind, Tree, Var, View,
};
use super::{Builder, Name, Types};

/// What a value has to be for a part of a pattern to fit.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Case {
    Variant(u32),
    Constant(Compare, KnownId),
    Range(IntervalId),
    /// So many elements, or at least so many.
    Length {
        len: u64,
        is_least: bool,
    },
    Never,
}

#[derive(Clone, Copy, Debug)]
enum Pair {
    /// One of some [`Room::flats`] has to fit.
    Or(List),
    Test {
        place: Place,
        ty: Ty,
        case: Case,
        /// What has to fit too, once this does. Some of [`Room::pair_lists`].
        inner: List,
    },
}

/// A pattern without its structure.
#[derive(Clone, Copy, Default, Debug)]
struct Flat {
    /// Some of [`Room::pair_lists`]. All of them have to fit.
    pairs: List,
    /// Some of [`Room::names`].
    names: List,
    /// Some of [`Room::written`].
    written: List,
    is_never: bool,
}

#[derive(Clone, Copy, Debug)]
struct Binding {
    var: Var,
    place: Place,
    /// Of the place.
    ty: Ty,
    by_reference: Option<Borrowing>,
}

#[derive(Clone, Copy, Debug)]
enum Named {
    One(Binding),
    /// All the names in an or-pattern, which depend on the alternative that fits.
    Alternative,
}

/// The type of a place has to fit one that the program wrote.
#[derive(Clone, Copy, Debug)]
struct Written {
    place: Place,
    written: u32,
    variance: Variance,
}

/// An arm, or one of the alternatives in it.
struct Candidate {
    /// What is not tested yet. Or-patterns come last.
    pairs: Vec<u32>,
    flat: Flat,
    has_guard: bool,
    children: List,
    /// Where its first test begins.
    start: At,
    /// Where it fits.
    before: At,
    /// Where to go on if its guard does not hold.
    otherwise: At,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Branch {
    Success,
    Failure,
    /// A variant, or the bits of a constant.
    Value(u128),
}

struct Bucket {
    branch: Branch,
    /// See [`super::tree::Known::order`].
    order: u128,
    /// Its candidates, some of [`Room::lists`].
    list: List,
    at: At,
}

/// One way for a pattern to fit.
#[derive(Clone, Copy, Debug)]
struct Leaf {
    before: At,
    otherwise: At,
    /// Some of [`Room::bindings`].
    bindings: List,
    /// Some of [`Room::ascribed`].
    ascribed: List,
    is_never: bool,
}

/// Something that a guard must not change.
#[derive(Clone, Copy, Debug)]
struct Fake {
    place: Place,
    is_shallow: bool,
    local: Local,
}

#[derive(Default)]
pub(super) struct Room {
    // The patterns of one `match`.
    pairs: Vec<Pair>,
    pair_lists: Vec<u32>,
    flats: Vec<Flat>,
    names: Vec<Named>,
    written: Vec<Written>,
    // Those of the pattern that is being taken apart. They move to the lists above when it is done.
    open_pairs: Vec<u32>,
    open_names: Vec<Named>,
    open_written: Vec<Written>,
    /// The ones behind [`Room::used`] keep their memory for later.
    candidates: Vec<Candidate>,
    used: usize,
    // These are stacks.
    lists: Vec<u32>,
    chosen: Vec<u32>,
    buckets: Vec<Bucket>,
    parents: Vec<Flat>,
    // Results. The arms of a `match` can contain others, so these are stacks too.
    leaves: Vec<Leaf>,
    branches: Vec<List>,
    bindings: Vec<Binding>,
    ascribed: Vec<Written>,
    fakes: Vec<Fake>,
    /// Where arms end.
    ends: Vec<At>,
    /// Types that the program wrote around a part of a pattern, and which of the steps into them count.
    around: Vec<(u32, u32)>,
    around_steps: Vec<Step>,
}

/// How long the results were before a `match`.
struct Mark {
    leaves: usize,
    branches: usize,
    bindings: usize,
    ascribed: usize,
    fakes: usize,
}

fn split_off<X: Copy>(open: &mut Vec<X>, start: usize, closed: &mut Vec<X>) -> List {
    let first = closed.len() as u32;
    closed.extend_from_slice(&open[start..]);
    let len = (open.len() - start) as u32;
    open.truncate(start);
    List { first, len }
}

impl Room {
    pub(super) fn clear(&mut self) {
        self.begin();
        self.leaves.clear();
        self.branches.clear();
        self.bindings.clear();
        self.ascribed.clear();
        self.fakes.clear();
        self.ends.clear();
    }

    fn begin(&mut self) {
        self.pairs.clear();
        self.pair_lists.clear();
        self.flats.clear();
        self.names.clear();
        self.written.clear();
        self.used = 0;
    }

    fn mark(&self) -> Mark {
        Mark {
            leaves: self.leaves.len(),
            branches: self.branches.len(),
            bindings: self.bindings.len(),
            ascribed: self.ascribed.len(),
            fakes: self.fakes.len(),
        }
    }

    fn reset(&mut self, mark: Mark) {
        self.leaves.truncate(mark.leaves);
        self.branches.truncate(mark.branches);
        self.bindings.truncate(mark.bindings);
        self.ascribed.truncate(mark.ascribed);
        self.fakes.truncate(mark.fakes);
    }

    fn add(&mut self, flat: Flat, has_guard: bool) -> u32 {
        if self.used == self.candidates.len() {
            self.candidates.push(Candidate {
                pairs: Vec::new(),
                flat,
                has_guard,
                children: List::default(),
                start: NONE,
                before: NONE,
                otherwise: NONE,
            });
        }
        let candidate = &mut self.candidates[self.used];
        candidate.pairs.clear();
        candidate.pairs.extend_from_slice(flat.pairs.of(&self.pair_lists));
        candidate.flat = flat;
        candidate.has_guard = has_guard;
        candidate.children = List::default();
        (candidate.start, candidate.before, candidate.otherwise) = (NONE, NONE, NONE);
        self.used += 1;
        self.sort(self.used as u32 - 1);
        self.used as u32 - 1
    }

    /// Or-patterns come last, because everything behind them would have to be tested once per alternative.
    fn sort(&mut self, candidate: u32) {
        let pairs = &self.pairs;
        self.candidates[candidate as usize].pairs.sort_by_key(|&pair| matches!(pairs[pair as usize], Pair::Or(_)));
    }

    fn starts_with_or(&self, candidate: u32) -> bool {
        let first = self.candidates[candidate as usize].pairs.first();
        first.is_some_and(|&pair| matches!(self.pairs[pair as usize], Pair::Or(_)))
    }

    fn leaves_of(&self, candidate: u32, leaves: &mut Vec<u32>) {
        let children = self.candidates[candidate as usize].children;
        if children.is_empty() {
            leaves.push(candidate);
        }
        children.numbers().for_each(|child| self.leaves_of(child, leaves));
    }

    /// Writes down what is left to do for each way in which a candidate can fit.
    fn results(&mut self, candidate: u32) {
        let Candidate { flat, children, before, otherwise, .. } = self.candidates[candidate as usize];
        self.parents.push(flat);
        if children.is_empty() {
            let (first, first_ascribed) = (self.bindings.len() as u32, self.ascribed.len() as u32);
            name(&self.names, &self.parents, &mut 0, &mut self.bindings);
            for parent in &self.parents {
                self.ascribed.extend_from_slice(parent.written.of(&self.written));
            }
            self.leaves.push(Leaf {
                before,
                otherwise,
                bindings: List { first, len: self.bindings.len() as u32 - first },
                ascribed: List { first: first_ascribed, len: self.ascribed.len() as u32 - first_ascribed },
                is_never: flat.is_never,
            });
        }
        children.numbers().for_each(|child| self.results(child));
        self.parents.pop();
    }
}

/// Lists the names of the next pattern that has any. Those of an alternative stand where the or-pattern does.
fn name(names: &[Named], flats: &[Flat], next: &mut usize, bindings: &mut Vec<Binding>) {
    while let Some(flat) = flats.get(*next) {
        *next += 1;
        if flat.names.is_empty() {
            continue;
        }
        for named in flat.names.of(names) {
            match *named {
                Named::One(binding) => bindings.push(binding),
                Named::Alternative => name(names, flats, next, bindings),
            }
        }
        return;
    }
}

/// Calls something for every variable that a pattern declares.
fn each_variable(tree: &Tree, id: PatId, each: &mut impl FnMut(Var)) {
    match tree.pat(id).kind {
        PatKind::Wild | PatKind::Never | PatKind::Constant(..) | PatKind::Range(_) => {}
        PatKind::Bind { var, is_first, inner, .. } => {
            if is_first {
                each(var);
            }
            inner.into_iter().for_each(|inner| each_variable(tree, inner, each));
        }
        PatKind::Variant(_, fields) | PatKind::Fields(fields) => {
            fields.of(&tree.pat_fields).iter().for_each(|&(_, pat)| each_variable(tree, pat, each));
        }
        PatKind::Deref { inner, .. } => each_variable(tree, inner, each),
        PatKind::Slice { before, middle, after, .. } => {
            before.of(&tree.pat_list).iter().for_each(|&pat| each_variable(tree, pat, each));
            middle.flatten().into_iter().for_each(|pat| each_variable(tree, pat, each));
            after.of(&tree.pat_list).iter().for_each(|&pat| each_variable(tree, pat, each));
        }
        PatKind::Or(pats) => pats.of(&tree.pat_list).iter().for_each(|&pat| each_variable(tree, pat, each)),
    }
}

impl<T: Types> Builder<'_, T> {
    /// Goes on in this block only if a condition holds. Otherwise it leaves the innermost choice.
    pub(super) fn condition(&mut self, at: &mut At, node: Node, temporaries: Option<Scope>, declares: bool) {
        match self.tree.view(node) {
            View::Scope(inner) => {
                let scope = Scope::expr(node.expr);
                self.scopes.push(scope);
                self.condition(at, inner, temporaries, declares);
                self.scopes.pop(self.graph, scope, at);
            }
            View::Is(Kind::Logical { is_and: true, left, right }) => {
                self.condition(at, Node::of(left), temporaries, declares);
                self.condition(at, Node::of(right), temporaries, declares);
            }
            View::Is(Kind::Logical { left, right, .. }) => {
                self.scopes.enter_choice(self.scopes.top());
                self.condition(at, Node::of(left), temporaries, false);
                let mut other = self.scopes.leave_choice(self.graph);
                self.condition(&mut other, Node::of(right), temporaries, false);
                *at = self.join(*at, other);
            }
            View::Is(Kind::Unary(Operator::Not, on)) => {
                self.scopes.enter_choice(self.scopes.top());
                self.condition(at, Node::of(on), temporaries, false);
                let no = self.scopes.leave_choice(self.graph);
                self.scopes.refuse(self.graph, *at);
                *at = no;
            }
            View::Is(Kind::Group(on) | Kind::Cast(Casting::Coercion, on, _)) => {
                self.condition(at, Node::of(on), temporaries, declares);
            }
            View::Is(Kind::Let(pat, value)) => {
                let variables = self.regions.exprs[node.expr.index()];
                self.fallible_let(at, pat, Node::of(value), declares.then_some(variables));
            }
            _ => {
                let scope = temporaries.unwrap_or_else(|| self.scopes.top());
                let local = self.temp(at, scope, node, true);
                let (yes, no) = (self.graph.block(), self.graph.block());
                self.graph.choose(*at, Operand::Move(whole(local)), yes, no);
                self.scopes.refuse(self.graph, no);
                *at = yes;
            }
        }
    }

    pub(super) fn matches(&mut self, at: &mut At, to: Target, on: ExprId, arms: List) {
        let tree = self.tree;
        let on = self.scrutinee(at, Node::of(on));
        let mark = self.matching.mark();
        self.matching.begin();
        for arm in arms.of(&tree.arms) {
            let flat = self.flat(arm.pat, on);
            self.matching.add(flat, arm.guard.is_some());
        }
        self.decide(*at, on, true);
        self.path.truncate(on.first);

        let around = self.scopes.top();
        let first_end = self.matching.ends.len();
        for (number, id) in arms.numbers().map(ArmId).enumerate() {
            let arm = tree.arms[id.index()];
            let scope = Scope::arm(id);
            self.scopes.push(scope);
            let guard = arm.guard.map(|_| Scope::guard(id));
            if let Some(guard) = guard {
                self.scopes.push(guard);
            }
            let outer = std::mem::replace(&mut self.shared_temps, guard);
            let first_temp = self.temps.len();
            self.declare(arm.pat, scope, arm.guard.is_some());
            if let Some(guard) = arm.guard {
                self.declare_in_guard(guard);
            }
            let branch = self.matching.branches[mark.branches + number];
            let mut end = self.bind_branch(branch, mark.fakes, arm.guard.map(|guard| (guard, around)));
            self.temps.truncate(first_temp);
            self.shared_temps = outer;
            self.into(&mut end, to, Node::of(arm.body));
            if let Some(guard) = guard {
                self.scopes.pop(self.graph, guard, &mut end);
            }
            self.scopes.pop(self.graph, scope, &mut end);
            self.matching.ends.push(end);
        }
        let after = self.graph.block();
        for &end in &self.matching.ends[first_end..] {
            self.graph.jump(end, after);
        }
        self.matching.ends.truncate(first_end);
        self.matching.reset(mark);
        *at = after;
    }

    /// The place that a `match` or `let` looks at. It stays open.
    fn scrutinee(&mut self, at: &mut At, node: Node) -> Open {
        let open = self.place(at, node, true, false);
        if let Some(place) = self.try_close(open) {
            self.graph.push(*at, Action::Mention(place));
        }
        open
    }

    /// Leaves the innermost choice if a pattern does not fit. Its variables are declared here if they get a scope.
    pub(super) fn fallible_let(&mut self, at: &mut At, pat: PatId, value: Node, variables: Option<Scope>) {
        let on = self.scrutinee(at, value);
        let mark = self.matching.mark();
        self.matching.begin();
        let flat = self.flat(pat, on);
        self.matching.add(flat, false);
        let otherwise = self.decide(*at, on, false);
        self.path.truncate(on.first);
        self.scopes.refuse(self.graph, otherwise);
        if let Some(variables) = variables {
            self.declare(pat, variables, false);
        }
        *at = self.bind_branch(self.matching.branches[mark.branches], mark.fakes, None);
        self.matching.reset(mark);
    }

    /// Evaluates an expression into a pattern that always fits.
    pub(super) fn store_in_pattern(&mut self, at: &mut At, id: PatId, node: Node) {
        let tree = self.tree;
        let pat = tree.pat(id);
        if let PatKind::Bind { var, by_reference: None, inner: None, .. } = pat.kind {
            let local = self.live(*at, var, false, true);
            let ty = self.graph.locals[local.0 as usize].ty;
            self.into(at, (whole(local), ty), node);
            self.graph.look(*at, whole(local), Reason::Let);
            for written in pat.written.of(&tree.written) {
                self.ascribe(*at, whole(local), written.ty, Variance::Invariant);
            }
            self.end_value(var, local);
        } else {
            let on = self.scrutinee(at, node);
            self.place_into_pattern(at, id, on);
        }
    }

    /// Takes a place apart with a pattern that always fits.
    pub(super) fn place_into_pattern(&mut self, at: &mut At, pat: PatId, on: Open) {
        let mark = self.matching.mark();
        self.matching.begin();
        let flat = self.flat(pat, on);
        self.matching.add(flat, false);
        self.decide(*at, on, true);
        self.path.truncate(on.first);
        *at = self.bind_branch(self.matching.branches[mark.branches], mark.fakes, None);
        self.matching.reset(mark);
    }

    // Declarations.

    /// Makes the variables of a pattern, which end with a scope. If there is a guard, it sees them through references.
    pub(super) fn declare(&mut self, id: PatId, scope: Scope, has_guard: bool) {
        let tree = self.tree;
        let pat = tree.pat(id);
        let around = self.matching.around.len();
        for written in pat.written.of(&tree.written) {
            let steps = self.matching.around_steps.len() as u32;
            self.matching.around.push((written.ty, steps));
        }
        match pat.kind {
            PatKind::Wild | PatKind::Never | PatKind::Constant(..) | PatKind::Range(_) => {}
            PatKind::Bind { var, ty, is_mutable, by_reference, is_first, inner, .. } => {
                if is_first {
                    let local = self.graph.local(ty, is_mutable);
                    self.declare_types(local, by_reference.is_some());
                    let guard = has_guard.then(|| {
                        let reference = self.types.reference(ty);
                        self.graph.local(reference, false)
                    });
                    self.graph.named.push(local);
                    self.graph.named.extend(guard);
                    self.names[var.index()] = Some(Name { local, guard, is_in_guard: false, scope });
                }
                if let Some(inner) = inner {
                    self.declare(inner, scope, has_guard);
                }
            }
            PatKind::Deref { inner, .. } => self.declare_part(inner, scope, has_guard, &[Step::Deref]),
            PatKind::Variant(variant, fields) => {
                for &(field, pat) in fields.of(&tree.pat_fields) {
                    let steps = [Step::Variant(variant), Step::Field(field, tree.pat(pat).ty)];
                    self.declare_part(pat, scope, has_guard, &steps);
                }
            }
            PatKind::Fields(fields) => {
                for &(field, pat) in fields.of(&tree.pat_fields) {
                    self.declare_part(pat, scope, has_guard, &[Step::Field(field, tree.pat(pat).ty)]);
                }
            }
            PatKind::Slice { before, middle, after, .. } => {
                // Which element it is does not matter for a type.
                let element = [Step::Element { offset: 0, least: 0, from_end: false }];
                for &pat in before.of(&tree.pat_list) {
                    self.declare_part(pat, scope, has_guard, &element);
                }
                if let Some(pat) = middle.flatten() {
                    let (from, to) = (before.len.into(), after.len.into());
                    let step = Step::Elements { from, to, from_end: true, ty: tree.pat(pat).ty };
                    self.declare_part(pat, scope, has_guard, &[step]);
                }
                for &pat in after.of(&tree.pat_list) {
                    self.declare_part(pat, scope, has_guard, &element);
                }
            }
            PatKind::Or(pats) => {
                pats.of(&tree.pat_list).iter().for_each(|&pat| self.declare(pat, scope, has_guard));
            }
        }
        self.matching.around.truncate(around);
    }

    fn declare_part(&mut self, pat: PatId, scope: Scope, has_guard: bool, steps: &[Step]) {
        let len = self.matching.around_steps.len();
        if !self.matching.around.is_empty() {
            self.matching.around_steps.extend_from_slice(steps);
        }
        self.declare(pat, scope, has_guard);
        self.matching.around_steps.truncate(len);
    }

    /// The types that the program wrote around the declaration of a variable.
    fn declare_types(&mut self, local: Local, is_reference: bool) {
        for &(written, start) in &self.matching.around {
            let mut place = whole(local);
            if is_reference {
                place = Place { local, first: self.graph.steps.len() as u32, len: 1 };
                self.graph.steps.push(Step::Deref);
            }
            let steps = &self.matching.around_steps[start as usize..];
            let first = self.graph.steps.len() as u32;
            self.graph.steps.extend_from_slice(steps);
            let (variance, len) = (Variance::Invariant, steps.len() as u32);
            self.graph.declared.push(Ascription { place, variance, written, first, len });
        }
    }

    fn declare_in_guard(&mut self, id: ExprId) {
        let expr = self.tree.expr(id);
        if !expr.adjustments.is_empty() {
            return;
        }
        match expr.kind {
            Kind::Let(pat, _) => self.declare(pat, self.regions.exprs[id.index()], false),
            Kind::Group(on) | Kind::Cast(Casting::Coercion, on, _) => self.declare_in_guard(on),
            Kind::Logical { is_and: true, left, right } => {
                self.declare_in_guard(left);
                self.declare_in_guard(right);
            }
            _ => {}
        }
    }

    /// The variables of a `let` without a value.
    pub(super) fn declare_without_value(&mut self, at: At, pat: PatId) {
        each_variable(self.tree, pat, &mut |var| {
            let local = self.live(at, var, false, true);
            self.end_value(var, local);
        });
    }

    fn name(&mut self, var: Var) -> &mut Name {
        self.names[var.index()].as_mut().expect("the variable is declared")
    }

    fn live(&mut self, at: At, var: Var, is_guard: bool, ends: bool) -> Local {
        let Name { local, guard, scope, .. } = *self.name(var);
        let local = if is_guard { guard.expect("the arm has a guard") } else { local };
        self.graph.push(at, Action::StorageLive(local));
        if ends {
            self.scopes.end_storage(scope, local);
        }
        local
    }

    fn end_value(&mut self, var: Var, local: Local) {
        if self.types.needs_drop(self.graph.locals[local.0 as usize].ty) {
            let scope = self.name(var).scope;
            self.scopes.end_value(scope, local);
        }
    }

    // Patterns.

    fn flat(&mut self, pat: PatId, on: Open) -> Flat {
        let room = &self.matching;
        let (pairs, names, written) = (room.open_pairs.len(), room.open_names.len(), room.open_written.len());
        let is_never = self.pattern(pat, on);
        let room = &mut self.matching;
        Flat {
            pairs: split_off(&mut room.open_pairs, pairs, &mut room.pair_lists),
            names: split_off(&mut room.open_names, names, &mut room.names),
            written: split_off(&mut room.open_written, written, &mut room.written),
            is_never,
        }
    }

    /// Takes a pattern apart, and returns whether it can never fit.
    fn pattern(&mut self, id: PatId, on: Open) -> bool {
        let tree = self.tree;
        let pat = *tree.pat(id);
        if !pat.written.is_empty()
            && let Some(place) = self.try_close(on)
        {
            let written = pat.written.of(&tree.written).iter();
            let written = written.map(|written| Written { place, written: written.ty, variance: written.variance });
            self.matching.open_written.extend(written);
        }
        match pat.kind {
            PatKind::Wild => false,
            PatKind::Never => {
                self.pair(on, pat.ty, Case::Never, None);
                true
            }
            PatKind::Bind { var, by_reference, inner, .. } => {
                let place = self.try_close(on);
                let is_never = inner.is_some_and(|inner| self.pattern(inner, on));
                if let Some(place) = place {
                    self.matching.open_names.push(Named::One(Binding { var, place, ty: pat.ty, by_reference }));
                }
                is_never
            }
            PatKind::Variant(variant, fields) => {
                let first = self.matching.open_pairs.len();
                let mut is_never = false;
                self.path.push(Step::Variant(variant));
                for &(field, pat) in fields.of(&tree.pat_fields) {
                    is_never |= self.part(pat, on, Step::Field(field, tree.pat(pat).ty));
                }
                self.path.pop();
                if self.types.of(pat.ty).has_variants {
                    self.pair(on, pat.ty, Case::Variant(variant), Some(first));
                }
                is_never
            }
            PatKind::Fields(fields) => {
                let mut is_never = false;
                for &(field, pat) in fields.of(&tree.pat_fields) {
                    is_never |= self.part(pat, on, Step::Field(field, tree.pat(pat).ty));
                }
                is_never
            }
            PatKind::Deref { inner, .. } => self.part(inner, on, Step::Deref),
            PatKind::Constant(compare, known) => {
                self.pair(on, pat.ty, Case::Constant(compare, known), None);
                false
            }
            PatKind::Range(interval) => {
                if !tree.intervals[interval.index()].is_everything {
                    self.pair(on, pat.ty, Case::Range(interval), None);
                }
                false
            }
            PatKind::Slice { whole: Some(known), .. } => {
                let first = self.matching.open_pairs.len();
                self.pair(on, pat.ty, Case::Constant(Compare::Bytes, known), None);
                if self.types.length(pat.ty).is_none() {
                    let len = tree.knowns[known.index()].bits as u64;
                    self.pair(on, pat.ty, Case::Length { len, is_least: false }, Some(first));
                }
                false
            }
            PatKind::Slice { before, middle, after, whole: None } => {
                let first = self.matching.open_pairs.len();
                let len = u64::from(before.len + after.len);
                let array =
                    self.types.length(pat.ty).map(|length| length.number.expect("only `[..]` fits every length"));
                let least = array.unwrap_or(len);
                let from_end = array.is_none();
                let mut is_never = false;
                for (offset, &pat) in (0..).zip(before.of(&tree.pat_list)) {
                    is_never |= self.part(pat, on, Step::Element { offset, least, from_end: false });
                }
                if let Some(pat) = middle.flatten() {
                    let to = if from_end { after.len.into() } else { least - u64::from(after.len) };
                    let step = Step::Elements { from: before.len.into(), to, from_end, ty: tree.pat(pat).ty };
                    is_never |= self.part(pat, on, step);
                }
                for (offset, &pat) in (1..).zip(after.of(&tree.pat_list).iter().rev()) {
                    let offset = if from_end { offset } else { least - offset };
                    is_never |= self.part(pat, on, Step::Element { offset, least, from_end });
                }
                if from_end && !(len == 0 && middle.is_some()) {
                    self.pair(on, pat.ty, Case::Length { len, is_least: middle.is_some() }, Some(first));
                }
                is_never
            }
            PatKind::Or(pats) => {
                let first = self.matching.flats.len();
                self.matching.flats.resize(first + pats.len as usize, Flat::default());
                let mut is_never = true;
                for (number, &pat) in pats.of(&tree.pat_list).iter().enumerate() {
                    let flat = self.flat(pat, on);
                    is_never &= flat.is_never;
                    self.matching.flats[first + number] = flat;
                }
                let room = &mut self.matching;
                if !room.flats[first].names.is_empty() {
                    room.open_names.push(Named::Alternative);
                }
                room.open_pairs.push(room.pairs.len() as u32);
                room.pairs.push(Pair::Or(List { first: first as u32, len: pats.len }));
                is_never
            }
        }
    }

    fn part(&mut self, pat: PatId, on: Open, step: Step) -> bool {
        let len = self.path.len();
        self.path.push(step);
        let is_never = self.pattern(pat, on);
        self.path.truncate(len);
        is_never
    }

    /// Notes a test. The pairs from `inner` on have to fit only after it.
    fn pair(&mut self, on: Open, ty: Ty, case: Case, inner: Option<usize>) {
        let place = self.try_close(on).expect("a closure captures what it tests");
        let room = &mut self.matching;
        let inner = inner.map(|first| split_off(&mut room.open_pairs, first, &mut room.pair_lists)).unwrap_or_default();
        room.open_pairs.push(room.pairs.len() as u32);
        room.pairs.push(Pair::Test { place, ty, case, inner });
    }

    // Tests.

    /// Builds the tests for all candidates, and returns where the value goes if none of them fits.
    fn decide(&mut self, at: At, on: Open, is_exhaustive: bool) -> At {
        let count = self.matching.used as u32;
        let first_fake = self.matching.fakes.len();
        if self.matching.candidates[..count as usize].iter().any(|candidate| candidate.has_guard) {
            let base = if let Base::Local(local) = on.base { Some(local) } else { None };
            for candidate in 0..count as usize {
                self.fake_names(self.matching.candidates[candidate].flat.names, base, first_fake);
                for pair in 0..self.matching.candidates[candidate].pairs.len() {
                    self.fake_pair(self.matching.candidates[candidate].pairs[pair], base, first_fake);
                }
            }
            for fake in first_fake..self.matching.fakes.len() {
                let ty = self.type_of_place(self.matching.fakes[fake].place);
                let reference = self.types.reference(ty);
                self.matching.fakes[fake].local = self.graph.local(reference, true);
            }
        }

        debug_assert!(self.matching.lists.is_empty());
        self.matching.lists.extend(0..count);
        let otherwise = self.candidates(at, List { first: 0, len: count });
        self.matching.lists.clear();

        // The borrow checker must not rely on the order of the tests: each candidate may also go on to the next one.
        let mut next = if is_exhaustive { NONE } else { otherwise };
        let mut leaves = std::mem::take(&mut self.matching.lists);
        for candidate in (0..count).rev() {
            leaves.clear();
            self.matching.leaves_of(candidate, &mut leaves);
            let has_guard = self.matching.candidates[candidate as usize].has_guard;
            for &leaf in leaves.iter().rev() {
                let leaf = &mut self.matching.candidates[leaf as usize];
                if next != NONE {
                    let before = self.graph.block();
                    self.graph.false_edge(leaf.before, before, next);
                    leaf.before = before;
                    if has_guard {
                        let otherwise = self.graph.block();
                        self.graph.false_edge(otherwise, leaf.otherwise, next);
                        leaf.otherwise = otherwise;
                    }
                }
                debug_assert_ne!(leaf.start, NONE);
                next = leaf.start;
            }
        }
        leaves.clear();
        self.matching.lists = leaves;

        if is_exhaustive {
            if let Some(place) = self.try_close(on) {
                self.graph.look(otherwise, place, Reason::Match);
            }
            self.graph.end(otherwise, Exit::Unreachable);
        }
        for candidate in 0..count {
            let first = self.matching.leaves.len() as u32;
            self.matching.results(candidate);
            let len = self.matching.leaves.len() as u32 - first;
            self.matching.branches.push(List { first, len });
        }
        otherwise
    }

    fn fake_names(&mut self, names: List, base: Option<Local>, first_fake: usize) {
        for named in names.numbers() {
            if let Named::One(Binding { place, .. }) = self.matching.names[named as usize]
                && base.is_none_or(|base| base == place.local)
            {
                self.fake_pointers(place, first_fake);
            }
        }
    }

    fn fake_pair(&mut self, pair: u32, base: Option<Local>, first_fake: usize) {
        match self.matching.pairs[pair as usize] {
            Pair::Or(flats) => {
                for flat in flats.numbers() {
                    let Flat { pairs, names, .. } = self.matching.flats[flat as usize];
                    self.fake_names(names, base, first_fake);
                    for pair in pairs.numbers() {
                        self.fake_pair(self.matching.pair_lists[pair as usize], base, first_fake);
                    }
                }
            }
            Pair::Test { place, case: Case::Constant(Compare::Bytes, _), .. } => self.fake(place, false, first_fake),
            Pair::Test { place, inner, .. } => {
                self.fake(place, true, first_fake);
                for pair in inner.numbers() {
                    self.fake_pair(self.matching.pair_lists[pair as usize], base, first_fake);
                }
            }
        }
    }

    fn fake(&mut self, place: Place, is_shallow: bool, first_fake: usize) {
        let graph = &self.graph;
        match self.matching.fakes[first_fake..].iter_mut().find(|fake| graph.is_same(fake.place, place)) {
            Some(fake) if is_shallow || !fake.is_shallow => return,
            Some(fake) => fake.is_shallow = false,
            None => self.matching.fakes.push(Fake { place, is_shallow, local: Local(NONE) }),
        }
        self.fake_pointers(place, first_fake);
    }

    /// Notes the pointers on the way to a place.
    fn fake_pointers(&mut self, place: Place, first_fake: usize) {
        for len in (0..place.len).rev() {
            if self.graph.steps[(place.first + len) as usize] == Step::Deref {
                let place = prefix(place, len);
                if self.matching.fakes[first_fake..].iter().any(|fake| self.graph.is_same(fake.place, place)) {
                    return;
                }
                self.matching.fakes.push(Fake { place, is_shallow: true, local: Local(NONE) });
            }
        }
    }

    /// Tests some of [`Room::lists`] in order, and returns where the value goes if none of them fits.
    fn candidates(&mut self, mut at: At, mut list: List) -> At {
        while !list.is_empty() {
            let first = self.matching.lists[list.first as usize];
            let candidate = &mut self.matching.candidates[first as usize];
            if candidate.start == NONE {
                candidate.start = at;
            }
            let used = if candidate.pairs.is_empty() {
                debug_assert!(candidate.before == NONE && candidate.children.is_empty());
                candidate.before = at;
                candidate.otherwise = self.graph.block();
                at = candidate.otherwise;
                1
            } else if list.of(&self.matching.lists).iter().any(|&candidate| self.matching.starts_with_or(candidate)) {
                self.expand(&mut at, list)
            } else {
                self.test(&mut at, list)
            };
            list = List { first: list.first + used, len: list.len - used };
        }
        at
    }

    /// Tests the alternatives of or-patterns like arms, and returns how many candidates that settles.
    fn expand(&mut self, at: &mut At, list: List) -> u32 {
        let room = &mut self.matching;
        let has_more =
            |&candidate: &u32| room.candidates[candidate as usize].pairs.len() > 1 && room.starts_with_or(candidate);
        let count = list.of(&room.lists).iter().position(has_more).map_or(list.len, |last| last as u32 + 1);
        let start = room.lists.len();
        for number in list.first..list.first + count {
            let candidate = room.lists[number as usize];
            if !room.starts_with_or(candidate) {
                room.lists.push(candidate);
                continue;
            }
            let parent = &mut room.candidates[candidate as usize];
            let (pair, has_guard, parent_start) = (parent.pairs.remove(0), parent.has_guard, parent.start);
            let Pair::Or(flats) = room.pairs[pair as usize] else { unreachable!("it starts with an or-pattern") };
            let children = List { first: room.used as u32, len: flats.len };
            for flat in flats.numbers() {
                let child = room.add(room.flats[flat as usize], has_guard);
                room.lists.push(child);
            }
            room.candidates[children.first as usize].start = parent_start;
            room.candidates[candidate as usize].children = children;
        }
        let expanded = List { first: start as u32, len: (room.lists.len() - start) as u32 };
        *at = self.candidates(*at, expanded);
        self.matching.lists.truncate(start);
        for number in list.first..list.first + count {
            let candidate = self.matching.lists[number as usize];
            if !self.matching.candidates[candidate as usize].children.is_empty() {
                self.merge(candidate);
                self.remove_never(candidate);
            }
        }
        let last = self.matching.lists[(list.first + count - 1) as usize];
        self.test_rest(last);
        count
    }

    /// Alternatives without names, types and guards can go on together.
    fn merge(&mut self, candidate: u32) {
        let room = &mut self.matching;
        let Candidate { children, has_guard, .. } = room.candidates[candidate as usize];
        let is_simple = |child: u32| {
            let Candidate { flat, children, .. } = &room.candidates[child as usize];
            children.is_empty() && flat.names.is_empty() && flat.written.is_empty()
        };
        if has_guard || !children.numbers().all(is_simple) {
            return;
        }
        let shared = self.graph.block();
        let mut otherwise = NONE;
        for child in children.numbers() {
            let child = &room.candidates[child as usize];
            self.graph.jump(child.before, shared);
            otherwise = child.otherwise;
        }
        let start = room.candidates[children.first as usize].start;
        let parent = &mut room.candidates[candidate as usize];
        if parent.start == NONE {
            parent.start = start;
        }
        (parent.before, parent.otherwise, parent.children) = (shared, otherwise, List::default());
    }

    fn remove_never(&mut self, candidate: u32) {
        let children = self.matching.candidates[candidate as usize].children;
        if children.is_empty() {
            return;
        }
        let start = self.matching.candidates[children.first as usize].start;
        let mut kept = children.first;
        let mut leaves = Vec::new();
        for child in children.numbers() {
            if self.matching.candidates[child as usize].flat.is_never {
                leaves.clear();
                self.matching.leaves_of(child, &mut leaves);
                for &leaf in &leaves {
                    self.graph.end(self.matching.candidates[leaf as usize].before, Exit::Unreachable);
                }
            } else {
                self.matching.candidates.swap(kept as usize, child as usize);
                kept += 1;
            }
        }
        let len = kept - children.first;
        let parent = &mut self.matching.candidates[candidate as usize];
        parent.children.len = len;
        if len == 0 {
            let next = self.graph.block();
            (parent.before, parent.otherwise) = (next, next);
            if parent.start == NONE {
                parent.start = start;
            }
        }
    }

    /// Tests what follows the first or-pattern of a candidate, once for each of its alternatives.
    fn test_rest(&mut self, candidate: u32) {
        if self.matching.candidates[candidate as usize].pairs.is_empty() {
            return;
        }
        let rest = std::mem::take(&mut self.matching.candidates[candidate as usize].pairs);
        let mut leaves = Vec::new();
        self.matching.leaves_of(candidate, &mut leaves);
        let last = leaves.last().map_or(NONE, |&leaf| self.matching.candidates[leaf as usize].otherwise);
        for &leaf in &leaves {
            let first = self.matching.lists.len() as u32;
            self.matching.lists.push(leaf);
            let leaf = &mut self.matching.candidates[leaf as usize];
            debug_assert!(leaf.pairs.is_empty());
            leaf.pairs.extend_from_slice(&rest);
            let (before, has_guard, before_guard) = (leaf.before, leaf.has_guard, leaf.otherwise);
            let otherwise = self.candidates(before, List { first, len: 1 });
            self.matching.lists.truncate(first as usize);
            self.graph.jump(otherwise, if has_guard { before_guard } else { last });
        }
    }

    /// Makes the first test that the first candidate needs, and returns how many candidates that settles.
    fn test(&mut self, at: &mut At, list: List) -> u32 {
        let first = self.matching.lists[list.first as usize];
        let pair = self.matching.candidates[first as usize].pairs[0];
        let Pair::Test { place, ty, case, .. } = self.matching.pairs[pair as usize] else {
            unreachable!("or-patterns are taken apart first")
        };
        let (first_bucket, first_chosen) = (self.matching.buckets.len(), self.matching.chosen.len());
        for number in 0..list.len {
            let candidate = self.matching.lists[(list.first + number) as usize];
            let Some((branch, order)) = self.choose_branch(candidate, place, case, list, first_bucket, first_chosen)
            else {
                break;
            };
            let room = &mut self.matching;
            let known = room.buckets[first_bucket..].iter().position(|bucket| bucket.branch == branch);
            let bucket = known.map_or(room.buckets.len(), |known| first_bucket + known);
            if known.is_none() {
                room.buckets.push(Bucket { branch, order, list: List::default(), at: NONE });
            }
            room.buckets[bucket].list.len += 1;
            room.chosen.push(bucket as u32);
        }
        let room = &mut self.matching;
        let count = (room.chosen.len() - first_chosen) as u32;
        assert!(count > 0, "a test tells something about the first candidate");
        let remainder = self.graph.block();

        // The candidates of each branch, one branch after the other.
        let start = room.lists.len();
        room.lists.resize(start + count as usize, 0);
        let mut first = start as u32;
        for bucket in &mut room.buckets[first_bucket..] {
            bucket.list.first = first;
            first += bucket.list.len;
            bucket.list.len = 0;
        }
        for number in 0..count {
            let List { first, len } = &mut room.buckets[room.chosen[first_chosen + number as usize] as usize].list;
            room.lists[(*first + *len) as usize] = room.lists[(list.first + number) as usize];
            *len += 1;
        }
        room.chosen.truncate(first_chosen);

        for bucket in first_bucket..self.matching.buckets.len() {
            let start = self.graph.block();
            self.matching.buckets[bucket].at = start;
            let otherwise = self.candidates(start, self.matching.buckets[bucket].list);
            self.graph.jump(otherwise, remainder);
        }
        self.perform(*at, remainder, place, ty, case, first_bucket);
        self.matching.buckets.truncate(first_bucket);
        self.matching.lists.truncate(start);
        *at = remainder;
        count
    }

    /// Finds the result of a test with which a candidate can still fit. There is none if there are several.
    fn choose_branch(
        &mut self,
        candidate: u32,
        tested: Place,
        test: Case,
        list: List,
        first_bucket: usize,
        first_chosen: usize,
    ) -> Option<(Branch, u128)> {
        let (room, graph, tree) = (&mut self.matching, &self.graph, self.tree);
        let about = |pair: u32| match room.pairs[pair as usize] {
            Pair::Test { place, case, inner, .. } if graph.is_same(place, tested) => Some((case, inner)),
            _ => None,
        };
        let pairs = room.candidates[candidate as usize].pairs.iter().enumerate();
        let (index, (case, inner)) = pairs.filter_map(|(index, &pair)| Some((index, about(pair)?))).next()?;
        let known = |id: KnownId| &tree.knowns[id.index()];
        let interval = |id: IntervalId| &tree.intervals[id.index()];
        let mut order = 0;
        let (branch, is_settled) = match (test, case) {
            (Case::Variant(_), Case::Variant(variant)) => (Branch::Value(variant.into()), true),
            (Case::Constant(Compare::Integer, _), Case::Constant(Compare::Integer, value)) => {
                // An earlier range with this value in it has to be tested first.
                let value = known(value);
                let covers = |pair: u32| matches!(about(pair), Some((Case::Range(range), _)) if interval(range).contains(value.order));
                let conflicts = |(number, &bucket): (u32, &u32)| {
                    room.buckets[bucket as usize].branch == Branch::Failure && {
                        let earlier = room.lists[(list.first + number) as usize];
                        room.candidates[earlier as usize].pairs.iter().any(|&pair| covers(pair))
                    }
                };
                if (0..).zip(&room.chosen[first_chosen..]).any(conflicts) {
                    return None;
                }
                order = value.order;
                (Branch::Value(value.bits), true)
            }
            (Case::Constant(Compare::Integer, _), Case::Range(range)) => {
                let is_earlier = |bucket: &Bucket| {
                    matches!(bucket.branch, Branch::Value(_)) && interval(range).contains(bucket.order)
                };
                if room.buckets[first_bucket..].iter().any(is_earlier) {
                    return None;
                }
                (Branch::Failure, false)
            }
            (Case::Constant(Compare::Bool, _), Case::Constant(Compare::Bool, value)) => {
                (if known(value).bits == 0 { Branch::Failure } else { Branch::Success }, true)
            }
            (Case::Length { len: tested, is_least: false }, Case::Length { len, is_least }) => {
                match (tested.cmp(&len), is_least) {
                    (Ordering::Equal, false) => (Branch::Success, true),
                    (Ordering::Less, _) | (Ordering::Greater, false) => (Branch::Failure, false),
                    (Ordering::Equal | Ordering::Greater, true) => return None,
                }
            }
            (Case::Length { len: tested, is_least: true }, Case::Length { len, is_least }) => {
                match (tested.cmp(&len), is_least) {
                    (Ordering::Equal, true) => (Branch::Success, true),
                    (Ordering::Less, _) | (Ordering::Equal, false) => (Branch::Success, false),
                    (Ordering::Greater, false) => (Branch::Failure, false),
                    (Ordering::Greater, true) => return None,
                }
            }
            (Case::Range(tested), Case::Range(range)) => {
                let (tested, range): (&Interval, &Interval) = (interval(tested), interval(range));
                if tested == range {
                    (Branch::Success, true)
                } else if tested.overlaps(range) {
                    return None;
                } else {
                    (Branch::Failure, false)
                }
            }
            (Case::Range(tested), Case::Constant(Compare::Bool | Compare::Integer | Compare::Float, value)) => {
                if interval(tested).contains(known(value).order) {
                    return None;
                }
                (Branch::Failure, false)
            }
            (Case::Constant(Compare::Float, tested), Case::Constant(Compare::Float, value)) => {
                if known(tested).order == known(value).order {
                    (Branch::Success, true)
                } else {
                    (Branch::Failure, false)
                }
            }
            (Case::Constant(how, tested), Case::Constant(as_well, value))
                if how == as_well && matches!(how, Compare::Str | Compare::Bytes | Compare::Other) =>
            {
                if known(tested).constant == known(value).constant {
                    (Branch::Success, true)
                } else {
                    (Branch::Failure, false)
                }
            }
            (Case::Never, _) => (Branch::Success, true),
            _ => return None,
        };
        if is_settled {
            let inner = inner.of(&room.pair_lists);
            let pairs = &mut room.candidates[candidate as usize].pairs;
            pairs.remove(index);
            pairs.extend_from_slice(inner);
            room.sort(candidate);
        }
        Some((branch, order))
    }

    fn perform(&mut self, at: At, remainder: At, place: Place, ty: Ty, test: Case, first_bucket: usize) {
        let tree = self.tree;
        let buckets = &self.matching.buckets[first_bucket..];
        let target = |branch: Branch| {
            buckets.iter().find(|bucket| bucket.branch == branch).map_or(remainder, |bucket| bucket.at)
        };
        let (yes, no) = (target(Branch::Success), target(Branch::Failure));
        let first_case = self.graph.cases.len();
        let values = buckets.iter().filter_map(|bucket| match bucket.branch {
            Branch::Value(value) => Some((value, bucket.at)),
            _ => None,
        });
        self.graph.cases.extend(values);
        let cases = (first_case as u32, (self.graph.cases.len() - first_case) as u32);
        match test {
            Case::Variant(_) => {
                let variants = &mut self.graph.cases[first_case..];
                variants.sort_unstable_by_key(|&(variant, _)| variant);
                for (variant, _) in variants {
                    *variant = self.types.discriminant_of(ty, *variant as u32);
                }
                let number = self.types.discriminant(ty);
                let number = whole(self.graph.local(number, true));
                self.graph.assign(at, number, Value::Discriminant(place));
                self.graph.end(at, Exit::Switch { on: Operand::Move(number), cases, otherwise: no });
            }
            Case::Constant(Compare::Integer, _) => {
                self.graph.end(at, Exit::Switch { on: Operand::Copy(place), cases, otherwise: no });
            }
            Case::Constant(Compare::Bool, _) => self.graph.choose(at, Operand::Copy(place), yes, no),
            Case::Constant(how @ (Compare::Float | Compare::Other), value) => {
                let value = Operand::Constant(tree.knowns[value.index()].constant, None);
                let mut operands = [value, Operand::Copy(place)];
                if how == Compare::Other
                    && let Some(number) = self.types.unlimited(ty)
                {
                    for operand in operands.iter_mut().rev() {
                        let plain = whole(self.graph.local(number, true));
                        self.graph.assign(at, plain, Value::Cast(self.common.transmute, *operand, number));
                        *operand = Operand::Copy(plain);
                    }
                }
                self.compare(at, Operator::Equal, operands, yes, no);
            }
            Case::Constant(Compare::Str, value) => {
                let value = Operand::Constant(tree.knowns[value.index()].constant, None);
                let reference = self.types.reference(ty);
                let reference = whole(self.graph.local(reference, true));
                self.graph.assign(at, reference, Value::Ref(Borrow::Shared, place));
                let callee = self.types.str_equal();
                self.compare_by_call(at, callee, [Operand::Copy(reference), value], true, yes, no);
            }
            Case::Constant(Compare::Bytes, value) => {
                let value = Operand::Constant(tree.knowns[value.index()].constant, None);
                let reference = self.types.reference(ty);
                let reference = whole(self.graph.local(reference, true));
                if self.types.length(ty).is_some() {
                    self.graph.assign(at, reference, Value::Ref(Borrow::Shared, place));
                    let callee = self.types.array_equal(ty);
                    self.compare_by_call(at, callee, [Operand::Copy(reference), value], false, yes, no);
                } else {
                    let Case::Constant(_, known) = test else { unreachable!("it is one") };
                    self.graph.assign(at, reference, Value::Use(value));
                    let bytes = tree.knowns[known.index()].order as u64;
                    self.compare_bytes(at, (place, ty), reference.local, bytes, yes, no);
                }
            }
            Case::Range(interval) => {
                let Interval { ends: [low, high], is_closed, .. } = tree.intervals[interval.index()];
                let value = Operand::Copy(place);
                let between = match (low, high) {
                    (None, _) => at,
                    (_, None) => yes,
                    _ => self.graph.block(),
                };
                if let Some(low) = low {
                    self.compare(at, Operator::LessEqual, [Operand::Constant(low, None), value], between, no);
                }
                if let Some(high) = high {
                    let operator = if is_closed { Operator::LessEqual } else { Operator::Less };
                    self.compare(between, operator, [value, Operand::Constant(high, None)], yes, no);
                }
            }
            Case::Length { len, is_least } => {
                let actual = whole(self.graph.local(self.common.usize, true));
                let length = self.length(at, place, ty);
                self.graph.assign(at, actual, Value::Use(length));
                let wanted = self.usize(at, len);
                let operator = if is_least { Operator::GreaterEqual } else { Operator::Equal };
                self.compare(at, operator, [Operand::Move(actual), Operand::Move(wanted)], yes, no);
            }
            Case::Never => {
                self.graph.look(at, place, Reason::Match);
                self.graph.end(at, Exit::Unreachable);
            }
        }
    }

    fn compare(&mut self, at: At, operator: Operator, operands: [Operand; 2], yes: At, no: At) {
        let result = whole(self.graph.local(self.common.bool, true));
        self.graph.compute(at, result, operator, &operands);
        self.graph.choose(at, Operand::Move(result), yes, no);
    }

    /// A new variable with a number.
    fn usize(&mut self, at: At, number: u64) -> Place {
        let place = whole(self.graph.local(self.common.usize, true));
        let number = self.types.usize(number);
        self.graph.assign(at, place, Value::Use(Operand::Constant(number, None)));
        place
    }

    fn compare_by_call(
        &mut self,
        at: At,
        callee: crate::body::Constant,
        arguments: [Operand; 2],
        may_unwind: bool,
        yes: At,
        no: At,
    ) {
        let result = whole(self.graph.local(self.common.bool, true));
        let target = self.compare_call(at, callee, &arguments, (result, self.common.bool), may_unwind);
        self.graph.choose(target, Operand::Move(result), yes, no);
    }

    fn compare_call(
        &mut self,
        at: At,
        callee: crate::body::Constant,
        arguments: &[Operand],
        to: Target,
        may_unwind: bool,
    ) -> At {
        let target = self.graph.block();
        let arguments = self.graph.operands(arguments);
        let callee = Operand::Constant(callee, None);
        self.graph.end(at, Exit::Call { callee, arguments, destination: to, target, unwind: NONE });
        if may_unwind {
            self.scopes.may_unwind(at);
        }
        target
    }

    /// Compares the bytes of two slices of the same length.
    fn compare_bytes(&mut self, at: At, (place, ty): (Place, Ty), wanted: Local, bytes: u64, yes: At, no: At) {
        let actual = self.pointer_to_bytes(at, place, ty);
        let wanted = self.graph.place(wanted, &[Step::Deref]);
        let wanted = self.pointer_to_bytes(at, wanted, ty);
        let bytes = self.usize(at, bytes);
        let result = whole(self.graph.local(self.common.i32, true));
        let callee = self.types.compare_bytes();
        let arguments = [actual, wanted, bytes].map(Operand::Move);
        let target = self.compare_call(at, callee, &arguments, (result, self.common.i32), false);
        // Zero says that they are equal.
        self.graph.choose(target, Operand::Move(result), no, yes);
    }

    fn pointer_to_bytes(&mut self, at: At, place: Place, ty: Ty) -> Place {
        let pointer = self.types.pointer(ty);
        let pointer = whole(self.graph.local(pointer, true));
        self.graph.assign(at, pointer, Value::Raw(false, place));
        let ty = self.common.byte_pointer;
        let bytes = whole(self.graph.local(ty, true));
        self.graph.assign(at, bytes, Value::Cast(self.common.pointer_to_pointer, Operand::Move(pointer), ty));
        bytes
    }

    // What happens when a pattern fits.

    /// Gives the variables of an arm their values. With a guard and the scope around the `match`, it also tests the guard.
    fn bind_branch(&mut self, leaves: List, first_fake: usize, guard: Option<(ExprId, Scope)>) -> At {
        if leaves.len == 1 {
            return self.bind_leaf(leaves.first, first_fake, guard, true);
        }
        let target = self.graph.block();
        for leaf in leaves.numbers().rev() {
            let end = self.bind_leaf(leaf, first_fake, guard, leaf == leaves.first);
            self.graph.jump(end, target);
        }
        target
    }

    fn bind_leaf(&mut self, leaf: u32, first_fake: usize, guard: Option<(ExprId, Scope)>, ends: bool) -> At {
        let Leaf { before: mut at, otherwise, bindings, ascribed, is_never } = self.matching.leaves[leaf as usize];
        if is_never {
            self.graph.end(at, Exit::Unreachable);
            return self.graph.block();
        }
        for number in ascribed.numbers() {
            let Written { place, written, variance } = self.matching.ascribed[number as usize];
            self.ascribe(at, place, written, variance);
        }
        let Some((guard, around)) = guard else {
            for number in bindings.numbers() {
                self.bind(at, self.matching.bindings[number as usize], ends);
            }
            return at;
        };

        for number in bindings.numbers() {
            let Binding { var, place, by_reference, .. } = self.matching.bindings[number as usize];
            let reference = whole(self.live(at, var, true, true));
            let mut seen = place;
            if let Some(kind) = by_reference {
                seen = whole(self.live(at, var, false, true));
                self.graph.assign(at, seen, Value::Ref(borrow(kind), place));
            }
            self.graph.assign(at, reference, Value::Ref(Borrow::Shared, seen));
        }
        self.enter_guard(bindings, true);
        let fakes = first_fake..self.matching.fakes.len();
        for number in fakes.clone() {
            let Fake { place, is_shallow, local } = self.matching.fakes[number];
            self.graph.assign(at, whole(local), Value::Ref(Borrow::Fake { shallow: is_shallow }, place));
        }
        self.scopes.enter_choice(around);
        self.condition(&mut at, Node::of(guard), None, false);
        let no = self.scopes.leave_choice(self.graph);
        if !ends {
            self.scopes.clear_arm();
        }
        self.enter_guard(bindings, false);
        for number in fakes {
            self.graph.look(at, whole(self.matching.fakes[number].local), Reason::Guard);
        }
        self.graph.jump(no, otherwise);
        for number in bindings.numbers() {
            let Binding { var, by_reference, .. } = self.matching.bindings[number as usize];
            if by_reference.is_none() {
                let reference = self.name(var).guard.expect("the arm has a guard");
                self.graph.look(at, whole(reference), Reason::GuardBinding);
            }
        }
        for number in bindings.numbers() {
            let binding = self.matching.bindings[number as usize];
            if binding.by_reference.is_none() {
                self.bind(at, binding, ends);
            }
        }
        at
    }

    /// In a guard, names stand for what the references to the variables point to.
    fn enter_guard(&mut self, bindings: List, is_in_guard: bool) {
        for number in bindings.numbers() {
            let var = self.matching.bindings[number as usize].var;
            self.name(var).is_in_guard = is_in_guard;
        }
    }

    fn bind(&mut self, at: At, Binding { var, place, ty, by_reference }: Binding, ends: bool) {
        let local = self.live(at, var, false, ends);
        if ends {
            self.end_value(var, local);
        }
        let value = match by_reference {
            None => Value::Use(self.consume(place, ty)),
            Some(kind) => Value::Ref(borrow(kind), place),
        };
        self.graph.assign(at, whole(local), value);
    }
}

impl Graph {
    /// Goes to one block if a `bool` holds and to the other one if not.
    fn choose(&mut self, at: At, on: Operand, yes: At, no: At) {
        let first = self.cases.len() as u32;
        self.cases.push((0, no));
        self.end(at, Exit::Switch { on, cases: (first, 1), otherwise: yes });
    }

    fn false_edge(&mut self, from: At, real: At, imaginary: At) {
        self.end(from, if real == imaginary { Exit::Jump(real) } else { Exit::FalseEdge { real, imaginary } });
    }
}
