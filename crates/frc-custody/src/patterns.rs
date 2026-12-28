//! Whether the patterns of a body fit every value, and which of them no value reaches.
//!
//! The arms of a `match` are the rows of a table, at first with one column. The patterns of a column tell values apart in
//! a few ways: by variant, by range, by length. For each way there is a smaller table with the arms that still fit, and
//! with a column for each part of the value. An arm is reached if it is the first one without a guard that fits some
//! value at the end of all these tables. If no arm is, then a value is left over.
//!
//! This is the algorithm of `rustc`, and so are its rules about types without values, about alternatives, and about ranges
//! that leave a gap or share an end. Its messages, among them the values that are left over, are not here, and neither is
//! the lint `non_exhaustive_omitted_patterns`. Three things are done in another way, and none of them changes an answer:
//!
//! - A column that has only `_` is passed over. Whether its type has values matters only if something is left over, so
//!   the question is asked only then.
//! - The type of a column is the one of its patterns, and not computed from the types of fields.
//! - `let` and parameters with a pattern that fits by its form alone do not get a table.
//!
//! Ported from Rust commit 6f5af70d544a37fcfaffeca6e18b7dd13ba9deaf (MIT or Apache-2.0):
//! `compiler/rustc_pattern_analysis/src/constructor.rs`, `compiler/rustc_pattern_analysis/src/pat.rs`,
//! `compiler/rustc_pattern_analysis/src/rustc.rs`, `compiler/rustc_pattern_analysis/src/usefulness.rs` and
//! `compiler/rustc_mir_build/src/thir/pattern/check_match.rs`.

use crate::body::{Constant, Ty};
use crate::build::Types;
use crate::build::tree::{Borrowing, Compare, ExprId, Kind, Node, PatId, PatKind, Statement, Tree, View};

/// What the values of a type look like to a pattern.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Shape {
    Bool,
    Char,
    Integer {
        bits: u32,
        /// Not for `usize` and `isize`: a program must not rely on their first and last values.
        has_ends: bool,
        is_signed: bool,
    },
    /// An array with its length, or a slice. The length may also depend on a parameter.
    List(Option<u64>),
    /// Also a tuple.
    Struct,
    Union,
    Enum {
        variants: u32,
        /// It is from another crate and may get more variants.
        is_open: bool,
    },
    Reference,
    Never,
    /// Such values can only be compared.
    Other,
}

impl Shape {
    /// The type says itself that there is no value.
    fn is_nothing(self) -> bool {
        matches!(self, Shape::Never | Shape::Enum { variants: 0, is_open: false })
    }
}

/// What the patterns leave over.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Rest {
    Nothing,
    /// Something, but there are no such values.
    Empty,
    Values,
}

/// What Custody asks about the types of patterns.
pub trait Values: Types {
    /// What an `impl Trait` stands for if this body can know it, and otherwise the type itself.
    fn reveal(&mut self, ty: Ty) -> Ty;
    fn shape(&mut self, ty: Ty) -> Shape;
    /// Whether this module sees a type that can have values. It looks through `impl Trait` as [`Values::reveal`] does.
    fn has_values(&mut self, ty: Ty) -> bool;
    /// How many fields a variant has. A struct, tuple or union is its own variant 0.
    fn fields(&mut self, ty: Ty, variant: u32) -> u32;
    /// The same for the type of a field. If this module cannot name the field, the answer is yes.
    fn field_has_values(&mut self, ty: Ty, variant: u32, field: u32) -> bool;
    /// What there is besides these variants of an enum, which are the bits that are set.
    fn rest(&mut self, ty: Ty, seen: &[u64]) -> Rest;
    /// Whether an enum, maybe behind references, has a variant without fields that is called like a variable. The name is
    /// one of [`Tree::names`].
    fn has_variant(&mut self, ty: Ty, name: u32) -> bool;
}

/// What a crate can change.
#[derive(Clone, Copy, Debug)]
pub struct Rules {
    /// The feature `exhaustive_patterns`.
    pub ignores_empty: bool,
    /// See `#![pattern_complexity_limit]`.
    pub limit: usize,
}

/// Something that is wrong with a pattern.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Finding {
    /// A value fits no arm of this `match`.
    LeftOver(ExprId),
    /// A value does not fit the pattern of a `let` or of a parameter.
    MayFail(PatId),
    /// `!` for a type that has values.
    NotNever(PatId),
    /// `x @ y` moves or borrows something twice.
    Conflict(PatId),
    /// Deciding some of the patterns takes more steps than allowed.
    TooLong,
    /// The lint `bindings_with_variant_name`: a variable that was probably meant to be a variant.
    LikeVariant(PatId),
    /// The lint `unreachable_patterns`: no value reaches this arm or alternative.
    NotReached(PatId),
    /// The lint `irrefutable_let_patterns`: a condition that always holds.
    AlwaysFits(PatId),
    /// The lint `overlapping_range_endpoints`.
    SharesEnd(PatId),
    /// The lint `non_contiguous_range_endpoints`: a range that leaves out one value in front of the next one.
    LeavesGap(PatId),
}

impl Finding {
    /// Not only a lint.
    pub fn is_error(self) -> bool {
        use Finding::*;
        matches!(self, LeftOver(_) | MayFail(_) | NotNever(_) | Conflict(_) | TooLong)
    }
}

/// The start of a range, or the first value behind it. The numbers have the order of the values.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum Edge {
    First,
    At(u128),
    Last,
}

impl Edge {
    fn next(self) -> Edge {
        match self {
            Edge::At(order) => order.checked_add(1).map_or(Edge::Last, Edge::At),
            end => end,
        }
    }
}

/// How a pattern, or a part of all values, differs from others in its column.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum Way {
    /// It does not: `_` or a variable.
    Any,
    /// The type has only one way: a reference, struct, tuple or union.
    Only,
    Variant(u32),
    Bool(bool),
    /// Integers and `char`, without the last edge.
    Range(Edge, Edge),
    /// Floating-point numbers.
    Reals {
        ends: [u128; 2],
        is_closed: bool,
    },
    List {
        before: u32,
        after: u32,
        /// It has `..`.
        is_open: bool,
    },
    Text(Constant),
    /// A constant that can only be compared. Nobody knows whether it equals another one.
    Constant(PatId),
    Alternatives,
    /// Whatever no pattern of the column names.
    Rest,
}

impl Way {
    /// Whether values of this kind fit a pattern of the other one.
    fn fits(self, pattern: Way) -> bool {
        match (self, pattern) {
            (_, Way::Any) => true,
            (Way::Rest, _) => false,
            (Way::Range(low, high), Way::Range(first, last)) => first <= low && high <= last,
            (Way::Reals { ends, is_closed }, Way::Reals { ends: around, is_closed: closes }) => {
                around[0] <= ends[0] && (ends[1] < around[1] || ends[1] == around[1] && is_closed == closes)
            }
            (Way::List { before, after, .. }, Way::List { before: first, after: last, is_open }) => {
                let (len, least) = (before + after, first + last);
                least == len || is_open && least < len
            }
            _ => self == pattern,
        }
    }
}

/// A pattern of the present `match`.
#[derive(Clone, Copy, Debug)]
struct Cell {
    way: Way,
    /// Some of [`Patterns::parts`]: patterns inside, or alternatives.
    parts: (u32, u32),
    pat: PatId,
    /// It is an arm or an alternative, and all tables behind it are done.
    is_branch: bool,
    is_reached: bool,
}

/// The cell for everything that a pattern does not mention.
const ANYTHING: u32 = 0;

/// Stands for all ways in [`Patterns::fitting`].
const EVERY: u32 = u32::MAX;

/// From this many pairs of a row and a way on, the rows are sorted by the ways that they fit.
const LARGE: usize = 1 << 10;

#[derive(Clone, Copy, Debug)]
struct Row {
    /// The row of the table before that it comes from.
    parent: u32,
    has_guard: bool,
    /// Without this, a value that reaches the row says nothing new. See `ctor_is_relevant` in `rustc`.
    counts: bool,
    is_reached: bool,
    /// Its first pattern is an arm or an alternative.
    is_branch: bool,
}

/// A part of the value that is matched.
#[derive(Clone, Copy, Debug)]
struct Place {
    part: Part,
    /// It is not behind a reference and not in a union. Then its value is valid if the whole is.
    is_direct: bool,
}

#[derive(Clone, Copy, Debug)]
enum Part {
    Whole,
    Field { of: Ty, variant: u32, field: u32 },
    Element(Ty),
    Target(Ty),
}

/// One of the tables. They lie in the stacks of [`Patterns`].
#[derive(Clone, Copy, Debug)]
struct Table {
    rows: usize,
    len: usize,
    heads: usize,
    columns: usize,
    places: usize,
    /// For each row a set of others that some value fits as well, in words.
    met: usize,
    words: usize,
    /// See [`Row::counts`], here for a value that fits no row.
    counts: bool,
}

/// Memory for the patterns of many bodies.
#[derive(Default)]
pub struct Patterns {
    findings: Vec<Finding>,
    cells: Vec<Cell>,
    /// Which part of a value it is about, and the cell.
    parts: Vec<(u32, u32)>,
    rows: Vec<Row>,
    /// Numbers of cells, row by row.
    heads: Vec<u32>,
    places: Vec<Place>,
    met: Vec<u64>,
    ways: Vec<Way>,
    /// Pairs of a way and a row that fits it, in order, for large tables. See [`Match::sort_rows`].
    fitting: Vec<(u32, u32)>,
    /// The rows that the next table takes over.
    picked: Vec<u32>,
    seen: Vec<u64>,
    edges: Vec<(Edge, i32)>,
    gaps: Vec<Edge>,
}

/// One `match`, `let` or parameter.
struct Match<'m, T> {
    desk: &'m mut Patterns,
    tree: &'m Tree,
    types: &'m mut T,
    rules: Rules,
    /// The type of the value.
    ty: Ty,
    value: Option<ExprId>,
    /// Whether the value is certainly valid, as soon as that matters.
    is_valid: Option<bool>,
    has_alternatives: bool,
    /// Ranges could share an end.
    ranges: u32,
    /// A range could leave a gap.
    has_half_open: bool,
    steps: usize,
}

impl Patterns {
    /// Looks at all patterns of a body. The findings are in order, and each is there once.
    pub fn check<T: Values>(&mut self, tree: &Tree, types: &mut T, rules: Rules) -> &[Finding] {
        self.findings.clear();
        for (number, pat) in (0..).zip(&tree.pats) {
            let id = PatId(number);
            match pat.kind {
                PatKind::Bind { inner: Some(inner), ty, by_reference, .. }
                    if has_conflict(tree, types, inner, ty, by_reference) =>
                {
                    self.findings.push(Finding::Conflict(id));
                }
                PatKind::Bind { inner: None, var, ty, by_reference: None, is_mutable: false, .. }
                    if types.has_variant(ty, tree.names[var.index()]) =>
                {
                    self.findings.push(Finding::LikeVariant(id));
                }
                PatKind::Never if types.has_values(pat.ty) => self.findings.push(Finding::NotNever(id)),
                _ => {}
            }
        }
        let mut always = false;
        for (number, expr) in (0..).zip(&tree.exprs) {
            match expr.kind {
                Kind::Match { value, arms, is_quiet } => {
                    let arms = arms.of(&tree.arms);
                    if arms.iter().any(|arm| self.is_wrong(tree, arm.pat)) {
                        continue;
                    }
                    let mut one = Match::new(self, tree, types, rules, tree.type_of(value), Some(value));
                    let table = one.table(arms.iter().map(|arm| (arm.pat, arm.guard.is_some())));
                    if one.run(table, !is_quiet) == Some(false) {
                        self.findings.push(Finding::LeftOver(ExprId(number)));
                    }
                }
                Kind::Let(pat, value) if self.fits(tree, types, rules, pat, Some(value), true) == Some(true) => {
                    self.findings.push(Finding::AlwaysFits(pat));
                    always = true;
                }
                _ => {}
            }
        }
        if always {
            self.forget_chains(tree);
        }
        for statement in &tree.statements {
            if let Statement::Let { pat, value, otherwise, .. } = *statement {
                let is_condition = otherwise.is_some();
                if !is_condition && fits_by_form(tree, pat) {
                    continue;
                }
                match (self.fits(tree, types, rules, pat, value, is_condition), is_condition) {
                    (Some(true), true) => self.findings.push(Finding::AlwaysFits(pat)),
                    (Some(false), false) => self.findings.push(Finding::MayFail(pat)),
                    _ => {}
                }
            }
        }
        for pat in tree.parameters.iter().filter_map(|parameter| parameter.pat) {
            if !fits_by_form(tree, pat) && self.fits(tree, types, rules, pat, None, false) == Some(false) {
                self.findings.push(Finding::MayFail(pat));
            }
        }
        self.findings.sort_unstable();
        self.findings.dedup();
        &self.findings
    }

    /// `rustc` gives up on patterns with a wrong `!` inside.
    fn is_wrong(&self, tree: &Tree, pat: PatId) -> bool {
        if !self.findings.iter().any(|finding| matches!(finding, Finding::NotNever(_))) {
            return false;
        }
        let mut is_wrong = false;
        each(tree, pat, &mut |id| is_wrong |= self.findings.contains(&Finding::NotNever(id)));
        is_wrong
    }

    /// Whether every value fits a single pattern. Nothing if there is a worse problem. It may also find alternatives that
    /// nothing reaches.
    fn fits<T: Values>(
        &mut self,
        tree: &Tree,
        types: &mut T,
        rules: Rules,
        pat: PatId,
        value: Option<ExprId>,
        is_condition: bool,
    ) -> Option<bool> {
        if self.is_wrong(tree, pat) {
            return None;
        }
        let mut one = Match::new(self, tree, types, rules, tree.pat(pat).ty, value);
        let table = one.table([(pat, false)].into_iter());
        one.run(table, is_condition)
    }

    /// One condition of several with `&&` may always hold.
    fn forget_chains(&mut self, tree: &Tree) {
        for expr in &tree.exprs {
            let Kind::Logical { is_and: true, left, right } = expr.kind else { continue };
            for mut side in [left, right] {
                while let Kind::Group(inner) = tree.expr(side).kind {
                    side = inner;
                }
                if let Kind::Let(pat, _) = tree.expr(side).kind {
                    self.findings.retain(|finding| *finding != Finding::AlwaysFits(pat));
                }
            }
        }
    }
}

/// Calls something for a pattern and all patterns inside.
fn each(tree: &Tree, id: PatId, act: &mut impl FnMut(PatId)) {
    act(id);
    match tree.pat(id).kind {
        PatKind::Wild | PatKind::Never | PatKind::Constant(..) | PatKind::Range(_) => {}
        PatKind::Bind { inner, .. } => inner.into_iter().for_each(|inner| each(tree, inner, act)),
        PatKind::Variant(_, fields) | PatKind::Fields(fields) => {
            fields.of(&tree.pat_fields).iter().for_each(|&(_, pat)| each(tree, pat, act));
        }
        PatKind::Deref { inner, .. } => each(tree, inner, act),
        PatKind::Slice { before, middle, after, .. } => {
            before.of(&tree.pat_list).iter().for_each(|&pat| each(tree, pat, act));
            middle.flatten().into_iter().for_each(|pat| each(tree, pat, act));
            after.of(&tree.pat_list).iter().for_each(|&pat| each(tree, pat, act));
        }
        PatKind::Or(pats) => pats.of(&tree.pat_list).iter().for_each(|&pat| each(tree, pat, act)),
    }
}

/// See `check_borrow_conflicts_in_at_patterns` in `rustc`.
fn has_conflict<T: Values>(tree: &Tree, types: &mut T, inner: PatId, ty: Ty, how: Option<Borrowing>) -> bool {
    if how.is_none() && types.is_copy(ty) {
        return false;
    }
    let mut has_conflict = false;
    each(tree, inner, &mut |id| {
        let PatKind::Bind { ty, by_reference, .. } = tree.pat(id).kind else { return };
        has_conflict |= match (how, by_reference) {
            (None, inside) => inside.is_some(),
            (Some(_), None) => !types.is_copy(ty),
            (Some(outside), Some(inside)) => outside != Borrowing::Shared || inside != Borrowing::Shared,
        };
    });
    has_conflict
}

/// Whether nothing in a pattern can fail, whatever its type is.
fn fits_by_form(tree: &Tree, id: PatId) -> bool {
    match tree.pat(id).kind {
        PatKind::Wild => true,
        PatKind::Bind { inner, .. } => inner.is_none_or(|inner| fits_by_form(tree, inner)),
        PatKind::Fields(fields) => fields.of(&tree.pat_fields).iter().all(|&(_, pat)| fits_by_form(tree, pat)),
        PatKind::Deref { inner, .. } => fits_by_form(tree, inner),
        _ => false,
    }
}

impl<'m, T: Values> Match<'m, T> {
    fn new(
        desk: &'m mut Patterns,
        tree: &'m Tree,
        types: &'m mut T,
        rules: Rules,
        ty: Ty,
        value: Option<ExprId>,
    ) -> Self {
        desk.cells.clear();
        desk.parts.clear();
        let nothing = PatId(u32::MAX);
        desk.cells.push(Cell { way: Way::Any, parts: (0, 0), pat: nothing, is_branch: false, is_reached: false });
        let ty = types.reveal(ty);
        Match {
            desk,
            tree,
            types,
            rules,
            ty,
            value,
            is_valid: None,
            has_alternatives: false,
            ranges: 0,
            has_half_open: false,
            steps: 0,
        }
    }

    /// The first table, from the pattern of each arm and whether it has a guard.
    fn table(&mut self, arms: impl Iterator<Item = (PatId, bool)>) -> Table {
        self.desk.rows.clear();
        self.desk.heads.clear();
        self.desk.places.clear();
        self.desk.met.clear();
        for (parent, (pat, has_guard)) in (0..).zip(arms) {
            let cell = self.cell(pat);
            self.desk.heads.push(cell);
            self.desk.rows.push(Row { parent, has_guard, counts: true, is_reached: false, is_branch: true });
        }
        self.desk.places.push(Place { part: Part::Whole, is_direct: true });
        let len = self.desk.rows.len();
        let mut table = Table { rows: 0, len, heads: 0, columns: 1, places: 0, met: 0, words: 0, counts: true };
        self.meet(&mut table);
        table
    }

    /// Whether every value fits some arm, unless that takes too long. Adds what else there is to say, about whole arms only
    /// if somebody wants to know.
    fn run(&mut self, table: Table, tells_arms: bool) -> Option<bool> {
        let is_left_over = self.cover(table);
        if self.steps > self.rules.limit {
            self.desk.findings.push(Finding::TooLong);
            return None;
        }
        for row in 0..table.len {
            let cell = self.desk.heads[row];
            let Cell { is_reached, pat, .. } = self.desk.cells[cell as usize];
            if !is_reached {
                if tells_arms {
                    self.desk.findings.push(Finding::NotReached(pat));
                }
            } else if self.has_alternatives {
                self.find_not_reached(cell);
            }
        }
        Some(!is_left_over)
    }

    fn find_not_reached(&mut self, cell: u32) {
        let Cell { is_branch, is_reached, pat, parts, .. } = self.desk.cells[cell as usize];
        if is_branch && !is_reached {
            self.desk.findings.push(Finding::NotReached(pat));
            return;
        }
        for part in parts.0..parts.0 + parts.1 {
            self.find_not_reached(self.desk.parts[part as usize].1);
        }
    }

    // From patterns to cells.

    fn cell(&mut self, id: PatId) -> u32 {
        let tree = self.tree;
        let pat = tree.pat(id);
        let single = |order| Way::Range(Edge::At(order), Edge::At(order).next());
        let (way, parts) = match pat.kind {
            PatKind::Bind { inner: Some(inner), .. } => return self.cell(inner),
            PatKind::Wild | PatKind::Never | PatKind::Bind { .. } => (Way::Any, (0, 0)),
            PatKind::Deref { inner, .. } => (Way::Only, self.parts([(0, inner)].into_iter())),
            PatKind::Variant(variant, fields) => {
                (Way::Variant(variant), self.parts(fields.of(&tree.pat_fields).iter().copied()))
            }
            PatKind::Fields(fields) => (Way::Only, self.parts(fields.of(&tree.pat_fields).iter().copied())),
            PatKind::Constant(compare, known) => {
                let known = tree.knowns[known.index()];
                let way = match compare {
                    Compare::Bool => Way::Bool(known.bits != 0),
                    Compare::Integer => single(known.order),
                    Compare::Float => Way::Reals { ends: [known.order; 2], is_closed: true },
                    Compare::Str => Way::Text(known.constant),
                    Compare::Bytes | Compare::Other => Way::Constant(id),
                };
                (way, (0, 0))
            }
            PatKind::Range(interval) => {
                let interval = &tree.intervals[interval.index()];
                let ty = self.types.reveal(pat.ty);
                let way = if matches!(self.types.shape(ty), Shape::Integer { .. } | Shape::Char) {
                    let [low, high] = interval.ends;
                    let first = low.map_or(Edge::First, |_| Edge::At(interval.order[0]));
                    let last = high.map_or(Edge::Last, |_| Edge::At(interval.order[1]));
                    self.has_half_open |= !interval.is_closed;
                    let last = if interval.is_closed { last.next() } else { last };
                    self.ranges += u32::from(first.next() != last);
                    Way::Range(first, last)
                } else {
                    Way::Reals { ends: interval.order, is_closed: interval.is_closed }
                };
                (way, (0, 0))
            }
            PatKind::Slice { before, middle, after, .. } => {
                let ty = self.types.reveal(pat.ty);
                let all = before.of(&tree.pat_list).iter().chain(after.of(&tree.pat_list));
                let parts = self.parts((0..).zip(all.copied()));
                let (before, after) = (before.len, after.len);
                let is_whole = self.types.shape(ty) == Shape::List(Some(u64::from(before + after)));
                (Way::List { before, after, is_open: middle.is_some() && !is_whole }, parts)
            }
            PatKind::Or(_) => {
                self.has_alternatives = true;
                let mut all = Vec::new();
                alternatives(tree, id, &mut all);
                (Way::Alternatives, self.parts((0..).zip(all)))
            }
        };
        self.desk.cells.push(Cell { way, parts, pat: id, is_branch: false, is_reached: false });
        self.desk.cells.len() as u32 - 1
    }

    fn parts(&mut self, pats: impl Iterator<Item = (u32, PatId)> + Clone) -> (u32, u32) {
        let first = self.desk.parts.len();
        self.desk.parts.extend(pats.clone().map(|(number, _)| (number, ANYTHING)));
        let len = self.desk.parts.len() - first;
        for (slot, (_, pat)) in (first..).zip(pats) {
            let cell = self.cell(pat);
            self.desk.parts[slot].1 = cell;
        }
        (first as u32, len as u32)
    }

    // What the program and the types say about values.

    /// See `is_known_valid_scrutinee` in `rustc`: whatever is behind a pointer or in a union may be invalid.
    fn is_valid(&mut self, place: Place) -> bool {
        if !place.is_direct {
            return false;
        }
        if let Some(is_valid) = self.is_valid {
            return is_valid;
        }
        let is_valid = self.value.is_none_or(|value| self.find_whether_valid(value));
        self.is_valid = Some(is_valid);
        is_valid
    }

    fn find_whether_valid(&mut self, value: ExprId) -> bool {
        let mut node = Node::of(value);
        loop {
            node = match self.tree.view(node) {
                View::Deref(_) => return false,
                View::Scope(inner) | View::NeverToAny(inner) | View::Pointer(_, inner) | View::Ascribed(_, inner) => {
                    inner
                }
                View::Is(Kind::Deref(_)) => return false,
                View::Is(Kind::Field(on, _)) => {
                    let ty = self.types.reveal(self.tree.type_of(on));
                    if self.types.shape(ty) == Shape::Union {
                        return false;
                    }
                    Node::of(on)
                }
                View::Is(Kind::Group(on) | Kind::Index(on, _) | Kind::Cast(_, on, _)) => Node::of(on),
                _ => return true,
            }
        }
    }

    fn has_values(&mut self, place: Place) -> bool {
        match place.part {
            Part::Whole => self.types.has_values(self.ty),
            Part::Field { of, variant, field } => self.types.field_has_values(of, variant, field),
            Part::Element(of) => {
                let element = self.types.element(of);
                self.types.has_values(element)
            }
            Part::Target(of) => {
                let target = self.types.behind(of);
                self.types.has_values(target)
            }
        }
    }

    /// `match` on a type that says itself that it has no values needs no arm.
    fn is_nothing(&mut self, place: Place) -> bool {
        matches!(place.part, Part::Whole) && self.types.shape(self.ty).is_nothing()
    }

    /// Nothing reaches an arm here, because the type has no values.
    fn is_never_reached(&mut self, place: Place) -> bool {
        let is_nothing = self.is_nothing(place);
        (is_nothing || self.rules.ignores_empty) && self.is_valid(place) && (is_nothing || !self.has_values(place))
    }

    /// An arm for what is left over can be missing, because the type has no values.
    fn can_be_missing(&mut self, place: Place) -> bool {
        (self.rules.ignores_empty || self.is_nothing(place) || self.is_valid(place)) && !self.has_values(place)
    }

    // Tables.

    fn meet(&mut self, table: &mut Table) {
        table.met = self.desk.met.len();
        if self.ranges > 1 {
            table.words = table.len.div_ceil(64);
            self.desk.met.resize(table.met + table.len * table.words, 0);
        }
    }

    fn head(&self, table: &Table, row: usize, column: usize) -> &Cell {
        &self.desk.cells[self.desk.heads[table.heads + row * table.columns + column] as usize]
    }

    /// Whether a value fits no row. Notes in each row whether a value reaches it.
    fn cover(&mut self, table: Table) -> bool {
        let rows = table.rows..table.rows + table.len;
        if self.steps > self.rules.limit || !table.counts && !self.desk.rows[rows.clone()].iter().any(|row| row.counts)
        {
            return false;
        }
        let mut column = 0;
        let mut is_left_over = loop {
            if column == table.columns {
                break self.finish(&table);
            }
            let mut way = Way::Any;
            let mut pat = PatId(0);
            for row in 0..table.len {
                let head = self.head(&table, row, column);
                match head.way {
                    Way::Any => {}
                    Way::Alternatives => {
                        way = Way::Alternatives;
                        break;
                    }
                    other => (way, pat) = (other, head.pat),
                }
            }
            match way {
                Way::Alternatives => break self.expand(&table, column),
                Way::Any => {
                    let place = self.desk.places[table.places + column];
                    if self.is_never_reached(place) {
                        break false;
                    }
                }
                _ => {
                    let ty = self.types.reveal(self.tree.pat(pat).ty);
                    break self.split(&table, column, ty);
                }
            }
            column += 1;
        };
        // The columns that were passed over.
        for passed in 0..column {
            let place = self.desk.places[table.places + passed];
            is_left_over = is_left_over && !self.can_be_missing(place);
        }
        for (n, row) in rows.enumerate() {
            let Row { is_branch, is_reached, .. } = self.desk.rows[row];
            if is_branch {
                let head = self.desk.heads[table.heads + n * table.columns];
                let cell = &mut self.desk.cells[head as usize];
                cell.is_branch = true;
                cell.is_reached |= is_reached;
            }
        }
        is_left_over
    }

    /// Without columns, all rows fit the same values.
    fn finish(&mut self, table: &Table) -> bool {
        self.steps += table.len;
        let mut is_open = true;
        for n in 0..table.len {
            let row = &mut self.desk.rows[table.rows + n];
            row.is_reached = is_open;
            is_open &= row.has_guard;
            for before in (0..n).take_while(|_| table.words > 0) {
                self.desk.met[table.met + n * table.words + before / 64] |= 1 << (before % 64);
            }
        }
        is_open && table.counts
    }

    /// Gives each alternative a row of its own.
    fn expand(&mut self, table: &Table, column: usize) -> bool {
        let desk = &mut *self.desk;
        let (rows, heads) = (desk.rows.len(), desk.heads.len());
        for n in 0..table.len {
            let start = table.heads + n * table.columns;
            let behind = start + column + 1..start + table.columns;
            let head = desk.heads[start + column];
            let row = Row { parent: n as u32, is_reached: false, is_branch: false, ..desk.rows[table.rows + n] };
            let cell = desk.cells[head as usize];
            if cell.way == Way::Alternatives {
                for part in cell.parts.0..cell.parts.0 + cell.parts.1 {
                    desk.heads.push(desk.parts[part as usize].1);
                    desk.heads.extend_from_within(behind.clone());
                    desk.rows.push(Row { is_branch: true, ..row });
                }
            } else {
                desk.heads.push(head);
                desk.heads.extend_from_within(behind);
                desk.rows.push(row);
            }
        }
        let len = desk.rows.len() - rows;
        let (columns, places) = (table.columns - column, table.places + column);
        let mut inner = Table { rows, len, heads, columns, places, met: 0, words: 0, counts: table.counts };
        self.meet(&mut inner);
        let is_left_over = self.cover(inner);
        self.give_back(table, &inner);
        is_left_over
    }

    /// Tells the rows of a table what was found out in a smaller one, which is no longer needed then.
    fn give_back(&mut self, table: &Table, inner: &Table) {
        let desk = &mut *self.desk;
        for n in 0..inner.len {
            let Row { parent, is_reached, .. } = desk.rows[inner.rows + n];
            let parent = parent as usize;
            desk.rows[table.rows + parent].is_reached |= is_reached;
            for other in (0..n).take_while(|_| inner.words > 0) {
                let is_met = desk.met[inner.met + n * inner.words + other / 64] >> (other % 64) & 1 == 1;
                let other = desk.rows[inner.rows + other].parent as usize;
                if is_met && other != parent {
                    desk.met[table.met + parent * table.words + other / 64] |= 1 << (other % 64);
                }
            }
        }
        desk.rows.truncate(inner.rows);
        desk.heads.truncate(inner.heads);
        desk.met.truncate(inner.met);
    }

    /// Goes through the ways in which the patterns of a column differ.
    fn split(&mut self, table: &Table, column: usize, ty: Ty) -> bool {
        let shape = self.types.shape(ty);
        let (first, gaps) = (self.desk.ways.len(), self.desk.gaps.len());
        let rest = self.find_ways(table, column, ty, shape);
        let place = self.desk.places[table.places + column];
        let is_empty = rest == Rest::Empty;
        let is_valid = is_empty && self.is_valid(place);
        let is_complete = rest == Rest::Nothing || is_empty && (is_valid || self.rules.ignores_empty);
        let mut is_left_over = false;
        let ways = first..self.desk.ways.len();
        let is_named = !ways.is_empty() || matches!(place.part, Part::Whole);
        let is_large = table.len * ways.len() >= LARGE;
        let fitting = self.desk.fitting.len();
        if is_large {
            self.sort_rows(table, column, first);
        }
        for n in ways {
            let way = self.desk.ways[n];
            if is_large {
                self.pick_sorted(fitting, (n - first) as u32);
            } else {
                self.pick(table, column, way);
            }
            is_left_over |= self.specialize(table, column, ty, shape, way, is_complete);
        }
        self.desk.fitting.truncate(fitting);
        if rest != Rest::Nothing && !(is_valid && self.rules.ignores_empty) {
            self.pick(table, column, Way::Rest);
            is_left_over |= self.specialize(table, column, ty, shape, Way::Rest, true) && !is_complete;
        }
        if is_named {
            for n in gaps..self.desk.gaps.len() {
                self.find_gaps(table, column, self.desk.gaps[n]);
            }
        }
        self.desk.ways.truncate(first);
        self.desk.gaps.truncate(gaps);
        is_left_over
    }

    /// Picks the rows that fit some values.
    fn pick(&mut self, table: &Table, column: usize, way: Way) {
        let mut picked = std::mem::take(&mut self.desk.picked);
        picked.clear();
        picked.extend((0..table.len as u32).filter(|&row| way.fits(self.head(table, row as usize, column).way)));
        self.desk.picked = picked;
    }

    /// The same for the way with this number, from the pairs of [`Match::sort_rows`].
    fn pick_sorted(&mut self, fitting: usize, number: u32) {
        let Patterns { fitting: all, picked, .. } = &mut *self.desk;
        let all = &all[fitting..];
        picked.clear();
        for number in [number, EVERY] {
            let start = all.partition_point(|pair| pair.0 < number);
            picked.extend(all[start..].iter().take_while(|pair| pair.0 == number).map(|pair| pair.1));
        }
        picked.sort_unstable();
    }

    /// Finds all rows for all ways at once, and puts the ways in order. Comparing every row with every way took 0.4 s for
    /// a `match` with 5,199 strings among the tests of `rustc`.
    fn sort_rows(&mut self, table: &Table, column: usize, first: usize) {
        let Patterns { ways, fitting, cells, heads, .. } = &mut *self.desk;
        let start = fitting.len();
        let ways = &mut ways[first..];
        ways.sort_unstable();
        for row in 0..table.len {
            let head = cells[heads[table.heads + row * table.columns + column] as usize].way;
            let add = |way: usize| fitting.push((way as u32, row as u32));
            match head {
                Way::Any => fitting.push((EVERY, row as u32)),
                Way::Range(low, _) => {
                    // The ways are parts of the ranges, so those inside of one follow each other.
                    let start = ways.partition_point(|way| *way < Way::Range(low, Edge::First));
                    (start..ways.len()).take_while(|&way| ways[way].fits(head)).for_each(add);
                }
                Way::Reals { .. } | Way::List { .. } => {
                    (0..ways.len()).filter(|&way| ways[way].fits(head)).for_each(add);
                }
                _ => ways.binary_search(&head).into_iter().for_each(add),
            }
        }
        fitting[start..].sort_unstable();
    }

    /// Leaves each of the last ways only once.
    fn drop_copies(&mut self, first: usize) {
        let ways = &mut self.desk.ways;
        ways[first..].sort_unstable();
        let mut kept = first;
        for n in first..ways.len() {
            if n == first || ways[n] != ways[kept - 1] {
                ways[kept] = ways[n];
                kept += 1;
            }
        }
        ways.truncate(kept);
    }

    /// Adds the ways in which the patterns of a column differ, and says what they leave over.
    fn find_ways(&mut self, table: &Table, column: usize, ty: Ty, shape: Shape) -> Rest {
        let first = self.desk.ways.len();
        for row in 0..table.len {
            let way = self.head(table, row, column).way;
            if let Way::Constant(_) = way {
                self.desk.ways.push(way);
            }
        }
        self.drop_copies(first);
        match shape {
            Shape::Bool => {
                let mut rest = Rest::Nothing;
                for value in [true, false] {
                    let way = Way::Bool(value);
                    if (0..table.len).any(|row| self.head(table, row, column).way == way) {
                        self.desk.ways.push(way);
                    } else {
                        rest = Rest::Values;
                    }
                }
                rest
            }
            Shape::Char => {
                let is_complete = self.find_ranges(table, column, Edge::At(0), Edge::At(0xD800));
                let is_also = self.find_ranges(table, column, Edge::At(0xE000), Edge::At(0x11_0000));
                if is_complete && is_also { Rest::Nothing } else { Rest::Values }
            }
            Shape::Integer { bits, has_ends, is_signed } => {
                let low = if has_ends || !is_signed { Edge::At(0) } else { Edge::First };
                let high = if has_ends { 1_u128.checked_shl(bits).map_or(Edge::Last, Edge::At) } else { Edge::Last };
                if self.find_ranges(table, column, low, high) { Rest::Nothing } else { Rest::Values }
            }
            Shape::List(len) => self.find_lengths(table, column, ty, len),
            Shape::Struct | Shape::Union | Shape::Reference => {
                if (0..table.len).any(|row| self.head(table, row, column).way == Way::Only) {
                    self.desk.ways.push(Way::Only);
                    Rest::Nothing
                } else if self.types.has_values(ty) {
                    Rest::Values
                } else {
                    Rest::Empty
                }
            }
            Shape::Enum { variants, is_open } => {
                let mut seen = std::mem::take(&mut self.desk.seen);
                seen.clear();
                seen.resize(variants.div_ceil(64) as usize, 0);
                let mut number = 0;
                for row in 0..table.len {
                    let way = self.head(table, row, column).way;
                    if let Way::Variant(variant) = way {
                        let (word, bit) = (&mut seen[variant as usize / 64], 1 << (variant % 64));
                        if *word & bit == 0 {
                            *word |= bit;
                            number += 1;
                            self.desk.ways.push(way);
                        }
                    }
                }
                let rest = if is_open {
                    Rest::Values
                } else if number == variants {
                    Rest::Nothing
                } else {
                    self.types.rest(ty, &seen)
                };
                self.desk.seen = seen;
                rest
            }
            Shape::Never => Rest::Empty,
            Shape::Other => {
                for row in 0..table.len {
                    let way = self.head(table, row, column).way;
                    if !matches!(way, Way::Any | Way::Constant(_)) {
                        self.desk.ways.push(way);
                    }
                }
                self.drop_copies(first);
                Rest::Values
            }
        }
    }

    /// Cuts a range at the ends of all others in the column. Says whether they cover it.
    fn find_ranges(&mut self, table: &Table, column: usize, low: Edge, high: Edge) -> bool {
        let mut edges = std::mem::take(&mut self.desk.edges);
        edges.clear();
        for row in 0..table.len {
            if let Way::Range(first, last) = self.head(table, row, column).way
                && first < high
                && low < last
            {
                edges.extend([(first.max(low), 1), (last.min(high), -1)]);
            }
        }
        edges.sort_unstable();
        edges.push((high, 0));
        let (mut start, mut open, mut is_complete) = (low, 0, true);
        for &(edge, change) in &edges {
            if start != edge {
                if open > 0 {
                    self.desk.ways.push(Way::Range(start, edge));
                } else {
                    is_complete = false;
                    if self.has_half_open && start.next() == edge {
                        self.desk.gaps.push(start);
                    }
                }
            }
            start = edge;
            open += change;
        }
        self.desk.edges = edges;
        is_complete
    }

    /// See `Slice::split` in `rustc`: from some length on, all lengths behave in the same way.
    fn find_lengths(&mut self, table: &Table, column: usize, ty: Ty, len: Option<u64>) -> Rest {
        let (mut most_before, mut most_after, mut longest, mut least_open) = (0, 0, 0, u32::MAX);
        for row in 0..table.len {
            if let Way::List { before, after, is_open } = self.head(table, row, column).way {
                if is_open {
                    most_before = most_before.max(before);
                    most_after = most_after.max(after);
                    least_open = least_open.min(before + after);
                } else {
                    longest = longest.max(before + after);
                }
            }
        }
        // One more element than in any pattern without `..`.
        most_before += (longest + 1).saturating_sub(most_before + most_after);
        let least = most_before + most_after;
        let last = match len {
            Some(len) if u64::from(least) >= len => Way::List { before: len as u32, after: 0, is_open: false },
            _ => Way::List { before: most_before, after: most_after, is_open: true },
        };
        let shorter = if len.is_some() { 0 } else { least };
        let mut rest = Rest::Nothing;
        for way in (0..shorter).map(|len| Way::List { before: len, after: 0, is_open: false }).chain([last]) {
            let Way::List { before, after, .. } = way else { continue };
            let len = before + after;
            let has_len = |row| {
                let head = self.head(table, row, column).way;
                matches!(head, Way::List { before, after, is_open: false } if before + after == len)
            };
            if least_open <= len || (0..table.len).any(has_len) {
                self.desk.ways.push(way);
            } else if rest != Rest::Values {
                let element = self.types.element(ty);
                rest = if len == 0 || self.types.has_values(element) { Rest::Values } else { Rest::Empty };
            }
        }
        rest
    }

    /// The table for some of the values of a column. It has only the rows that were picked, and each part of these values
    /// gets a column.
    fn specialize(&mut self, table: &Table, column: usize, ty: Ty, shape: Shape, way: Way, counts: bool) -> bool {
        let desk = &mut *self.desk;
        let (rows, heads, places) = (desk.rows.len(), desk.heads.len(), desk.places.len());
        let is_direct = desk.places[table.places + column].is_direct;
        match way {
            Way::Only if shape == Shape::Reference => {
                desk.places.push(Place { part: Part::Target(ty), is_direct: false });
            }
            Way::Only | Way::Variant(_) => {
                let variant = if let Way::Variant(variant) = way { variant } else { 0 };
                let is_direct = is_direct && shape != Shape::Union;
                let part = |field| Part::Field { of: ty, variant, field };
                let fields = 0..self.types.fields(ty, variant);
                desk.places.extend(fields.map(|field| Place { part: part(field), is_direct }));
            }
            Way::List { before, after, .. } => {
                desk.places.extend((0..before + after).map(|_| Place { part: Part::Element(ty), is_direct }));
            }
            _ => {}
        }
        let inside = desk.places.len() - places;
        desk.places.extend_from_within(table.places + column + 1..table.places + table.columns);
        for &n in &desk.picked {
            let start = table.heads + n as usize * table.columns;
            let cell = desk.cells[desk.heads[start + column] as usize];
            let row = desk.rows[table.rows + n as usize];
            let counts = row.counts && (cell.way != Way::Any || counts);
            desk.rows.push(Row { parent: n, counts, is_reached: false, is_branch: false, ..row });
            let slots = desk.heads.len();
            desk.heads.resize(slots + inside, ANYTHING);
            for part in cell.parts.0..cell.parts.0 + cell.parts.1 {
                let (mut number, inner) = desk.parts[part as usize];
                if let Way::List { before, after, is_open: true } = cell.way
                    && number >= before
                {
                    // Those behind `..` count from the end.
                    number += inside as u32 - (before + after);
                }
                desk.heads[slots + number as usize] = inner;
            }
            desk.heads.extend_from_within(start + column + 1..start + table.columns);
        }
        let len = desk.rows.len() - rows;
        let columns = desk.places.len() - places;
        let counts = table.counts && counts;
        let mut inner = Table { rows, len, heads, columns, places, met: 0, words: 0, counts };
        self.meet(&mut inner);
        let is_left_over = self.cover(inner);
        if let Way::Range(low, high) = way
            && low.next() == high
            && inner.words > 0
        {
            self.find_shared(table, column, &inner, low);
        }
        self.give_back(table, &inner);
        self.desk.places.truncate(places);
        is_left_over
    }

    /// One range ends with a value and another one starts with it, and some value fits both rows.
    fn find_shared(&mut self, table: &Table, column: usize, inner: &Table, value: Edge) {
        // The rows whose range ends there, and those whose range starts there.
        let (mut ending, mut starting) = (Vec::new(), Vec::new());
        for n in 0..inner.len {
            let parent = self.desk.rows[inner.rows + n].parent as usize;
            let head = *self.head(table, parent, column);
            let Way::Range(first, last) = head.way else { continue };
            if first.next() == last {
                continue;
            }
            let (others, own) = if first == value {
                (&ending, &mut starting)
            } else if last == value.next() {
                (&starting, &mut ending)
            } else {
                continue;
            };
            let met = &self.desk.met[inner.met + n * inner.words..][..inner.words];
            if others.iter().any(|&other: &usize| met[other / 64] >> (other % 64) & 1 == 1) {
                self.desk.findings.push(Finding::SharesEnd(head.pat));
            }
            own.push(n);
        }
    }

    /// Finds the ranges that end in front of a value that no pattern has.
    fn find_gaps(&mut self, table: &Table, column: usize, gap: Edge) {
        for row in 0..table.len {
            let head = *self.head(table, row, column);
            if let Way::Range(_, last) = head.way
                && last == gap
                && let PatKind::Range(interval) = self.tree.pat(head.pat).kind
                && !self.tree.intervals[interval.index()].is_closed
            {
                self.desk.findings.push(Finding::LeavesGap(head.pat));
            }
        }
    }
}

/// `a | (b | c)` has three alternatives.
fn alternatives(tree: &Tree, id: PatId, all: &mut Vec<PatId>) {
    if let PatKind::Or(pats) = tree.pat(id).kind {
        pats.of(&tree.pat_list).iter().for_each(|&pat| alternatives(tree, pat, all));
    } else {
        all.push(id);
    }
}
