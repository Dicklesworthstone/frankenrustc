//! Random patterns of small types. What Custody finds is compared with what comes out if every value is tried.
//!
//! The comparison with rustc is in `crates/frc-igor/tests/bodies.rs`. That one also covers places that may hold invalid
//! values, and the lints about the ends of ranges, about which values alone do not tell.

use std::collections::BTreeSet;

use frc_custody::body::{Constant, Ty};
use frc_custody::build::tree::{
    Arm, Compare, Expr, ExprId, Interval, IntervalId, Kind, Known, KnownId, List, Pat, PatId, PatKind, Tree, Var,
};
use frc_custody::build::{Common, Length, Limits, Shift, Type, Types};
use frc_custody::patterns::{Finding, Patterns, Rest, Rules, Shape, Values};

enum Sort {
    Bool,
    /// With so many bits.
    Number(u32),
    /// Like `usize`: there is a value behind all that a program names.
    Size,
    /// The same for texts.
    Text,
    Struct(Vec<u32>),
    Enum(Vec<Vec<u32>>),
    /// Of values of a type. Without a length it is a slice.
    List(u32, Option<u32>),
}

/// Everything that a program can name in a [`Sort::Size`] or [`Sort::Text`] is smaller.
const MOST: u32 = 8;
/// No pattern of a slice names more elements in front of `..`, behind it, or without it.
const LONGEST: u32 = 2;

#[derive(Clone, PartialEq, Debug)]
enum Value {
    Number(u32),
    /// The number of the variant, or 0, and the fields or elements.
    Parts(u32, Vec<Value>),
}

struct World {
    sorts: Vec<Sort>,
    /// For each type.
    values: Vec<Vec<Value>>,
}

const VOID: u32 = 4;

impl World {
    /// With what counts as a value of [`VOID`], a type that has none.
    fn new(ghosts: &[Value]) -> World {
        let mut world = World { sorts: Vec::new(), values: Vec::new() };
        for sort in [
            Sort::Bool,
            Sort::Number(3),
            Sort::Size,
            Sort::Text,
            Sort::Enum(vec![]),
            // Like `Option`, `Result<bool, Void>`, and something larger.
            Sort::Enum(vec![vec![], vec![1]]),
            Sort::Enum(vec![vec![0], vec![VOID]]),
            Sort::Enum(vec![vec![0], vec![], vec![0, 2], vec![6]]),
            Sort::Struct(vec![0, 5]),
            Sort::Struct(vec![7, 6]),
            Sort::List(0, Some(3)),
            Sort::List(0, None),
            Sort::List(6, None),
            Sort::List(VOID, None),
            Sort::List(VOID, Some(0)),
            Sort::Struct(vec![12, 0]),
            Sort::Struct(vec![VOID, 1]),
            Sort::Number(7),
        ] {
            let is_void = world.sorts.len() == VOID as usize;
            let values = if is_void { ghosts.to_vec() } else { world.all(&sort) };
            world.sorts.push(sort);
            world.values.push(values);
        }
        world
    }

    fn all(&self, sort: &Sort) -> Vec<Value> {
        let numbers = |end| (0..end).map(Value::Number).collect();
        match sort {
            Sort::Bool => numbers(2),
            Sort::Number(bits) => numbers(1 << bits),
            Sort::Size | Sort::Text => numbers(MOST + 1),
            Sort::Struct(fields) => self.products(0, fields),
            Sort::Enum(variants) => {
                (0..).zip(variants).flat_map(|(variant, fields)| self.products(variant, fields)).collect()
            }
            Sort::List(element, Some(len)) => self.products(0, &vec![*element; *len as usize]),
            // Longer ones do not differ in anything that a pattern can see.
            Sort::List(element, None) => {
                (0..=2 * LONGEST + 1).flat_map(|len| self.products(0, &vec![*element; len as usize])).collect()
            }
        }
    }

    fn products(&self, variant: u32, fields: &[u32]) -> Vec<Value> {
        let mut all = vec![Vec::new()];
        for &field in fields {
            let longer = |start: &Vec<Value>| {
                let start = start.clone();
                self.values[field as usize].iter().map(move |value| [&start[..], std::slice::from_ref(value)].concat())
            };
            all = all.iter().flat_map(longer).collect();
        }
        all.into_iter().map(|parts| Value::Parts(variant, parts)).collect()
    }

    fn variant(&self, ty: Ty, variant: u32) -> &[u32] {
        match &self.sorts[ty.0 as usize] {
            Sort::Struct(fields) => fields,
            Sort::Enum(variants) => &variants[variant as usize],
            _ => panic!("type {} has no fields", ty.0),
        }
    }
}

/// Custody asks only a few of these about patterns.
impl Types for World {
    fn is_copy(&mut self, _: Ty) -> bool {
        true
    }
    fn element(&mut self, ty: Ty) -> Ty {
        let Sort::List(element, _) = self.sorts[ty.0 as usize] else { panic!("type {} has no elements", ty.0) };
        Ty(element)
    }
    fn of(&mut self, _: Ty) -> Type {
        unreachable!()
    }
    fn needs_drop(&mut self, _: Ty) -> bool {
        unreachable!()
    }
    fn can_wait(&mut self, _: Ty) -> bool {
        unreachable!()
    }
    fn is_sized(&mut self, _: Ty) -> bool {
        unreachable!()
    }
    fn common(&mut self) -> Common {
        unreachable!()
    }
    fn reference(&mut self, _: Ty) -> Ty {
        unreachable!()
    }
    fn pointer(&mut self, _: Ty) -> Ty {
        unreachable!()
    }
    fn flagged(&mut self, _: Ty) -> Ty {
        unreachable!()
    }
    fn behind(&mut self, _: Ty) -> Ty {
        unreachable!()
    }
    fn length(&mut self, _: Ty) -> Option<Length> {
        unreachable!()
    }
    fn unlimited(&mut self, _: Ty) -> Option<Ty> {
        unreachable!()
    }
    fn limits(&mut self, _: Ty) -> Limits {
        unreachable!()
    }
    fn shift(&mut self, _: Ty, _: Ty) -> Shift {
        unreachable!()
    }
    fn usize(&mut self, _: u64) -> Constant {
        unreachable!()
    }
    fn discriminant(&mut self, _: Ty) -> Ty {
        unreachable!()
    }
    fn discriminant_of(&mut self, _: Ty, _: u32) -> u128 {
        unreachable!()
    }
    fn can_exist(&mut self, _: Ty) -> bool {
        unreachable!()
    }
    fn str_equal(&mut self) -> Constant {
        unreachable!()
    }
    fn array_equal(&mut self, _: Ty) -> Constant {
        unreachable!()
    }
    fn compare_bytes(&mut self) -> Constant {
        unreachable!()
    }
}

impl Values for World {
    fn reveal(&mut self, ty: Ty) -> Ty {
        ty
    }

    fn shape(&mut self, ty: Ty) -> Shape {
        match &self.sorts[ty.0 as usize] {
            Sort::Bool => Shape::Bool,
            Sort::Number(bits) => Shape::Integer { bits: *bits, has_ends: true, is_signed: false },
            Sort::Size => Shape::Integer { bits: 64, has_ends: false, is_signed: false },
            Sort::Text => Shape::Other,
            Sort::Struct(_) => Shape::Struct,
            Sort::Enum(variants) => Shape::Enum { variants: variants.len() as u32, is_open: false },
            Sort::List(_, len) => Shape::List(len.map(u64::from)),
        }
    }

    fn has_values(&mut self, ty: Ty) -> bool {
        !self.values[ty.0 as usize].is_empty()
    }

    fn fields(&mut self, ty: Ty, variant: u32) -> u32 {
        self.variant(ty, variant).len() as u32
    }

    fn field_has_values(&mut self, ty: Ty, variant: u32, field: u32) -> bool {
        let field = self.variant(ty, variant)[field as usize];
        self.has_values(Ty(field))
    }

    fn rest(&mut self, ty: Ty, seen: &[u64]) -> Rest {
        let is_seen = |variant: u32| seen[variant as usize / 64] >> (variant % 64) & 1 == 1;
        let Sort::Enum(variants) = &self.sorts[ty.0 as usize] else { panic!("type {} has no variants", ty.0) };
        let has = |value: &Value| matches!(value, Value::Parts(variant, _) if !is_seen(*variant));
        if (0..variants.len() as u32).all(is_seen) {
            Rest::Nothing
        } else if self.values[ty.0 as usize].iter().any(has) {
            Rest::Values
        } else {
            Rest::Empty
        }
    }

    fn has_variant(&mut self, _: Ty, _: u32) -> bool {
        false
    }
}

struct Random(u64);

impl Random {
    fn below(&mut self, end: u32) -> u32 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        ((self.0 >> 32) % u64::from(end)) as u32
    }

    fn one_in(&mut self, number: u32) -> bool {
        self.below(number) == 0
    }
}

/// Makes a `match` on a variable.
struct Maker<'a> {
    world: &'a World,
    random: &'a mut Random,
    tree: Tree,
}

const ON: ExprId = ExprId(0);
const MATCH: ExprId = ExprId(1);

fn list<T>(all: &mut Vec<T>, items: impl IntoIterator<Item = T>) -> List {
    let first = all.len() as u32;
    all.extend(items);
    List { first, len: all.len() as u32 - first }
}

impl Maker<'_> {
    fn known(&mut self, number: u32) -> KnownId {
        let number_as_bits = u128::from(number);
        self.tree.knowns.push(Known { constant: Constant(number), bits: number_as_bits, order: number_as_bits });
        KnownId(self.tree.knowns.len() as u32 - 1)
    }

    /// Of numbers below an end.
    fn number(&mut self, end: u32) -> PatKind {
        if self.random.one_in(2) {
            let number = self.random.below(end);
            return PatKind::Constant(Compare::Integer, self.known(number));
        }
        let (one, two) = (self.random.below(end), self.random.below(end));
        let (low, high) = (one.min(two), one.max(two));
        // The program wrote an end or not.
        let start = if self.random.one_in(4) { None } else { Some(Constant(low)) };
        let end = if self.random.one_in(4) { None } else { Some(Constant(high)) };
        let is_closed = low == high || end.is_none() || self.random.one_in(2);
        self.tree.intervals.push(Interval {
            ends: [start, end],
            order: [start.map_or(0, |low| low.0.into()), end.map_or(u128::MAX, |high| high.0.into())],
            is_closed,
            is_everything: false,
        });
        PatKind::Range(IntervalId(self.tree.intervals.len() as u32 - 1))
    }

    fn fields(&mut self, types: &[u32], depth: u32) -> List {
        let mut fields = Vec::new();
        for (number, &ty) in (0..).zip(types) {
            if !self.random.one_in(4) {
                fields.push((number, self.pat(ty, depth + 1)));
            }
        }
        list(&mut self.tree.pat_fields, fields)
    }

    fn pats(&mut self, ty: u32, number: u32, depth: u32) -> List {
        let pats: Vec<_> = (0..number).map(|_| self.pat(ty, depth + 1)).collect();
        list(&mut self.tree.pat_list, pats)
    }

    fn pat(&mut self, ty: u32, depth: u32) -> PatId {
        let world = self.world;
        let kind = if self.random.one_in(3 + depth.min(1)) {
            if self.random.one_in(2) {
                self.tree.names.push(0);
                self.tree.vars += 1;
                PatKind::Bind {
                    var: Var(self.tree.vars - 1),
                    ty: Ty(ty),
                    is_mutable: false,
                    by_reference: None,
                    is_written_by_reference: false,
                    is_first: true,
                    inner: None,
                }
            } else {
                PatKind::Wild
            }
        } else if depth < 4 && self.random.one_in(6) {
            let number = 2 + self.random.below(2);
            PatKind::Or(self.pats(ty, number, depth))
        } else {
            match &world.sorts[ty as usize] {
                Sort::Bool => {
                    let value = self.random.below(2);
                    PatKind::Constant(Compare::Bool, self.known(value))
                }
                Sort::Number(bits) => self.number(1 << bits),
                Sort::Size => self.number(MOST),
                Sort::Text => {
                    let text = self.random.below(MOST);
                    PatKind::Constant(Compare::Str, self.known(text))
                }
                Sort::Struct(fields) => PatKind::Fields(self.fields(fields, depth)),
                Sort::Enum(variants) if variants.is_empty() => PatKind::Wild,
                Sort::Enum(variants) => {
                    let variant = self.random.below(variants.len() as u32);
                    PatKind::Variant(variant, self.fields(&variants[variant as usize], depth))
                }
                &Sort::List(element, len) => {
                    let most = len.unwrap_or(LONGEST);
                    let before = self.random.below(most + 1);
                    let after = self.random.below((most - before).min(LONGEST) + 1);
                    // An array has no other lengths.
                    let is_open = len.is_some_and(|len| before + after < len) || self.random.one_in(2);
                    PatKind::Slice {
                        before: self.pats(element, before, depth),
                        middle: is_open.then_some(None),
                        after: self.pats(element, after, depth),
                        whole: None,
                    }
                }
            }
        };
        self.tree.pats.push(Pat { kind, ty: Ty(ty), written: List::default() });
        PatId(self.tree.pats.len() as u32 - 1)
    }

    fn tree(mut self, ty: u32, arms: u32) -> Tree {
        let expr = |kind| Expr { kind, ty: Ty(ty), adjustments: List::default() };
        self.tree.exprs.push(expr(Kind::Variable(Var(0))));
        for _ in 0..arms {
            let pat = self.pat(ty, 0);
            // Nothing looks at guards or values of arms.
            let guard = self.random.one_in(5).then_some(ON);
            self.tree.arms.push(Arm { pat, guard, body: ON });
        }
        let arms = List { first: 0, len: arms };
        self.tree.exprs.push(expr(Kind::Match { value: ON, arms, is_quiet: false }));
        self.tree
    }
}

/// Tries every value.
struct Trial<'a> {
    tree: &'a Tree,
    /// Arms and alternatives.
    reached: BTreeSet<PatId>,
}

impl Trial<'_> {
    /// The patterns inside of one, with the parts of the value they stand for. Nothing if it does not fit by itself.
    fn inside<'v>(&self, pat: PatId, value: &'v Value) -> Option<Vec<(PatId, &'v Value)>> {
        let tree = self.tree;
        let is_inside = |interval: &Interval, number: u32| {
            let number = u128::from(number);
            interval.ends[0].is_none_or(|low| u128::from(low.0) <= number)
                && interval.ends[1].is_none_or(|high| {
                    number < u128::from(high.0) || interval.is_closed && number == u128::from(high.0)
                })
        };
        match (tree.pat(pat).kind, value) {
            (PatKind::Wild | PatKind::Bind { .. }, _) => Some(Vec::new()),
            (PatKind::Constant(_, known), Value::Number(number)) => {
                (tree.knowns[known.index()].constant.0 == *number).then(Vec::new)
            }
            (PatKind::Range(interval), Value::Number(number)) => {
                is_inside(&tree.intervals[interval.index()], *number).then(Vec::new)
            }
            (PatKind::Fields(fields), Value::Parts(_, parts)) => {
                Some(fields.of(&tree.pat_fields).iter().map(|&(field, pat)| (pat, &parts[field as usize])).collect())
            }
            (PatKind::Variant(variant, fields), Value::Parts(own, parts)) => (variant == *own).then(|| {
                fields.of(&tree.pat_fields).iter().map(|&(field, pat)| (pat, &parts[field as usize])).collect()
            }),
            (PatKind::Slice { before, middle, after, .. }, Value::Parts(_, parts)) => {
                let (before, after) = (before.of(&tree.pat_list), after.of(&tree.pat_list));
                let least = before.len() + after.len();
                let has_length = parts.len() == least || middle.is_some() && parts.len() > least;
                has_length.then(|| {
                    let start = before.iter().copied().zip(parts);
                    start.chain(after.iter().copied().zip(&parts[parts.len() - after.len()..])).collect()
                })
            }
            (kind, value) => panic!("{kind:?} for {value:?}"),
        }
    }

    fn alternatives(&self, pat: PatId) -> Vec<PatId> {
        match self.tree.pat(pat).kind {
            PatKind::Or(pats) => pats.of(&self.tree.pat_list).iter().flat_map(|&pat| self.alternatives(pat)).collect(),
            _ => vec![pat],
        }
    }

    fn fits(&self, pat: PatId, value: &Value) -> bool {
        if let PatKind::Or(_) = self.tree.pat(pat).kind {
            return self.alternatives(pat).into_iter().any(|pat| self.fits(pat, value));
        }
        self.inside(pat, value).is_some_and(|parts| parts.into_iter().all(|(pat, value)| self.fits(pat, value)))
    }

    /// The value gets here. Of the alternatives it takes the first that fits, or all if the guard may fail.
    fn reach(&mut self, pat: PatId, value: &Value, has_guard: bool) {
        if let PatKind::Or(_) = self.tree.pat(pat).kind {
            let mut pats = self.alternatives(pat);
            pats.retain(|&pat| self.fits(pat, value));
            pats.truncate(if has_guard { usize::MAX } else { 1 });
            for pat in pats {
                self.reached.insert(pat);
                self.reach(pat, value, has_guard);
            }
            return;
        }
        for (pat, value) in self.inside(pat, value).unwrap() {
            self.reach(pat, value, has_guard);
        }
    }

    /// Alternatives that nothing reaches, the outer ones.
    fn missed(&self, pat: PatId, missed: &mut Vec<Finding>) {
        let tree = self.tree;
        match tree.pat(pat).kind {
            PatKind::Or(_) => {
                for pat in self.alternatives(pat) {
                    if self.reached.contains(&pat) {
                        self.missed(pat, missed);
                    } else {
                        missed.push(Finding::NotReached(pat));
                    }
                }
            }
            PatKind::Variant(_, fields) | PatKind::Fields(fields) => {
                fields.of(&tree.pat_fields).iter().for_each(|&(_, pat)| self.missed(pat, missed));
            }
            PatKind::Slice { before, after, .. } => {
                before.of(&tree.pat_list).iter().for_each(|&pat| self.missed(pat, missed));
                after.of(&tree.pat_list).iter().for_each(|&pat| self.missed(pat, missed));
            }
            _ => {}
        }
    }

    fn run(tree: &Tree, values: &[Value]) -> Vec<Finding> {
        let mut trial = Trial { tree, reached: BTreeSet::new() };
        let mut findings = Vec::new();
        for value in values {
            let mut is_open = true;
            for arm in &tree.arms {
                if is_open && trial.fits(arm.pat, value) {
                    trial.reached.insert(arm.pat);
                    trial.reach(arm.pat, value, arm.guard.is_some());
                    is_open = arm.guard.is_some();
                }
            }
            if is_open {
                findings.push(Finding::LeftOver(MATCH));
            }
        }
        for arm in &tree.arms {
            if trial.reached.contains(&arm.pat) {
                trial.missed(arm.pat, &mut findings);
            } else {
                findings.push(Finding::NotReached(arm.pat));
            }
        }
        findings.sort_unstable();
        findings.dedup();
        findings
    }
}

fn check(patterns: &mut Patterns, tree: &Tree, world: &mut World, ignores_empty: bool) -> Vec<Finding> {
    let found = patterns.check(tree, world, Rules { ignores_empty, limit: usize::MAX }).iter().copied();
    found.filter(|finding| !matches!(finding, Finding::SharesEnd(_) | Finding::LeavesGap(_))).collect()
}

fn number(name: &str, default: u64) -> u64 {
    std::env::var(name).ok().map_or(default, |number| number.parse().expect("a number"))
}

/// Calls something for many trees, each with its number, its type, and what trying all values gives.
fn for_random_trees(mut act: impl FnMut((u64, u32), &Tree, &mut World, &[Finding])) {
    let (seed, rounds) = (number("FRC_SEED", 0x5eed), number("FRC_ROUNDS", 30_000));
    println!("FRC_SEED={seed} FRC_ROUNDS={rounds}");
    let mut world = World::new(&[]);
    let mut random = Random(seed);
    for round in 0..rounds {
        // Some tables are so large that Custody sorts their rows.
        let is_large = round % 100 == 0;
        let last = world.sorts.len() as u32 - 1;
        let ty = if is_large { [last, 9][random.below(2) as usize] } else { random.below(last) };
        let arms = if is_large { 60 + random.below(100) } else { random.below(7) };
        let tree = Maker { world: &world, random: &mut random, tree: Tree::default() }.tree(ty, arms);
        let expected = Trial::run(&tree, &world.values[ty as usize]);
        act((round, ty), &tree, &mut world, &expected);
    }
}

#[test]
fn random_patterns_are_judged_as_if_every_value_was_tried() {
    let mut patterns = Patterns::default();
    let (mut left_over, mut not_reached, mut nothing, mut special) = (0, 0, 0, 0);
    let ghosts = World::new(&[Value::Number(0)]);
    for_random_trees(|(round, ty), tree, world, expected| {
        let found = check(&mut patterns, tree, world, true);
        assert_eq!(found, expected, "round {round}: {tree:#?}");
        left_over += u32::from(expected.contains(&Finding::LeftOver(MATCH)));
        not_reached += u32::from(expected.iter().any(|finding| matches!(finding, Finding::NotReached(_))));
        nothing += u32::from(expected.is_empty());
        // Without the feature `exhaustive_patterns`, arms for values that cannot exist are no news. Only a `match` on a
        // type that says itself that it has no values is still judged as before.
        let mut lenient = expected.to_vec();
        if ty != VOID {
            lenient = Trial::run(tree, &ghosts.values[ty as usize]);
            lenient.retain(|finding| *finding != Finding::LeftOver(MATCH));
            lenient.extend(expected.contains(&Finding::LeftOver(MATCH)).then_some(Finding::LeftOver(MATCH)));
            lenient.sort_unstable();
        }
        assert_eq!(check(&mut patterns, tree, world, false), lenient, "round {round} without the feature: {tree:#?}");
        special += u32::from(lenient != expected);
    });
    println!("{left_over} leave a value over, {not_reached} have an arm that nothing reaches, {nothing} have neither");
    println!("{special} are judged differently without the feature");
    assert!(left_over.min(not_reached).min(nothing).min(special) > 1000);
}

/// Without its guards or its last arm, a `match` is often judged differently.
#[test]
fn a_wrong_judgement_is_noticed() {
    let mut patterns = Patterns::default();
    let mut noticed = [0; 2];
    for_random_trees(|_, tree, world, expected| {
        let mut without = [tree.clone(), tree.clone()];
        without[0].arms.iter_mut().for_each(|arm| arm.guard = None);
        if let Kind::Match { arms, .. } = &mut without[1].exprs[MATCH.index()].kind {
            arms.len = arms.len.saturating_sub(1);
        }
        for (tree, noticed) in without.iter().zip(&mut noticed) {
            *noticed += u32::from(check(&mut patterns, tree, world, true) != expected);
        }
    });
    println!("{noticed:?} noticed without guards and without the last arm");
    assert!(noticed.iter().all(|&noticed| noticed > 1000), "{noticed:?}");
}
