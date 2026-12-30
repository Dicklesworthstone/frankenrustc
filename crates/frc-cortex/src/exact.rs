//! Terms with their lifetimes, and the facts about items in this form (plan §11, and spike K10 in §26.3).
//!
//! The solver works on terms without lifetimes, because in most places they cannot change its answers. Where they can, the
//! same solver works on the terms made here, in which each lifetime is a term as well. Two lifetimes never differ for it:
//! it notes that they have to be equal, and [`crate::lifetimes`] finds out whether that is so.
//!
//! What a type has to outlive, and what nobody has to write about that, follows rustc at 6f5af70d5 (MIT or Apache-2.0):
//! `rustc_type_ir/src/outlives.rs`, `rustc_hir_analysis/src/outlives/implicit_infer.rs` and
//! `rustc_hir_analysis/src/outlives/utils.rs`.

use std::cell::{OnceCell, RefCell};
use std::collections::HashMap;
use std::ops::Range;

use frc_base::{Flags, Interner, Term};

use crate::collect::{Abroad, Clauses, Fact, OUTSIDE, Outline, Part, Region, Whole};
use crate::facts::{
    Adt, Bounds, Clause, DynRules, DynShape, Facts, Fast, Field, Generics, Impl, Impls, Limit, Loader, Lookup, Member,
    ParamKind, Signature, Trait, TypeHead, Variant, World,
};
use crate::home::{Home, each};
use crate::infer::{Checks, Infer, Stop};
use crate::types::{Def, Kind, LOOSE, Name, Types};
use crate::variance::{self, Use};
use crate::written::{ItemKind, MemberKind, Place, Written};

/// From here on, the data of a [`Kind::Late`] is not the definition of a lifetime. It says how many function pointers and
/// `dyn` types are between the lifetime and the one that binds it, and which of its lifetimes it is, in the order in which
/// they appear. So types that differ only in the names of such lifetimes are the same term.
pub const BOUND: u32 = 1 << 31;

/// How many places for lifetimes there are in a term without them.
pub(crate) fn places(types: &Types<'_>, term: Term) -> usize {
    let view = types.view(term);
    match Kind::of(&view) {
        Kind::Erased => 1,
        kind => {
            let own = usize::from(matches!(kind, Kind::Ref | Kind::Dyn));
            own + view.args().map(|arg| places(types, arg)).sum::<usize>()
        }
    }
}

/// Puts lifetimes into a term.
struct Reader<'a> {
    /// Those next to the term, or nothing to leave all of them open.
    regions: Option<&'a [Region]>,
    outside: Outside,
    at: usize,
    /// For the function pointers and `dyn` types around the current place: which lifetimes are inside.
    around: Vec<Range<usize>>,
    has_bound: bool,
}

/// What becomes of a lifetime that no type in the term declares, but the function or clause around it.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Outside {
    /// It keeps its name.
    Named,
    /// It is one of a type around the term that nobody looks at.
    Bound,
}

impl Reader<'_> {
    fn term(&mut self, types: &mut Types<'_>, term: Term) -> Term {
        let view = types.view(term);
        let (kind, data) = (Kind::of(&view), view.data());
        if kind == Kind::Erased {
            return self.lifetime(types);
        }
        if view.is_empty() && kind != Kind::Dyn {
            return term;
        }
        let binds = self.has_bound && matches!(kind, Kind::FnPtr | Kind::Dyn);
        if binds {
            self.around.push(self.at..self.at + places(types, term));
        }
        let first = (kind == Kind::Ref).then(|| self.lifetime(types));
        let mut args = types.args(term);
        for arg in &mut args {
            *arg = self.term(types, *arg);
        }
        args.extend(first);
        if kind == Kind::Dyn {
            args.push(self.lifetime(types));
        }
        if binds {
            self.around.pop();
        }
        types.make(kind, data, &args)
    }

    fn lifetime(&mut self, types: &mut Types<'_>) -> Term {
        let at = self.at;
        self.at += 1;
        match self.regions.map(|all| all[at]) {
            None => types.leaf(Kind::Open, at as u32),
            Some(Region::Bound(def, up)) if self.is_bound(up) => types.leaf(Kind::Late, self.late(def, up)),
            Some(region) => lifetime(types, region),
        }
    }

    fn late(&self, def: Def, up: u16) -> u32 {
        let regions = self.regions.unwrap_or_default();
        // Something around the term declares it if there are not that many types in it.
        let binder = self.around.len().checked_sub(1 + usize::from(up));
        let start = binder.map_or(0, |binder| self.around[binder].start);
        let distance = if up == OUTSIDE { self.around.len() } else { up.into() };
        let bound = regions[start..].iter().filter_map(|one| match *one {
            Region::Bound(def, up) if self.is_bound(up) => Some(def),
            _ => None,
        });
        let mut before: Vec<_> = bound.take_while(|&one| one != def).collect();
        before.sort_unstable();
        before.dedup();
        BOUND | (distance as u32) << 16 | before.len() as u32
    }

    fn is_bound(&self, up: u16) -> bool {
        up != OUTSIDE || self.outside == Outside::Bound
    }
}

/// The term with the lifetimes that belong to it.
pub(crate) fn exact(types: &mut Types<'_>, term: Term, regions: &[Region], outside: Outside) -> Term {
    if regions.is_empty() {
        return term;
    }
    let mut reader = Reader { regions: Some(regions), outside, at: 0, around: Vec::new(), has_bound: false };
    reader.has_bound = regions.iter().any(|one| matches!(*one, Region::Bound(_, up) if reader.is_bound(up)));
    reader.term(types, term)
}

/// A lifetime as a term, outside of any type.
pub(crate) fn lifetime(types: &mut Types<'_>, region: Region) -> Term {
    match region {
        Region::Static => types.common.forever,
        Region::Param(number) => types.leaf(Kind::Life, number),
        Region::Bound(def, _) => types.leaf(Kind::Late, def.0),
    }
}

/// The term with a lifetime to be found out in each place of one, numbered in the order of [`Whole::regions`].
pub(crate) fn open_all(types: &mut Types<'_>, term: Term) -> Term {
    let around = Vec::new();
    Reader { regions: None, outside: Outside::Named, at: 0, around, has_bound: false }.term(types, term)
}

/// Takes all lifetimes out of a term, except for those that a type in it binds, and leaves a numbered place for each.
pub(crate) fn open(types: &mut Types<'_>, term: Term, found: &mut Vec<Term>) -> Term {
    let view = types.view(term);
    let (kind, data) = (Kind::of(&view), view.data());
    if kind.is_lifetime() {
        if kind == Kind::Late && data >= BOUND {
            return term;
        }
        found.push(term);
        return types.leaf(Kind::Open, found.len() as u32 - 1);
    }
    if view.is_empty() {
        return term;
    }
    let old = types.args(term);
    let new: Vec<_> = old.iter().map(|&arg| open(types, arg, found)).collect();
    if new == old { term } else { types.make(kind, data, &new) }
}

/// Puts the lifetimes of the table in the place of those that are to be found out.
pub(crate) fn rename(types: &mut Types<'_>, term: Term, table: &[Term]) -> Term {
    let is_open = |kind| kind == Kind::Open as u8;
    types.terms.replace(term, LOOSE, &mut |kind, data| is_open(kind).then(|| table[data as usize]))
}

/// Whether the term mentions a lifetime that something around it binds. `depth` function pointers and `dyn` types were
/// entered already.
pub(crate) fn escapes(types: &Types<'_>, term: Term, depth: u32) -> bool {
    let view = types.view(term);
    if !view.flags().has_any(LOOSE) {
        return false;
    }
    match Kind::of(&view) {
        Kind::Late => view.data() >= BOUND && (view.data() & !BOUND) >> 16 >= depth,
        Kind::FnPtr | Kind::Dyn => view.args().any(|arg| escapes(types, arg, depth + 1)),
        _ => view.args().any(|arg| escapes(types, arg, depth)),
    }
}

/// The generic parameters as arguments for the item itself.
pub(crate) fn identity(types: &mut Types<'_>, params: &[ParamKind]) -> Vec<Term> {
    let kind = |param: ParamKind| if param == ParamKind::Region { Kind::Life } else { Kind::Param };
    params.iter().zip(0..).map(|(&param, number)| types.leaf(kind(param), number)).collect()
}

/// Everything that a type has to outlive a lifetime for, if it does: parameters, associated types and lifetimes, as in
/// `rustc_type_ir/src/outlives.rs`.
pub(crate) fn components<L: Loader>(world: &World<L>, types: &Types<'_>, ty: Term, found: &mut Vec<Term>) {
    let view = types.view(ty);
    let kind = Kind::of(&view);
    match kind {
        Kind::Param | Kind::Static | Kind::Life | Kind::Open => found.push(ty),
        Kind::Late if view.data() < BOUND => found.push(ty),
        // One with a lifetime that is bound outside of it says nothing.
        Kind::Alias | Kind::Rigid | Kind::Opaque if escapes(types, ty, 0) => {}
        Kind::Alias | Kind::Rigid | Kind::Opaque => found.push(ty),
        Kind::Array => components(world, types, view.arg(0).expect("an array has elements"), found),
        Kind::Adt => arguments(world, types, ty, found),
        _ => view.args().for_each(|arg| components(world, types, arg, found)),
    }
}

/// The same for all arguments of a definition. Constants outlive everything.
pub(crate) fn arguments<L: Loader>(world: &World<L>, types: &Types<'_>, of: Term, found: &mut Vec<Term>) {
    let params = &world.generics(types.def(of)).params;
    for (arg, &kind) in types.view(of).args().zip(params) {
        if kind != ParamKind::Const {
            components(world, types, arg, found);
        }
    }
}

impl Limit {
    /// The same with other terms.
    pub(crate) fn each(self, mut change: impl FnMut(Term) -> Term) -> Limit {
        match self {
            Limit::Type(ty, than) => Limit::Type(change(ty), change(than)),
            Limit::Longer(one, than) => Limit::Longer(change(one), change(than)),
            Limit::Equal(one, other) => Limit::Equal(change(one), change(other)),
        }
    }

    pub(crate) fn terms(self) -> [Term; 2] {
        let (Limit::Type(one, other) | Limit::Longer(one, other) | Limit::Equal(one, other)) = self;
        [one, other]
    }
}

/// What an answer that is kept demands of lifetimes: those in the places of the goal, which have the first numbers, and
/// others that nobody else mentions.
pub(crate) struct Demands {
    limits: Box<[Limit]>,
    /// How many lifetimes there are with the others.
    opened: u32,
}

/// The solver with lifetimes.
impl<L: Loader> Infer<'_, '_, L> {
    /// A new lifetime that is to be found out.
    pub fn lifetime(&mut self) -> Term {
        self.opened += 1;
        self.types.leaf(Kind::Open, self.opened - 1)
    }

    /// Finds out something about a term with all of its lifetimes left open, so that it can be kept for every other term
    /// that differs in nothing else. rustc does the same with its canonical goals. What is demanded of the lifetimes is then
    /// noted for those of the term itself, and `put` puts them into the result.
    pub fn with_any_lifetimes<T>(
        &mut self,
        term: Term,
        find: impl FnOnce(&mut Self, Term) -> Checks<T>,
        put: impl FnOnce(&mut Types<'_>, T, &[Term]) -> T,
    ) -> Checks<T> {
        let mut table = Vec::new();
        let term = open(&mut self.types, term, &mut table);
        let outer = std::mem::take(&mut self.limits);
        let outer_opened = std::mem::replace(&mut self.opened, table.len() as u32);
        let result = find(self, term);
        let limits = std::mem::replace(&mut self.limits, outer);
        let opened = std::mem::replace(&mut self.opened, outer_opened);
        let result = result?;
        for _ in table.len() as u32..opened {
            let new = self.lifetime();
            table.push(new);
        }
        let types = &mut self.types;
        self.limits.extend(limits.into_iter().map(|limit| limit.each(|term| rename(types, term, &table))));
        Ok(put(types, result, &table))
    }

    /// Notes what was demanded for something that is kept.
    pub fn recall_demands(&mut self, cache: usize, of: Term) {
        if let Some(demands) = self.demands[cache].get(&of) {
            self.limits.extend_from_slice(&demands.limits);
            self.opened = demands.opened;
        }
    }

    /// Keeps what is demanded now with something that has just been kept. The first lifetimes are those of its places.
    pub fn keep_demands(&mut self, cache: usize, of: Term, first: u32) {
        if self.is_exact && (!self.limits.is_empty() || self.opened > first) {
            self.demands[cache].insert(of, Demands { limits: self.limits.as_slice().into(), opened: self.opened });
        }
    }

    /// Two lifetimes in the same place.
    pub fn same_lifetime(&mut self, one: Term, other: Term) -> Checks<()> {
        let is_bound = |term| self.types.kind(term) == Kind::Late && self.types.data(term) >= BOUND;
        if is_bound(one) || is_bound(other) {
            return Err(Stop::Unsupported("types that bind different lifetimes"));
        }
        self.limits.push(Limit::Equal(one, other));
        Ok(())
    }

    /// Replaces lifetimes from number `first` on by those that they are equal to, in the terms and in what is demanded.
    /// What always holds is left out.
    pub fn settle(&mut self, terms: &mut [Term], first: u32) {
        if self.limits.is_empty() && self.opened == first {
            return;
        }
        let types = &mut self.types;
        let mut table: Vec<_> = (0..self.opened).map(|number| types.leaf(Kind::Open, number)).collect();
        let find = |table: &[Term], types: &Types<'_>, mut one: Term| {
            while types.kind(one) == Kind::Open && table[types.data(one) as usize] != one {
                one = table[types.data(one) as usize];
            }
            one
        };
        let is_ours = |types: &Types<'_>, one: Term| types.kind(one) == Kind::Open && types.data(one) >= first;
        let mut limits = std::mem::take(&mut self.limits);
        limits.retain(|&limit| {
            let Limit::Equal(one, other) = limit else { return true };
            let (one, other) = (find(&table, types, one), find(&table, types, other));
            if one == other {
                return false;
            }
            if is_ours(types, one) {
                table[types.data(one) as usize] = other;
            } else if is_ours(types, other) {
                table[types.data(other) as usize] = one;
            } else {
                return true;
            }
            false
        });
        for number in first as usize..table.len() {
            table[number] = find(&table, types, table[number]);
        }
        for term in terms.iter_mut() {
            *term = rename(types, *term, &table);
        }
        for limit in limits {
            let limit = limit.each(|term| rename(types, term, &table));
            let is_plain = |term| !types.has(term, Flags::PARAM.with(LOOSE));
            let holds = match limit {
                Limit::Type(ty, _) => is_plain(ty),
                Limit::Longer(one, than) => one == than || one == types.common.forever,
                Limit::Equal(one, other) => one == other,
            };
            if !holds && !self.limits.contains(&limit) {
                self.limits.push(limit);
            }
        }
        // Those that nothing mentions any more were only on the way.
        let is_left = |term: &Term| types.has(*term, LOOSE) && mentions_from(types, *term, first);
        if !terms.iter().any(is_left) && !self.limits.iter().any(|limit| limit.terms().iter().any(is_left)) {
            self.opened = first;
        }
    }

    /// A clause after its associated types were replaced, with the lifetimes that this found out. What it demands of others
    /// is not noted: whoever makes the clause true has to do that.
    pub fn settle_clause(&mut self, clause: Clause) -> Checks<Clause> {
        if !self.is_exact {
            return Ok(clause);
        }
        let mut terms = match clause {
            Clause::Trait(of) => vec![of],
            Clause::Projection(of, to) => vec![of, to],
        };
        self.settle(&mut terms, 0);
        self.limits.clear();
        self.opened = 0;
        if terms.iter().any(|&term| mentions_from(&self.types, term, 0)) {
            return Err(Stop::Unsupported("a clause with a lifetime that is not known"));
        }
        Ok(match terms[..] {
            [of, to] => Clause::Projection(of, to),
            _ => Clause::Trait(terms[0]),
        })
    }

    /// Something that holds for all lifetimes of its `for<'a>` holds for those that are to be found out.
    pub fn for_some<const N: usize>(&mut self, mut terms: [Term; N]) -> [Term; N] {
        if !self.is_exact || !terms.iter().any(|&term| self.types.has(term, LOOSE)) {
            return terms;
        }
        let mut late: Vec<(u32, Term)> = Vec::new();
        let opened = &mut self.opened;
        let next = *opened;
        for term in &terms {
            each_late(&self.types, *term, &mut |data| {
                if data < BOUND && !late.iter().any(|&(known, _)| known == data) {
                    late.push((data, *term));
                }
            });
        }
        *opened += late.len() as u32;
        for ((_, new), number) in late.iter_mut().zip(next..) {
            *new = self.types.leaf(Kind::Open, number);
        }
        for term in &mut terms {
            *term = self.types.terms.replace(*term, LOOSE, &mut |kind, data| {
                let found = late.iter().find(|&&(known, _)| kind == Kind::Late as u8 && known == data);
                found.map(|&(_, new)| new)
            });
        }
        terms
    }

    /// The same for the lifetimes that a function pointer or a `dyn` type binds.
    pub fn unbind(&mut self, term: Term) -> Term {
        if self.is_exact { self.unbind_with(term, &mut Self::lifetime) } else { term }
    }

    /// The same with other lifetimes in their places. `new` makes one for each.
    pub fn unbind_with(&mut self, term: Term, new: &mut impl FnMut(&mut Self) -> Term) -> Term {
        if !self.types.has(term, LOOSE) {
            return term;
        }
        let mut table = Vec::new();
        let args = self.types.args(term);
        let args: Vec<_> = args.into_iter().map(|arg| self.release(arg, 0, &mut table, new)).collect();
        self.types.make(self.types.kind(term), self.types.data(term), &args)
    }

    fn release(
        &mut self,
        term: Term,
        depth: u32,
        table: &mut Vec<Option<Term>>,
        new: &mut impl FnMut(&mut Self) -> Term,
    ) -> Term {
        if !self.types.has(term, LOOSE) {
            return term;
        }
        let (kind, data) = (self.types.kind(term), self.types.data(term));
        if kind == Kind::Late && data >= BOUND && (data & !BOUND) >> 16 == depth {
            let number = (data & 0xffff) as usize;
            if table.len() <= number {
                table.resize(number + 1, None);
            }
            return *table[number].get_or_insert_with(|| new(self));
        }
        if kind.is_lifetime() {
            return term;
        }
        let depth = depth + u32::from(matches!(kind, Kind::FnPtr | Kind::Dyn));
        let args = self.types.args(term);
        let args: Vec<_> = args.into_iter().map(|arg| self.release(arg, depth, table, new)).collect();
        self.types.make(kind, data, &args)
    }

    /// A limit for these arguments, with its associated types normalized.
    pub fn limit(&mut self, limit: Limit, args: &[Term]) -> Checks<Limit> {
        Ok(match limit.each(|term| self.types.instantiate(term, args)) {
            Limit::Type(ty, than) => Limit::Type(self.normalize(ty)?, than),
            limit => limit,
        })
    }

    /// Demands these limits for these arguments.
    pub fn register_limits(&mut self, limits: &[Limit], args: &[Term]) -> Checks<()> {
        for &limit in limits {
            let limit = self.limit(limit, args)?;
            self.limits.push(limit);
        }
        Ok(())
    }
}

fn each_late(types: &Types<'_>, term: Term, visit: &mut impl FnMut(u32)) {
    let view = types.view(term);
    if !view.flags().has_any(LOOSE) {
        return;
    }
    if Kind::of(&view) == Kind::Late {
        visit(view.data());
    }
    view.args().for_each(|arg| each_late(types, arg, visit));
}

/// Whether the term mentions a lifetime to be found out with this number or a higher one.
fn mentions_from(types: &Types<'_>, term: Term, first: u32) -> bool {
    let view = types.view(term);
    Kind::of(&view) == Kind::Open && view.data() >= first
        || view.flags().has_any(LOOSE) && view.args().any(|arg| mentions_from(types, arg, first))
}

/// Clauses and limits of an item with those of the item around it.
#[derive(Clone, Default)]
pub(crate) struct Said {
    pub clauses: Vec<Clause>,
    pub limits: Vec<Limit>,
}

/// Facts with lifetimes, made from the outlines of the items. Whatever has nothing to do with lifetimes comes from the
/// facts without them.
pub struct Exact<'a, 's, A> {
    plain: &'a World<Home<'a, 's, A>>,
    outline: &'a Outline<A>,
    written: &'a Written,
    said: Facts<Said>,
    /// What a trait implies.
    supers: Facts<Said>,
    /// What the fields of a type of this crate need, see [`infer_outlives`].
    inferred: HashMap<Def, Vec<Limit>, Fast>,
    /// The types whose fields need more and more, such as `T: 'a`, `T::Next: 'a`, `<T::Next as Has>::Next: 'a`.
    pub(crate) endless: Vec<Def>,
    /// The types of all fields of a type.
    fields: Facts<Vec<Term>>,
    /// How the types of this crate use their parameters.
    uses: OnceCell<HashMap<Def, Vec<Use>, Fast>>,
    uses_abroad: Facts<Vec<Use>>,
    types: RefCell<Types<'s>>,
}

impl<'a, 's, A: Abroad + Loader> Exact<'a, 's, A> {
    pub fn new(
        plain: &'a World<Home<'a, 's, A>>,
        written: &'a Written,
        outline: &'a Outline<A>,
        terms: Interner<'s>,
    ) -> Self {
        let mut this = Exact {
            plain,
            outline,
            written,
            said: Facts::new(),
            supers: Facts::new(),
            inferred: HashMap::default(),
            endless: Vec::new(),
            fields: Facts::new(),
            uses: OnceCell::new(),
            uses_abroad: Facts::new(),
            types: RefCell::new(Types::new(terms)),
        };
        this.infer_outlives();
        this
    }

    /// What nobody has to write, because a field is not well formed otherwise: `T: 'a` for a type with a field `&'a T`. As in
    /// `rustc_hir_analysis/src/outlives/implicit_infer.rs` and `rustc_hir_analysis/src/outlives/utils.rs`.
    fn infer_outlives(&mut self) {
        let has_lifetime =
            |def: Def| self.outline.generics(def).is_some_and(|generics| generics.params.contains(&ParamKind::Region));
        let is_adt = |kind: &ItemKind| matches!(kind, ItemKind::Adt { .. });
        let all: Vec<_> = self.written.items.iter().filter(|item| is_adt(&item.kind)).map(|item| item.def).collect();
        let all: Vec<_> = all.into_iter().filter(|&def| has_lifetime(def)).collect();
        // rustc gives up after `recursion_limit` rounds too.
        for _ in 0..=self.plain.depth / 2 + 1 {
            self.endless.clear();
            for &def in &all {
                let mut needed = Vec::new();
                self.fields(def).iter().for_each(|&field| self.needs(field, &mut needed));
                let known = self.inferred.entry(def).or_default();
                let count = known.len();
                for one in needed {
                    if !known.contains(&one) {
                        known.push(one);
                    }
                }
                if known.len() > count {
                    self.endless.push(def);
                }
            }
            if self.endless.is_empty() {
                return;
            }
        }
        // They are refused, and nobody has to work with these lists.
        for def in &self.endless {
            self.inferred.remove(def);
        }
    }

    fn needs(&self, ty: Term, needed: &mut Vec<Limit>) {
        let types = &self.types;
        let view = types.borrow();
        let (kind, def, args) = (view.kind(ty), view.def(ty), view.args(ty));
        drop(view);
        let limits = match kind {
            Kind::Ref => vec![Limit::Type(args[0], args[1])],
            Kind::Adt => {
                let mut limits = self.explicit(def);
                limits.extend(self.inferred.get(&def).into_iter().flatten());
                self.instances(&limits, &args)
            }
            Kind::Alias => match self.plain.generics(def).parent {
                Some(of) => self.instances(&self.explicit(of), &args),
                None => Vec::new(),
            },
            Kind::Dyn => match self.plain.shape(def.0) {
                DynShape { principal: Some(of), args: count, .. } => {
                    let is_about_self = |limit: &Limit| types.borrow().mentions(limit.terms()[0], Kind::Param, 0);
                    let mut limits = self.explicit(*of);
                    limits.retain(|limit| !is_about_self(limit));
                    // `Self` is in none of them.
                    let args: Vec<_> = std::iter::once(ty).chain(args[..*count].iter().copied()).collect();
                    self.instances(&limits, &args)
                }
                _ => Vec::new(),
            },
            _ => Vec::new(),
        };
        let mut parts = Vec::new();
        for limit in limits {
            let types = types.borrow();
            let [of, than] = limit.terms();
            if types.kind(than) != Kind::Life {
                continue;
            }
            parts.clear();
            components(self.plain, &types, of, &mut parts);
            for &part in &parts {
                let limit = match types.kind(part) {
                    Kind::Life => Limit::Longer(part, than),
                    kind if kind.is_lifetime() => continue,
                    _ => Limit::Type(part, than),
                };
                if part != than && !needed.contains(&limit) {
                    needed.push(limit);
                }
            }
        }
        args.into_iter().for_each(|arg| self.needs(arg, needed));
    }

    fn instances(&self, limits: &[Limit], args: &[Term]) -> Vec<Limit> {
        let types = &mut self.types.borrow_mut();
        limits.iter().map(|limit| limit.each(|term| types.instantiate(term, args))).collect()
    }

    /// The limits that are written for an item, and for one of another crate all of them.
    fn explicit(&self, item: Def) -> Vec<Limit> {
        let mut said = Said::default();
        match self.outline.clauses(item) {
            Some(own) => self.say(own, &mut said),
            None => self.say(&self.outline.abroad.rules(item), &mut said),
        }
        said.limits
    }

    /// Whether somebody implements just this, and nothing in it is a parameter or has a lifetime. Then it holds everywhere.
    pub(crate) fn is_said(&self, types: &Types<'_>, goal: Term) -> bool {
        fn has_lifetime(types: &Types<'_>, term: Term) -> bool {
            types.kind(term).is_lifetime() || types.view(term).args().any(|arg| has_lifetime(types, arg))
        }
        !types.has(goal, Flags::PARAM.with(LOOSE)) && !has_lifetime(types, goal) && self.plain.is_said(types, goal)
    }

    /// The types of all fields.
    pub(crate) fn fields(&self, adt: Def) -> &[Term] {
        self.fields.get(adt.0, || {
            let abroad;
            let fields = match self.outline.fields(adt) {
                Some(own) => own,
                None => {
                    abroad = self.outline.abroad.fields(adt);
                    &abroad
                }
            };
            let types = &mut self.types.borrow_mut();
            fields.list.iter().map(|&part| exact(types, part.term, fields.regions(part), Outside::Named)).collect()
        })
    }

    /// How a type uses each of its parameters.
    pub(crate) fn uses(&self, adt: Def) -> &[Use] {
        let abroad = |def: Def| self.uses_abroad.get(def.0, || self.outline.abroad.uses(def)).as_slice();
        let ours = self.uses.get_or_init(|| {
            let adts = self.written.items.iter().filter(|item| matches!(item.kind, ItemKind::Adt { .. }));
            let count = |def| self.outline.generics(def).map_or(0, |generics| generics.params.len());
            let all: Vec<_> = adts.map(|item| (item.def, count(item.def))).filter(|&(_, count)| count > 0).collect();
            let all: Vec<_> = all.into_iter().map(|(def, count)| (def, self.fields(def), count)).collect();
            variance::find(&self.types.borrow(), &all, abroad)
        });
        ours.get(&adt).map_or_else(|| abroad(adt), Vec::as_slice)
    }

    fn whole(&self, whole: &Whole) -> Term {
        exact(&mut self.types.borrow_mut(), whole.term, &whole.regions, Outside::Named)
    }

    fn say(&self, clauses: &Clauses, said: &mut Said) {
        let types = &mut self.types.borrow_mut();
        for fact in &clauses.list {
            add(types, clauses, fact, said);
        }
    }

    fn said(&self, item: Def) -> &Said {
        self.said.get(item.0, || {
            let (Some(Place::Item(id)), Some(own)) = (self.written.find(item), self.outline.clauses(item)) else {
                let mut said = Said::default();
                self.say(&self.outline.abroad.rules(item), &mut said);
                return said;
            };
            let parent = self.written.item(id).parent;
            let mut said = parent.map_or_else(Said::default, |of| self.said(self.written.item(of).def).clone());
            self.say(own, &mut said);
            said.limits.extend(self.inferred.get(&item).into_iter().flatten());
            said
        })
    }

    fn supers(&self, of: Def) -> &Said {
        self.supers.get(of.0, || {
            let mut said = Said::default();
            self.say(&self.outline.any_supers(of).clauses, &mut said);
            said
        })
    }

    /// What an associated type is declared to be, about the type itself.
    pub(crate) fn declared(&self, item: Def) -> Said {
        let mut said = Said::default();
        match self.outline.bounds(item) {
            Some(own) => self.say(own, &mut said),
            None => self.say(&self.outline.abroad.declared(item), &mut said),
        }
        let types = &mut self.types.borrow_mut();
        let args = identity(types, &self.plain.generics(item).params);
        let (itself, rigid) = (types.make(Kind::Alias, item.0, &args), types.make(Kind::Rigid, item.0, &args));
        for clause in &mut said.clauses {
            *clause = each(*clause, |term| types.exchange(term, itself, rigid));
        }
        for limit in &mut said.limits {
            *limit = limit.each(|term| types.exchange(term, itself, rigid));
        }
        said
    }
}

/// Adds a fact in the form for the solver.
fn add(types: &mut Types<'_>, clauses: &Clauses, fact: &Fact, said: &mut Said) {
    let mut exact = |part: Part| exact(types, part.term, clauses.regions(part), Outside::Named);
    match *fact {
        Fact::Trait(of) => said.clauses.push(Clause::Trait(exact(of))),
        Fact::Projection(of, to) => said.clauses.push(Clause::Projection(exact(of), exact(to))),
        Fact::Outlives(of, than) => {
            let of = exact(of);
            // `for<'a> T: 'a` says that nothing in `T` ever ends.
            let is_any = matches!(than, Region::Bound(..)) && !types.has(of, LOOSE);
            let than = if is_any { types.common.forever } else { lifetime(types, than) };
            said.limits.push(Limit::Type(of, than));
        }
        Fact::Longer(one, than) => {
            said.limits.push(Limit::Longer(lifetime(types, one), lifetime(types, than)));
        }
        Fact::WellFormed(_) | Fact::ConstType(..) => {}
    }
}

impl<A: Abroad + Loader> Loader for Exact<'_, '_, A> {
    fn generics(&self, item: Def) -> Generics {
        self.plain.generics(item).clone()
    }

    fn clauses(&self, item: Def) -> Vec<Clause> {
        self.said(item).clauses.clone()
    }

    fn limits(&self, item: Def) -> Vec<Limit> {
        self.said(item).limits.clone()
    }

    fn promises(&self, item: Def) -> Vec<Limit> {
        // Only an associated type has something around it.
        if self.plain.generics(item).parent.is_none() {
            return self.supers(item).limits.clone();
        }
        let Said { clauses, mut limits } = self.declared(item);
        for clause in clauses {
            let Clause::Trait(of) = clause else { continue };
            let (def, args) = (self.types.borrow().def(of), self.types.borrow().args(of));
            limits.extend(self.instances(&self.supers(def).limits, &args));
        }
        limits
    }

    fn signature(&self, function: Def) -> Signature {
        let abroad;
        let known = match self.outline.function(function) {
            Some(own) => own,
            None => {
                abroad = self.outline.abroad.function(function);
                &abroad
            }
        };
        let types = &mut self.types.borrow_mut();
        let pointer = exact(types, known.pointer.term, &known.pointer.regions, Outside::Named);
        let mut inputs = types.args(pointer);
        let output = inputs.pop().expect("a signature has an output");
        // What follows the pointer is for bodies only.
        Signature {
            inputs,
            output,
            pointer,
            is_variadic: types.data(pointer) & 2 != 0,
            unsized_parts: Vec::new(),
            needs_features: false,
            is_intrinsic: false,
        }
    }

    fn type_of(&self, item: Def) -> Term {
        match self.outline.whole(item) {
            Some(own) => self.whole(own),
            None => self.whole(&self.outline.abroad.whole(item)),
        }
    }

    fn adt(&self, adt: Def) -> Adt {
        let plain = self.plain.adt(adt);
        let fields = self.fields(adt);
        Adt {
            // Only the last field of a struct can decide that.
            sized_if: plain.sized_if.and_then(|_| fields.last().copied()),
            variants: vec![Variant {
                fields: fields.iter().map(|&ty| Field { name: Name(0), ty, visible_in: None }).collect(),
                may_grow: false,
            }],
            ..*plain
        }
    }

    fn a_trait(&self, of: Def) -> Trait {
        let supers = self.supers(of).clauses.clone();
        Trait { members: HashMap::default(), supers, ..*self.plain.a_trait(of) }
    }

    fn implementation(&self, of: Def) -> Impl {
        let is_negative = self.plain.implementation(of).is_negative;
        let abroad = &self.outline.abroad;
        let (Some(Place::Item(id)), Some(header), Some(ty)) =
            (self.written.find(of), self.outline.header(of), self.outline.whole(of))
        else {
            return Impl {
                trait_ref: abroad.header(of).map(|whole| self.whole(&whole)),
                self_type: self.whole(&abroad.whole(of)),
                is_negative,
                types: abroad.values(of).into_iter().map(|(of, whole)| (of, self.whole(&whole))).collect(),
            };
        };
        let mut types = HashMap::default();
        if let ItemKind::Impl { of_trait: Some((of_trait, _)), members, .. } = self.written.item(id).kind {
            let facts = self.outline.any_supers(of_trait);
            let own = |def: Def| {
                let generics = self.plain.generics(def);
                generics.params.len() - generics.outer
            };
            for member in self.written.members[members].iter().filter(|one| one.kind == MemberKind::Type) {
                if let (Some(declared), Some(ty)) = (facts.named(member.name), self.outline.whole(member.def))
                    && own(declared) == own(member.def)
                {
                    types.insert(declared, self.whole(ty));
                }
            }
        }
        Impl {
            trait_ref: header.as_ref().map(|whole| self.whole(whole)),
            self_type: self.whole(ty),
            is_negative,
            types,
        }
    }

    fn impls(&self, of: Def) -> Impls {
        self.plain.impls(of).again()
    }

    fn inherent(&self, head: TypeHead) -> HashMap<Name, Vec<Member>, Fast> {
        self.plain.loader.inherent(head)
    }

    fn in_scope(&self, lookup: Lookup) -> Vec<Member> {
        self.plain.loader.in_scope(lookup)
    }

    fn const_types(&self, item: Def) -> Vec<Term> {
        self.plain.loader.const_types(item)
    }

    fn dyn_rules(&self, of: Def) -> Checks<DynRules> {
        self.plain.loader.dyn_rules(of)
    }

    fn bounds(&self, item: Def) -> Bounds {
        let mut all = Vec::new();
        let mut add = |clause| {
            if !all.contains(&clause) {
                all.push(clause);
            }
        };
        for clause in self.declared(item).clauses {
            add(clause);
            if let Clause::Trait(of) = clause {
                let def = self.types.borrow().def(of);
                let supers = &self.supers(def).clauses;
                let types = &mut self.types.borrow_mut();
                let args = types.args(of);
                supers.iter().for_each(|&more| add(each(more, |term| types.instantiate(term, &args))));
            }
        }
        Bounds::new(&self.types.borrow(), item, all)
    }

    fn shape(&self, dynamic: u32) -> DynShape {
        self.plain.shape(dynamic).clone()
    }

    fn is_local(&self, item: Def) -> bool {
        self.plain.loader.is_local(item)
    }
}
