//! Compares an item of an `impl` with what the trait declares: whoever knows only the trait has to be able to use the item,
//! whatever the lifetimes are.
//!
//! What is compared follows `rustc_hir_analysis/src/check/compare_impl_item.rs` at 6f5af70d5 (MIT or Apache-2.0).

use std::rc::Rc;

use frc_base::{Flags, Term};

use super::{Case, Lifetimes, Role};
use crate::collect::{Abroad, Fact, Outline, Region, Whole, is_identity};
use crate::exact::{BOUND, open, places};
use crate::facts::{Clause, Known, Limit, Loader};
use crate::home::each;
use crate::infer::{Checks, Stop};
use crate::types::{Def, Kind, LOOSE, Types};
use crate::variance::Use;
use crate::wellformed::NO_OUTLINE;
use crate::written::{ItemKind, Member, MemberKind};

impl<A: Abroad + Loader> Lifetimes<'_, '_, A> {
    /// Whether the current item fits what the trait declares. `is_free` says that nothing in the item needs anything.
    pub(super) fn compare(&mut self, is_free: bool) -> Checks<()> {
        let Some(declared) = self.declared else { return Ok(()) };
        let (outline, world) = (self.outline, self.infer.world);
        let item = self.written.item(self.current);
        let sized = outline.sizes.sized;
        let types = &self.infer.types;
        let is_plain = outline.clauses(item.def).ok_or(NO_OUTLINE)?.list.iter().all(|fact| match *fact {
            Fact::Trait(of) => types.def(of.term) == sized,
            _ => matches!(fact, Fact::ConstType(..)),
        });
        let mut is_read = false;
        let pair = match item.kind {
            ItemKind::Function { .. } => {
                let regions = &outline.function(item.def).ok_or(NO_OUTLINE)?.pointer.regions;
                if is_plain && regions.is_empty() && is_free {
                    return Ok(());
                }
                is_read = self.is_as_declared(declared)?;
                if is_plain && is_read {
                    return Ok(());
                }
                Some((world.signature(item.def).pointer, world.signature(declared).pointer))
            }
            ItemKind::Const { .. } => {
                if outline.whole(item.def).ok_or(NO_OUTLINE)?.regions.is_empty() {
                    return Ok(());
                }
                Some((world.type_of(item.def), world.type_of(declared)))
            }
            _ if is_plain => return Ok(()),
            _ => None,
        };
        let (args, identity) = self.arguments_of(item.def)?;
        let types = &mut self.infer.types;
        let pair = pair.map(|(ours, theirs)| (ours, types.instantiate(theirs, &args)));
        let is_same = is_read || pair.is_none_or(|(ours, theirs)| same(types, ours, theirs, &mut Vec::new()));
        if is_same && is_plain {
            return Ok(());
        }

        let parent = item.parent.ok_or(NO_OUTLINE)?;
        let around = self.written.item(parent).def;
        let (ours, theirs) = (world.own(item.def), world.own(declared));
        let types = &mut self.infer.types;
        let says = |clause: &Clause| !matches!(*clause, Clause::Trait(of) if world.is(types.def(of), Known::Sized));
        let is_new = theirs.0.iter().chain(ours.0).any(says);
        let clauses: Vec<_> =
            theirs.0.iter().map(|&clause| each(clause, |term| types.instantiate(term, &args))).collect();
        let limits: Vec<_> = theirs.1.iter().map(|limit| limit.each(|term| types.instantiate(term, &args))).collect();
        // A clause about an associated type is of use only if the type exists.
        let follows = |clause: &Clause| {
            let is_simple = match *clause {
                Clause::Trait(_) => true,
                Clause::Projection(of, _) => world.own(types.def(of)).1.is_empty(),
            };
            is_simple && clauses.contains(clause)
        };
        if is_same && ours.0.iter().all(follows) && ours.1.iter().all(|limit| limits.contains(limit)) {
            return Ok(());
        }

        // What the item itself asks for does not hold for whoever knows only the trait.
        let needs = if is_new {
            let mut all = world.clauses(around).to_vec();
            all.extend(clauses);
            let environment = self.infer.close_over(&all)?;
            self.infer.next_body(environment);
            self.infer.is_special |= self.is_special;
            self.is_ready = true;
            Some(std::mem::take(&mut self.needs[1]))
        } else {
            self.ready()?;
            None
        };
        let given = [(world.limits(around), &identity[..]), (theirs.1, &args[..])];
        let result = self.fits(pair, matches!(item.kind, ItemKind::Function { .. }), ours, &identity, &given);
        if let Some(needs) = needs {
            self.needs[1] = needs;
            self.is_ready = false;
        }
        result
    }

    /// Whether the signature of the current function says what the trait says, with what the `impl` is for in its place. That
    /// is so for most of them, and it takes no new terms to see it.
    fn is_as_declared(&mut self, declared: Def) -> Checks<bool> {
        let (written, outline) = (self.written, self.outline);
        let item = written.item(self.current);
        let parent = written.item(item.parent.ok_or(NO_OUTLINE)?);
        let ItemKind::Impl { of_trait: Some((of, _)), members, .. } = parent.kind else { return Ok(false) };
        let Some(Some(header)) = outline.header(parent.def) else { return Err(NO_OUTLINE) };
        let ours = outline.function(item.def).ok_or(NO_OUTLINE)?;
        let theirs = match outline.function(declared) {
            Some(own) => own,
            None => &**self.declarations.entry(declared).or_insert_with(|| Rc::new(outline.abroad.function(declared))),
        };
        let types = &self.infer.types;
        let mut at = 0;
        let mut given = Vec::new();
        for term in types.view(header.term).args() {
            let end = at + if at == header.regions.len() { 0 } else { places(types, term) };
            given.push((term, &header.regions[at..end]));
            at = end;
        }
        let mut reading = Reading {
            types,
            outline,
            of,
            members: &written.members[members],
            given,
            outer: self.infer.world.generics(item.def).outer as u32,
            ours: &ours.pointer.regions,
            theirs: &theirs.pointer.regions,
            late: [&ours.late, &theirs.late],
            names: Vec::new(),
        };
        Ok(reading.is_same(ours.pointer.term, theirs.pointer.term))
    }

    fn fits(
        &mut self,
        pair: Option<(Term, Term)>,
        is_function: bool,
        (clauses, limits): (&[Clause], &[Limit]),
        identity: &[Term],
        given: &[(&[Limit], &[Term])],
    ) -> Checks<()> {
        self.any.clear();
        self.infer.opened = 0;
        // Whoever calls the item chooses its lifetimes.
        let pair = pair.map(|(ours, theirs)| (self.infer.for_some([ours])[0], theirs));
        let mut normal = pair;
        let asked = self.demanded(|infer| {
            if let Some((ours, theirs)) = &mut normal {
                (*ours, *theirs) = (infer.normal(*ours)?, infer.normal(*theirs)?);
            }
            infer.register_clauses(clauses, identity)?;
            infer.register_limits(limits, identity)
        })?;
        let mut case = Case { given: Vec::new(), asked };
        if let Some((ours, theirs)) = normal {
            self.relate(ours, theirs, Use::SAME, &mut case.asked)?;
        }
        if let Some((ours, theirs)) = pair.filter(|_| is_function) {
            for (of, role) in [(ours, Role::Required), (theirs, Role::Given)] {
                for ty in self.infer.types.args(of) {
                    let (needs, table) = self.needs_of_exact(ty)?;
                    self.put(&needs, table, role, &mut case);
                }
            }
        }
        self.known_from(given, &mut case.given)?;
        self.hold(&case.given, case.asked)
    }

    /// Notes what has to hold so that a type can be used where the other one is expected.
    fn relate(&mut self, one: Term, other: Term, how: Use, asked: &mut Vec<Limit>) -> Checks<()> {
        if one == other || how == Use::NONE {
            return Ok(());
        }
        let types = &self.infer.types;
        let (view, second) = (types.view(one), types.view(other));
        let (kind, data) = (Kind::of(&view), view.data());
        if kind.is_lifetime() && Kind::of(&second).is_lifetime() {
            let is_bound = |term| types.kind(term) == Kind::Late && types.data(term) >= BOUND;
            if is_bound(one) || is_bound(other) {
                return Err(Stop::Unsupported("types that bind different lifetimes"));
            }
            asked.push(match how {
                Use::SAME => Limit::Longer(one, other),
                Use::REVERSED => Limit::Longer(other, one),
                _ => Limit::Equal(one, other),
            });
            return Ok(());
        }
        if (kind, data, view.len()) != (Kind::of(&second), second.data(), second.len()) {
            return Err(Stop::Unsupported("types that differ in more than lifetimes"));
        }
        if matches!(kind, Kind::FnPtr | Kind::Dyn) && (types.has(one, LOOSE) || types.has(other, LOOSE)) {
            // It fits if some lifetimes for its own fit any that there may be for those of the other one.
            for (is_asked, sub, sup) in [(how.is_same(), one, other), (how.is_reversed(), other, one)] {
                if is_asked {
                    let any = &mut self.any;
                    let sup = self.infer.unbind_with(sup, &mut |infer| {
                        let new = infer.types.leaf(Kind::Late, BOUND - 1 - any.len() as u32);
                        any.push((new, infer.opened));
                        new
                    });
                    let sub = self.infer.unbind(sub);
                    self.relate_args(sub, sup, Use::SAME, asked)?;
                }
            }
            return Ok(());
        }
        self.relate_args(one, other, how, asked)
    }

    fn relate_args(&mut self, one: Term, other: Term, how: Use, asked: &mut Vec<Limit>) -> Checks<()> {
        let world = self.infer.world;
        let types = &self.infer.types;
        let (kind, data) = (types.kind(one), types.data(one));
        let (args, others) = (types.args(one), types.args(other));
        let last = args.len().saturating_sub(1);
        for (n, (&one, &other)) in args.iter().zip(&others).enumerate() {
            let how = match kind {
                Kind::Adt => how.inside(world.loader.uses(Def(data))[n]),
                Kind::Ref | Kind::Ptr if n == 0 => how.behind(data == 1),
                Kind::FnPtr if n < last => how.inside(Use::REVERSED),
                Kind::Dyn if n < last => how.inside(Use::EQUAL),
                Kind::Ref | Kind::FnPtr | Kind::Dyn | Kind::Slice | Kind::Array | Kind::Tuple | Kind::Pattern => how,
                _ => how.inside(Use::EQUAL),
            };
            self.relate(one, other, how, asked)?;
        }
        Ok(())
    }

    /// What has to hold so that a method can be called on its `self`. The type is written without lifetimes in the right
    /// form already.
    pub(super) fn receiver(&mut self, method: Def, of: Def, whole: &Whole) -> Checks<Vec<Limit>> {
        let world = self.infer.world;
        // Mostly it is written as the type itself or as references to it.
        let pointer = &self.outline.function(method).ok_or(NO_OUTLINE)?.pointer;
        let types = &self.infer.types;
        let (mut ty, mut regions) = (types.arg(pointer.term, 0), &pointer.regions[..]);
        while ty != whole.term && types.kind(ty) == Kind::Ref {
            (ty, regions) = (types.arg(ty, 0), &regions[1..]);
        }
        if ty == whole.term && regions.starts_with(&whole.regions) {
            return Ok(Vec::new());
        }
        let (pointer, itself) = (world.signature(method).pointer, world.type_of(of));
        let types = &self.infer.types;
        let receiver = types.arg(pointer, 0);
        let mut ty = receiver;
        while ty != itself && types.kind(ty) == Kind::Ref {
            ty = types.arg(ty, 0);
        }
        if ty == itself {
            return Ok(Vec::new());
        }
        self.ready()?;
        self.infer.opened = 0;
        self.demanded(|infer| {
            let itself = infer.normal(itself)?;
            let mut ours = Vec::new();
            let wanted = open(&mut infer.types, itself, &mut ours);
            let mut ty = infer.normal(receiver)?;
            for _ in 0..world.depth {
                let mut theirs = Vec::new();
                if open(&mut infer.types, ty, &mut theirs) == wanted {
                    infer.limits.extend(ours.iter().zip(theirs).map(|(&one, other)| Limit::Equal(one, other)));
                    return Ok(());
                }
                if infer.types.kind(ty) == Kind::Ref {
                    ty = infer.types.arg(ty, 0);
                    continue;
                }
                let target = world.known(Known::DerefTarget);
                let target = target.ok_or(Stop::Unsupported("a trait that `core` does not have"))?;
                let inner = infer.types.make(Kind::Alias, target.0, &[ty]);
                ty = infer.normal(inner)?;
            }
            Err(Stop::Unsupported("a method on something else, because of its lifetimes"))
        })
    }
}

/// Reads a signature in an `impl` next to that in the trait. A "no" may be wrong.
struct Reading<'a, 't, A> {
    types: &'a Types<'t>,
    outline: &'a Outline<A>,
    /// The trait.
    of: Def,
    /// Those of the `impl`.
    members: &'a [Member],
    /// The arguments of the trait, each with its lifetimes.
    given: Vec<(Term, &'a [Region])>,
    /// How many parameters the item has from the `impl`.
    outer: u32,
    /// The lifetimes that were not read yet.
    ours: &'a [Region],
    theirs: &'a [Region],
    /// Those that the two functions declare for their callers, and which of them stand for each other.
    late: [&'a [Def]; 2],
    names: Vec<(Def, Def)>,
}

impl<A: Abroad> Reading<'_, '_, A> {
    fn is_same(&mut self, one: Term, other: Term) -> bool {
        let types = self.types;
        if self.ours.is_empty() && self.theirs.is_empty() && !types.has(other, Flags::PARAM) {
            return one == other;
        }
        let (view, second) = (types.view(one), types.view(other));
        let (kind, data) = (Kind::of(&second), second.data());
        let (our_kind, our_data) = (Kind::of(&view), view.data());
        match kind {
            Kind::Param => match self.given.get(data as usize) {
                Some(&(term, regions)) => one == term && self.reads(regions),
                None => our_kind == kind && our_data == self.own(data),
            },
            Kind::Erased => our_kind == kind && self.is_same_lifetime(),
            Kind::Alias if (our_kind, our_data) != (kind, data) => self.is_value(one, other),
            _ => {
                (our_kind, our_data, view.len()) == (kind, data, second.len())
                    && (kind != Kind::Ref || self.is_same_lifetime())
                    && view.args().zip(second.args()).all(|(one, other)| self.is_same(one, other))
                    && (kind != Kind::Dyn || self.is_same_lifetime())
            }
        }
    }

    /// The number here of a parameter that the function in the trait declares.
    fn own(&self, number: u32) -> u32 {
        number - self.given.len() as u32 + self.outer
    }

    /// Whether these lifetimes come next on our side.
    fn reads(&mut self, regions: &[Region]) -> bool {
        let rest = self.ours.strip_prefix(regions);
        self.ours = rest.unwrap_or_default();
        rest.is_some()
    }

    fn is_same_lifetime(&mut self) -> bool {
        let ([one, ours @ ..], [other, theirs @ ..]) = (self.ours, self.theirs) else { return false };
        (self.ours, self.theirs) = (ours, theirs);
        match (*one, *other) {
            (one, Region::Param(number)) => match self.given.get(number as usize) {
                Some(&(_, given)) => given == [one],
                None => one == Region::Param(self.own(number)),
            },
            (Region::Bound(one), Region::Bound(other)) => {
                // Which type binds a lifetime is not written next to it, so those are left to the solver.
                if !self.late[0].contains(&one) || !self.late[1].contains(&other) {
                    return false;
                }
                let known = self.names.iter().find(|name| name.0 == one || name.1 == other).copied();
                if known.is_none() {
                    self.names.push((one, other));
                }
                known.is_none_or(|known| known == (one, other))
            }
            (one, other) => one == other,
        }
    }

    /// Whether our side is what the `impl` says for an associated type of the trait.
    fn is_value(&mut self, one: Term, other: Term) -> bool {
        let types = self.types;
        let count = self.given.len();
        if types.view(other).len() != count || !is_identity(types, other, count) {
            return false;
        }
        for (arg, number) in types.view(other).args().zip(0..) {
            if types.kind(arg) == Kind::Erased {
                let Some((Region::Param(found), rest)) = self.theirs.split_first() else { return false };
                if *found != number {
                    return false;
                }
                self.theirs = rest;
            }
        }
        let declared = &self.outline.any_supers(self.of).members;
        let Some(declared) = declared.iter().find(|one| one.def == types.def(other)) else { return false };
        let value = self.members.iter().find(|one| one.kind == MemberKind::Type && one.name == declared.name);
        let value = value.and_then(|value| self.outline.whole(value.def));
        value.is_some_and(|value| one == value.term && self.reads(&value.regions))
    }
}

/// Whether two signatures differ in nothing but in the names of their own lifetimes.
fn same(types: &Types<'_>, one: Term, other: Term, names: &mut Vec<(Term, Term)>) -> bool {
    let (view, second) = (types.view(one), types.view(other));
    if !view.flags().has_any(LOOSE) {
        return one == other;
    }
    let is_named = |kind, data| kind == Kind::Late && data < BOUND;
    let (kind, second_kind) = (Kind::of(&view), Kind::of(&second));
    if is_named(kind, view.data()) && is_named(second_kind, second.data()) {
        let known = names.iter().find(|name| name.0 == one || name.1 == other).copied();
        if known.is_none() {
            names.push((one, other));
        }
        return known.is_none_or(|known| known == (one, other));
    }
    (kind, view.data(), view.len()) == (second_kind, second.data(), second.len())
        && view.args().zip(second.args()).all(|(one, other)| same(types, one, other, names))
}
