//! Whether an `impl` may stand where it is and next to all others (plan §11, and spike K10 in §26.3).
//!
//! What is allowed follows rustc at 6f5af70d5 (MIT or Apache-2.0): `rustc_hir_analysis/src/coherence/mod.rs`,
//! `rustc_hir_analysis/src/coherence/orphan.rs`, `rustc_hir_analysis/src/coherence/unsafety.rs`,
//! `rustc_hir_analysis/src/coherence/inherent_impls.rs`, `rustc_hir_analysis/src/coherence/inherent_impls_overlap.rs`,
//! `rustc_trait_selection/src/traits/coherence.rs` and `rustc_next_trait_solver/src/coherence.rs`.
//!
//! Two implementations are apart if no types fit both headers, or if a clause of one of them does not hold for those that
//! do. The second needs a "no" that no other crate can turn into a "yes", so the solver works in a mode where a goal stays
//! open if one could ([`Infer::is_knowable`]). Lifetimes do not count: implementations that differ in nothing else are
//! left to rustc.

use std::collections::HashMap;

use frc_base::{Flags, Interner, Term, Terms};

use crate::collect::{Abroad, Outline};
use crate::facts::{Alike, Clause, Fast, Loader, TypeHead, World, is_fixed};
use crate::home::{Home, clause};
use crate::infer::{Checks, Infer, Stop};
use crate::solve::Answer;
use crate::types::{Def, Kind, Name, Types};
use crate::wellformed::NO_OUTLINE;
use crate::written::{ItemId, ItemKind, Many, Member, Written};

pub(crate) struct Coherence<'w, 's, A> {
    /// Without clauses, and with [`Infer::in_coherence`].
    infer: Infer<'w, 's, Home<'w, 's, A>>,
    written: &'w Written,
    outline: &'w Outline<A>,
    /// The `impl`s without a trait that have something with this name for types with this head, in the order of the crate.
    named: HashMap<(TypeHead, Name), Vec<ItemId>, Fast>,
}

impl<'w, 's, A: Abroad + Loader> Coherence<'w, 's, A> {
    pub fn new(
        written: &'w Written,
        outline: &'w Outline<A>,
        world: &'w World<Home<'w, 's, A>>,
        terms: &'s Terms,
    ) -> Self {
        let mut infer = Infer::new(world, Interner::with_cache(terms, 0));
        infer.in_coherence = true;
        let mut named: HashMap<_, Vec<_>, _> = HashMap::default();
        for (number, item) in (0..).zip(&written.items) {
            let ItemKind::Impl { of_trait: None, members, .. } = item.kind else { continue };
            let Some(head) = outline.whole(item.def).and_then(|ty| infer.types.head(ty.term)) else { continue };
            for member in &written.members[members] {
                named.entry((head, member.name)).or_default().push(ItemId(number));
            }
        }
        Coherence { infer, written, outline, named }
    }

    /// Looks at an `impl`. Of two that overlap, the later one is refused. Meanwhile it uses the cache of `lender`.
    pub fn check(&mut self, id: ItemId, lender: &mut Interner<'s>) -> Checks<()> {
        lender.trade_cache(&mut self.infer.types.terms);
        let result = self.look_at(id);
        lender.trade_cache(&mut self.infer.types.terms);
        result
    }

    fn look_at(&mut self, id: ItemId) -> Checks<()> {
        let item = self.written.item(id);
        let ItemKind::Impl { is_unsafe, members, .. } = item.kind else { return Ok(()) };
        self.infer.steps = 0;
        let result = match self.outline.header(item.def).ok_or(NO_OUTLINE)? {
            Some(header) => {
                self.belongs(item.def, header.term, is_unsafe).and_then(|()| self.alone(item.def, header.term))
            }
            None => self.inherent(id, members),
        };
        if result.is_err() {
            self.infer.next_body(&[]);
        }
        result
    }

    /// Whether this crate may have the `impl` of a trait at all.
    fn belongs(&mut self, item: Def, header: Term, is_unsafe: bool) -> Checks<()> {
        let world = self.infer.world;
        let types = &self.infer.types;
        let of = types.def(header);
        let me = types.arg(header, 0);
        let facts = world.a_trait(of);
        if facts.has_rules {
            return Err(Stop::Unsupported("an `impl` of a trait with rules of its own"));
        }
        if self.outline.any_supers(of).is_unsafe != is_unsafe {
            return Err(Stop::Mismatch("a trait and an `impl` of which one is unsafe"));
        }
        let kind = types.kind(me);
        if kind == Kind::Dyn {
            let shape = world.shape(types.data(me));
            let is_super = |principal: Def| {
                let mut supers = self.outline.any_supers(principal).clauses.list.iter().filter_map(clause);
                principal == of || supers.any(|one| matches!(one, Clause::Trait(one) if types.def(one) == of))
            };
            if shape.autos.contains(&of) || shape.principal.is_some_and(is_super) {
                return Err(Stop::Mismatch("a `dyn` type has this trait already"));
            }
        }
        let is_local = world.loader.is_local(of);
        if facts.is_auto {
            let fits = match kind {
                Kind::Adt | Kind::Foreign => is_local || world.loader.is_local(types.def(me)),
                // For a parameter it depends on whether it has to be `Sized`.
                Kind::Dyn | Kind::Alias | Kind::Param => false,
                _ => is_local,
            };
            if !fits {
                return Err(Stop::Mismatch("an auto trait for such a type"));
            }
        }
        if is_local {
            return Ok(());
        }
        let is_ours = self.infer.probe(|infer| {
            let args = infer.fresh_args(item, |_| None);
            let header = infer.instance(header, &args)?;
            Ok(infer.is_ours(header))
        })?;
        if is_ours { Ok(()) } else { Err(Stop::Mismatch("a trait of another crate for types of others")) }
    }

    /// Whether no other `impl` of the trait is for the same types.
    fn alone(&mut self, item: Def, header: Term) -> Checks<()> {
        let world = self.infer.world;
        let types = &self.infer.types;
        let of = types.def(header);
        if world.a_trait(of).is_marker {
            return Ok(());
        }
        let impls = world.impls(of);
        let me = types.arg(header, 0);
        let near = |alike: &'w Alike| alike.near(header, me, types, world, |arg| is_fixed(types, arg));
        let same_head = match types.head(me) {
            Some(head) => impls.by_head.get(&head).into_iter().flat_map(near).collect(),
            None => impls.by_head.values().map(|alike| &alike.all[..]).collect::<Vec<_>>(),
        };
        for &other in same_head.into_iter().flatten().chain(&impls.blanket) {
            // Two of this crate meet once.
            if other == item || other > item && world.loader.is_local(other) {
                continue;
            }
            let theirs = world.implementation(other).trait_ref.expect("an impl of a trait has a header");
            self.apart([(item, header), (other, theirs)])?;
        }
        Ok(())
    }

    /// Whether an `impl` without a trait is for a type of this crate, and nothing in it is there twice.
    fn inherent(&mut self, id: ItemId, members: Many<Member>) -> Checks<()> {
        let world = self.infer.world;
        let item = self.written.item(id).def;
        let ty = self.outline.whole(item).ok_or(NO_OUTLINE)?.term;
        let types = &self.infer.types;
        let owner = match types.kind(ty) {
            Kind::Adt | Kind::Foreign => Some(types.def(ty)),
            Kind::Dyn => world.shape(types.data(ty)).principal,
            _ => None,
        };
        if !owner.is_some_and(|owner| world.loader.is_local(owner)) {
            return Err(Stop::Mismatch("an `impl` for a type of another crate"));
        }
        let head = types.head(ty).ok_or(Stop::Unsupported("a type without a head"))?;
        let mut others = Vec::new();
        for member in &self.written.members[members] {
            let all = &self.named[&(head, member.name)];
            let own = all.partition_point(|other| other.0 < id.0);
            if all.get(own + 1) == Some(&id) {
                return Err(Stop::Mismatch("a name that an `impl` has twice"));
            }
            others.extend_from_slice(&all[..own]);
        }
        others.sort_unstable_by_key(|other| other.0);
        others.dedup();
        for other in others {
            let other = self.written.item(other).def;
            let theirs = self.outline.whole(other).ok_or(NO_OUTLINE)?.term;
            self.apart([(item, ty), (other, theirs)])?;
        }
        Ok(())
    }

    /// Whether two implementations with these headers have no types in common.
    fn apart(&mut self, both: [(Def, Term); 2]) -> Checks<()> {
        let world = self.infer.world;
        if !may_meet(&self.infer.types, both[0].1, both[1].1) {
            return Ok(());
        }
        let common = self.infer.probe(|infer| {
            let args = both.map(|(item, _)| infer.fresh_args(item, |_| None));
            let one = infer.instance(both[0].1, &args[0])?;
            let other = infer.instance(both[1].1, &args[1])?;
            infer.unify(one, other)?;
            for ((item, _), args) in both.iter().zip(&args) {
                infer.register_clauses(world.clauses(*item), args)?;
            }
            infer.finish()
        });
        match common {
            Ok(Answer::No) | Err(Stop::Mismatch(_)) => Ok(()),
            Ok(_) => Err(Stop::Mismatch("another `impl` may be for the same type")),
            Err(stop) => Err(stop),
        }
    }
}

/// Whether two headers could be equal if the parameters in each of them were chosen for that.
fn may_meet(types: &Types<'_>, one: Term, other: Term) -> bool {
    let (one, other) = (types.view(one), types.view(other));
    let (kind, other_kind) = (Kind::of(&one), Kind::of(&other));
    let is_open = |kind| matches!(kind, Kind::Param | Kind::Alias | Kind::Rigid | Kind::Opaque);
    is_open(kind)
        || is_open(other_kind)
        || kind == other_kind
            && one.data() == other.data()
            && one.len() == other.len()
            && one.args().zip(other.args()).all(|(one, other)| may_meet(types, one, other))
}

impl<L: Loader> Infer<'_, '_, L> {
    /// Whether no crate but those that are known here can have an implementation for this trait and these arguments, now or
    /// in a later version. Only then does it mean anything that there is none.
    pub(crate) fn is_knowable(&self, of: Term) -> bool {
        let trait_ref = self.types.view(of);
        if trait_ref.args().any(|arg| self.may_be_theirs(arg)) {
            return false;
        }
        let of_trait = Def(trait_ref.data());
        self.world.loader.is_local(of_trait) || self.world.a_trait(of_trait).is_fundamental || self.is_ours(of)
    }

    /// Whether a crate that uses this one could put a type of its own in the place of a variable, so that it may have the
    /// implementation.
    fn may_be_theirs(&self, ty: Term) -> bool {
        let ty = self.shallow(ty);
        match self.types.kind(ty) {
            Kind::Var => true,
            Kind::Alias | Kind::Rigid | Kind::Opaque => self.types.has(ty, Flags::INFER),
            _ => self.seen_through(ty).into_iter().any(|part| self.may_be_theirs(part)),
        }
    }

    /// Whether this crate may implement a trait of another one with these arguments: a type of this crate is among them,
    /// and no variable comes before it.
    pub(crate) fn is_ours(&self, trait_ref: Term) -> bool {
        self.types.args(trait_ref).into_iter().find_map(|arg| self.owner(arg)).unwrap_or(false)
    }

    /// Whether the first type or variable that counts in this one belongs to this crate.
    fn owner(&self, ty: Term) -> Option<bool> {
        let ty = self.shallow(ty);
        let world = self.world;
        match self.types.kind(ty) {
            Kind::Var | Kind::Alias | Kind::Rigid | Kind::Opaque => Some(false),
            Kind::Adt | Kind::Foreign if world.loader.is_local(self.types.def(ty)) => Some(true),
            Kind::Dyn => {
                let principal = world.shape(self.types.data(ty)).principal;
                principal.is_some_and(|principal| world.loader.is_local(principal)).then_some(true)
            }
            _ => self.seen_through(ty).into_iter().find_map(|part| self.owner(part)),
        }
    }

    /// The parts of a type that count as if they stood in its place, because it is `#[fundamental]`.
    fn seen_through(&self, ty: Term) -> Vec<Term> {
        match self.types.kind(ty) {
            Kind::Ref => vec![self.types.arg(ty, 0)],
            Kind::Adt if !self.world.loader.is_local(self.types.def(ty)) => {
                let facts = self.world.adt(self.types.def(ty));
                let count = match (facts.is_fundamental, facts.is_box) {
                    (false, _) => 0,
                    // Without its allocator.
                    (true, true) => 1,
                    (true, false) => usize::MAX,
                };
                self.types.view(ty).args().take(count).collect()
            }
            _ => Vec::new(),
        }
    }
}
