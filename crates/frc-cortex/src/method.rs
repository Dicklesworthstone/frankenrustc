//! What `x.name()` and `Type::name` mean (plan §11.5).
//!
//! The order of candidates follows `rustc_hir_typeck/src/method/probe.rs`, and what happens to the receiver follows
//! `rustc_hir_typeck/src/method/confirm.rs`, both at 6f5af70d5 (MIT or Apache-2.0).

use frc_base::Term;

use crate::facts::{Clause, Known, Loader, Lookup, Member, MemberKind, ParamKind, Skips};
use crate::infer::{Checks, Infer, Stop};
use crate::solve::{Answer, Fit};
use crate::types::{Def, Kind, Name};

/// Where a candidate comes from.
#[derive(Clone, Copy)]
enum How {
    /// An inherent impl.
    Impl,
    /// A trait in scope, whose arguments are not known.
    Trait,
    /// A trait that the type is known to have, with these arguments: from a clause about a parameter, or of a `dyn` type.
    Known(Term),
}

#[derive(Clone, Copy)]
struct Candidate {
    member: Member,
    how: How,
}

/// The item that a name means.
pub(crate) struct Pick {
    candidate: Candidate,
    /// The type of the receiver after all adjustments, or the type before `::`.
    pub on: Term,
}

impl Pick {
    /// Otherwise it is a constant.
    pub fn is_function(&self) -> bool {
        self.candidate.member.kind != MemberKind::Const
    }
}

/// One type that a receiver can be dereferenced to.
struct Step {
    ty: Term,
    behind_pointer: bool,
    /// It is a slice made from an array.
    is_unsized: bool,
}

/// A function that is called, for its arguments.
pub(crate) struct Callee {
    /// The function with its generic arguments.
    pub item: Term,
    /// Without the receiver.
    pub inputs: Vec<Term>,
    pub output: Term,
    pub is_variadic: bool,
}

/// A name that is searched, and who asks.
#[derive(Clone, Copy)]
pub(crate) struct Search<'a> {
    pub name: Name,
    pub lookup: Lookup,
    pub modules: &'a [Def],
    pub skips: Skips,
}

impl Search<'_> {
    fn may_use(&self, visible_in: Option<Def>) -> bool {
        visible_in.is_none_or(|module| self.modules.contains(&module))
    }
}

impl<L: Loader> Infer<'_, '_, L> {
    /// Whether nothing speaks against a trait goal. It has no effect.
    pub fn may_hold(&mut self, goal: Term) -> Checks<bool> {
        let goal = self.resolve(goal);
        let answer = self.probe(|this| match this.prove(goal)? {
            Answer::Yes => this.finish(),
            other => Ok(other),
        })?;
        Ok(answer != Answer::No)
    }

    /// The type behind `*`, and whether that takes a call of `deref`.
    pub fn deref(&mut self, ty: Term, pointers: bool) -> Checks<Option<(Term, bool)>> {
        let ty = self.known(ty)?;
        let world = self.world;
        match self.types.kind(ty) {
            Kind::Ref => return Ok(Some((self.types.arg(ty, 0), false))),
            Kind::Ptr if pointers => return Ok(Some((self.types.arg(ty, 0), false))),
            Kind::Adt if world.adt(self.types.def(ty)).is_box => return Ok(Some((self.types.arg(ty, 0), false))),
            Kind::Adt | Kind::Param | Kind::Rigid | Kind::Opaque => {}
            _ => return Ok(None),
        }
        let (Some(of), Some(target)) = (world.known(Known::Deref), world.known(Known::DerefTarget)) else {
            return Ok(None);
        };
        if let Some(head) = self.types.head(ty)
            && !world.impls(of).by_head.contains_key(&head)
        {
            return Ok(None);
        }
        let goal = self.types.make(Kind::Trait, of.0, &[ty]);
        if !self.may_hold(goal)? {
            return Ok(None);
        }
        let alias = self.types.make(Kind::Alias, target.0, &[ty]);
        let target = self.normalize(alias)?;
        Ok(Some((self.known(target)?, true)))
    }

    /// Finds the method for `receiver.name()`.
    pub fn method(&mut self, receiver: Term, search: Search<'_>) -> Checks<Pick> {
        let mut steps = vec![Step { ty: self.demand(receiver)?, behind_pointer: false, is_unsized: false }];
        loop {
            let last = steps.last().expect("the first step is the receiver");
            let (ty, behind_pointer) = (last.ty, last.behind_pointer || self.types.kind(last.ty) == Kind::Ptr);
            let Some((next, _)) = self.deref(ty, true)? else { break };
            let next = self.demand(next)?;
            if steps.len() > 128 {
                return Err(Stop::Mismatch("endless dereferencing"));
            }
            steps.push(Step { ty: next, behind_pointer, is_unsized: false });
        }
        let last = steps.last().expect("the first step is the receiver");
        if self.types.kind(last.ty) == Kind::Array {
            let behind_pointer = last.behind_pointer;
            let element = self.types.arg(last.ty, 0);
            let ty = self.types.slice(element);
            steps.push(Step { ty, behind_pointer, is_unsized: true });
        }
        let mut inherent = Vec::new();
        for step in &steps {
            self.inherent_candidates(step.ty, search, true, &mut inherent)?;
        }
        let in_traits = self.trait_candidates(search, true);
        let mut skipped = false;
        for with_unstable in [false, true] {
            if with_unstable && !skipped {
                break;
            }
            for step in steps.iter().filter(|step| !step.behind_pointer) {
                let mut ways = [None; 4];
                if !step.is_unsized {
                    ways[0] = Some(step.ty);
                }
                for (n, way) in ways.iter_mut().enumerate() {
                    *way = match n {
                        0 => *way,
                        1 | 2 => Some(self.types.reference(step.ty, n == 2)),
                        _ if self.types.kind(step.ty) == Kind::Ptr && self.types.data(step.ty) == 1 => {
                            let to = self.types.arg(step.ty, 0);
                            Some(self.types.pointer(to, false))
                        }
                        _ => None,
                    };
                    let Some(on) = *way else { continue };
                    for candidates in [&inherent, &in_traits] {
                        let found = self.consider(on, candidates, Some(search.skips), with_unstable, &mut skipped)?;
                        if let Some(candidate) = found {
                            return Ok(Pick { candidate, on });
                        }
                    }
                }
            }
        }
        Err(Stop::Mismatch("no method found"))
    }

    /// Finds the function or constant for `Type::name`.
    pub fn member(&mut self, ty: Term, search: Search<'_>) -> Checks<Pick> {
        // For `<_>::default()` the traits in scope decide.
        let on = self.known(ty)?;
        let mut inherent = Vec::new();
        self.inherent_candidates(on, search, false, &mut inherent)?;
        let in_traits = self.trait_candidates(search, false);
        let mut skipped = false;
        for with_unstable in [false, true] {
            if with_unstable && !skipped {
                break;
            }
            for candidates in [&inherent, &in_traits] {
                if let Some(candidate) = self.consider(on, candidates, None, with_unstable, &mut skipped)? {
                    return Ok(Pick { candidate, on });
                }
            }
        }
        Err(Stop::Mismatch("no associated item found"))
    }

    fn trait_candidates(&self, search: Search<'_>, methods: bool) -> Vec<Candidate> {
        let all = self.world.in_scope(search.lookup).iter();
        all.filter(|member| !methods || member.kind == MemberKind::Method)
            .map(|&member| Candidate { member, how: How::Trait })
            .collect()
    }

    fn inherent_candidates(
        &mut self,
        ty: Term,
        search: Search<'_>,
        methods: bool,
        found: &mut Vec<Candidate>,
    ) -> Checks<()> {
        let world = self.world;
        let mut add = |member: Member, how: How| {
            let known = found.iter().any(|old| old.member.def == member.def && !matches!(how, How::Known(_)));
            if !known && (!methods || member.kind == MemberKind::Method) && search.may_use(member.visible_in) {
                found.push(Candidate { member, how });
            }
        };
        match self.types.kind(ty) {
            Kind::Param => {
                for &clause in self.environment {
                    if let Clause::Trait(of) = clause
                        && self.types.arg(of, 0) == ty
                        && let Some(&member) = world.a_trait(self.types.def(of)).members.get(&search.name)
                    {
                        add(member, How::Known(of));
                    }
                }
                return Ok(());
            }
            Kind::Dyn => {
                let shape = world.shape(self.types.data(ty));
                if let Some(principal) = shape.principal {
                    let args = self.principal_args(ty, shape.args);
                    let itself = self.types.make(Kind::Trait, principal.0, &args);
                    let facts = world.a_trait(principal);
                    if let Some(&member) = facts.members.get(&search.name) {
                        add(member, How::Known(itself));
                    }
                    for &clause in &facts.supers {
                        if let Clause::Trait(of) = clause
                            && let Some(&member) = world.a_trait(self.types.def(of)).members.get(&search.name)
                        {
                            add(member, How::Known(self.instance(of, &args)?));
                        }
                    }
                }
            }
            _ => {}
        }
        if let Some(head) = self.types.head(ty)
            && head.kind != Kind::Closure
            && head.kind != Kind::Coroutine
            && head.kind != Kind::FnDef
            && let Some(members) = world.inherent(head).get(&search.name)
        {
            for &member in members {
                add(member, How::Impl);
            }
        }
        Ok(())
    }

    /// The candidate that applies. For a method call, `skips` says what it does not find.
    fn consider(
        &mut self,
        on: Term,
        candidates: &[Candidate],
        skips: Option<Skips>,
        with_unstable: bool,
        skipped: &mut bool,
    ) -> Checks<Option<Candidate>> {
        let mut applicable: Vec<Candidate> = Vec::new();
        for &candidate in candidates {
            if !self.is_hidden(on, candidate, skips) && self.applies(on, candidate, skips.is_some())? {
                applicable.push(candidate);
            }
        }
        if let [first, _, ..] = applicable[..]
            && !matches!(first.how, How::Impl)
            && applicable.iter().all(|other| other.member.of == first.member.of)
        {
            return Ok(Some(Candidate { how: How::Trait, ..first }));
        }
        if !with_unstable {
            let all = applicable.len();
            applicable.retain(|candidate| !candidate.member.is_unstable);
            *skipped |= applicable.len() < all;
        }
        match applicable[..] {
            [] => Ok(None),
            [one] => Ok(Some(one)),
            _ => Err(Stop::Mismatch("several items apply")),
        }
    }

    /// Whether a method call of an older edition passes over a trait for this type, as in `[1, 2].into_iter()`.
    fn is_hidden(&self, on: Term, candidate: Candidate, skips: Option<Skips>) -> bool {
        let Some(skips) = skips.filter(|&skips| skips != Skips::default()) else { return false };
        let How::Trait = candidate.how else { return false };
        let marks = self.world.a_trait(candidate.member.of).skips;
        match self.types.kind(on) {
            Kind::Array => skips.arrays && marks.arrays,
            Kind::Adt if skips.boxed_slices && marks.boxed_slices => {
                self.world.adt(self.types.def(on)).is_box && self.kind(self.types.arg(on, 0)) == Kind::Slice
            }
            _ => false,
        }
    }

    /// The type that a candidate is for, with the parameters of its impl or trait.
    fn pattern(&mut self, candidate: Candidate, methods: bool) -> Term {
        let world = self.world;
        match candidate.how {
            _ if methods => world.signature(candidate.member.def).inputs[0],
            How::Impl => world.implementation(candidate.member.of).self_type,
            How::Trait | How::Known(_) => self.types.leaf(Kind::Param, 0),
        }
    }

    fn applies(&mut self, on: Term, candidate: Candidate, methods: bool) -> Checks<bool> {
        let world = self.world;
        let Member { def, of, .. } = candidate.member;
        let pattern = self.pattern(candidate, methods);
        let mut slots = vec![None; world.generics(def).params.len().max(1)];
        let fit = self.fit(pattern, on, &mut slots);
        if fit == Fit::No {
            return Ok(false);
        }
        if let How::Known(trait_ref) = candidate.how {
            let args = self.types.args(trait_ref);
            return Ok(self.probe(|this| {
                let args = this.fresh_args(def, |n| args.get(n).copied());
                this.instance(pattern, &args).is_ok_and(|pattern| this.unify(pattern, on).is_ok())
            }));
        }
        let clauses = world.clauses(of);
        let is_impl = matches!(candidate.how, How::Impl);
        if is_impl && fit == Fit::Yes && clauses.is_empty() {
            return Ok(true);
        }
        let count = world.generics(def).outer;
        if !is_impl && fit == Fit::Yes && count == 1 {
            let goal = self.types.make(Kind::Trait, of.0, &[slots[0].expect("the receiver mentions Self")]);
            return self.may_hold(goal);
        }
        let answer = self.probe(|this| {
            let args = this.fresh_args(def, |n| if fit == Fit::Yes { slots[n] } else { None });
            if fit == Fit::Open {
                let pattern = this.instance(pattern, &args)?;
                if this.unify(pattern, on).is_err() {
                    return Ok(Answer::No);
                }
            }
            if is_impl {
                this.register_clauses(clauses, &args)?;
                return this.finish();
            }
            let goal = this.types.make(Kind::Trait, of.0, &args[..count]);
            match this.prove(goal)? {
                Answer::Yes => this.finish(),
                other => Ok(other),
            }
        })?;
        Ok(answer != Answer::No)
    }

    /// Settles on a candidate. Returns the item with its generic arguments, of which the last are written ones if there
    /// are any.
    pub fn confirm(&mut self, pick: &Pick, written: &[Term], methods: bool) -> Checks<(Def, Vec<Term>)> {
        let world = self.world;
        let candidate = pick.candidate;
        let def = candidate.member.def;
        let generics = world.generics(def);
        let pattern = self.pattern(candidate, methods);
        let mut slots = vec![None; generics.params.len().max(1)];
        let mut fit = self.fit(pattern, pick.on, &mut slots);
        if let How::Known(trait_ref) = candidate.how {
            for (slot, arg) in slots.iter_mut().zip(self.types.args(trait_ref)) {
                *slot = Some(arg);
            }
            fit = Fit::Yes.max(fit);
        } else if fit != Fit::Yes {
            slots.fill(None);
        }
        // Lifetimes are not among the written arguments.
        let own = slots.iter_mut().zip(&generics.params).skip(generics.outer);
        for ((slot, _), &arg) in own.filter(|(_, param)| **param != ParamKind::Region).zip(written) {
            *slot = Some(arg);
        }
        let args = self.fresh_args(def, |n| slots[n]);
        if fit != Fit::Yes || matches!(candidate.how, How::Known(_)) {
            let pattern = self.instance(pattern, &args)?;
            self.unify(pattern, pick.on)?;
        }
        self.register_clauses(world.clauses(def), &args)?;
        Ok((def, args))
    }

    /// The function with these arguments, for a call with a receiver.
    pub fn callee(&mut self, def: Def, args: &[Term]) -> Checks<Callee> {
        let signature = self.world.signature(def);
        let inputs = signature.inputs[1..].iter().map(|&input| self.instance(input, args)).collect::<Checks<_>>()?;
        let output = self.instance(signature.output, args)?;
        let item = self.types.make(Kind::FnDef, def.0, args);
        Ok(Callee { item, inputs, output, is_variadic: signature.is_variadic })
    }
}
