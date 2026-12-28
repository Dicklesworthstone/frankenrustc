//! Trait goals and associated types (plan §11.13).
//!
//! The rules are those that spike K6 compared with rustc. A goal with variables is decided only if a single candidate is
//! left, and deciding it may give values to variables. A goal without variables is answered once.

use frc_base::{Flags, Term};

use crate::facts::{Clause, Known, Loader, ParamKind};
use crate::infer::{Checks, Goal, Infer, Stop};
use crate::types::{ALIAS, Def, Kind};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Answer {
    Yes,
    No,
    Maybe,
}

/// Whether an impl header covers a goal.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Fit {
    Yes,
    /// It takes unification to find out.
    Open,
    No,
}

/// The implementations that may apply to a goal.
enum Choice {
    None,
    One(Def),
    Many,
}

impl<L: Loader> Infer<'_, '_, L> {
    pub fn step(&mut self, goal: Goal) -> Checks<Answer> {
        match goal {
            Goal::Clause(Clause::Trait(of)) => self.prove(of),
            Goal::Clause(Clause::Projection(alias, value)) => {
                let alias = self.resolve(alias);
                Ok(match self.project(alias)? {
                    Some(known) if self.unify(known, value).is_ok() => Answer::Yes,
                    Some(_) => Answer::No,
                    None => Answer::Maybe,
                })
            }
            Goal::Equal(a, b) if self.is_open(a) && self.is_open(b) && self.shallow(a) != self.shallow(b) => {
                Ok(Answer::Maybe)
            }
            Goal::Equal(a, b) => Ok(if self.unify(a, b).is_ok() { Answer::Yes } else { Answer::No }),
        }
    }

    /// Which cache is right for a term: what mentions no parameter means the same in all bodies.
    fn cache(&self, term: Term) -> usize {
        usize::from(self.types.has(term, Flags::PARAM))
    }

    /// Answers a trait goal. What it depends on becomes pending if the goal has variables.
    pub fn prove(&mut self, goal: Term) -> Checks<Answer> {
        let goal = self.resolve(goal);
        if self.types.has(goal, Flags::INFER) {
            return self.candidates(goal);
        }
        let cache = self.cache(goal);
        if let Some(&known) = self.answers[cache].get(&goal) {
            return Ok(known);
        }
        if let Some(at) = self.active.iter().position(|&active| active == goal) {
            self.relied_on = self.relied_on.min(at);
            let facts = self.world.a_trait(self.types.def(goal));
            let holds = facts.is_auto || facts.known == Some(Known::Sized);
            return Ok(if holds { Answer::Yes } else { Answer::No });
        }
        let at = self.active.len();
        if at > 100 {
            return Err(Stop::Unsupported("goals nested too deeply"));
        }
        self.active.push(goal);
        let relied_on = std::mem::replace(&mut self.relied_on, usize::MAX);
        // The answer is kept, so it must not depend on where the goal came up.
        let choices = std::mem::replace(&mut self.choices, 0);
        let answer = self.probe(|this| {
            Ok(match this.candidates(goal)? {
                Answer::Yes => this.finish(),
                other => other,
            })
        });
        self.choices = choices;
        self.active.pop();
        if self.relied_on >= at {
            if answer? == Answer::No {
                self.refused.push(goal);
            }
            self.answers[cache].insert(goal, answer?);
            self.relied_on = relied_on;
        } else {
            self.relied_on = self.relied_on.min(relied_on);
        }
        answer
    }

    fn candidates(&mut self, goal: Term) -> Checks<Answer> {
        let world = self.world;
        let of = self.types.def(goal);
        let facts = world.a_trait(of);
        let me = self.types.arg(goal, 0);
        let kind = self.types.kind(me);
        // Clauses come before the structure of a type: `where (A, B): Clone` holds whatever `A` is.
        if kind == Kind::Tuple
            && let Some(answer) = self.by_clauses(self.environment, None, goal)?
        {
            return Ok(answer);
        }
        let builtin = facts.known.and_then(|known| self.builtin(known, of, me, kind));
        if builtin == Some(Answer::Yes) {
            return Ok(Answer::Yes);
        }
        if kind == Kind::Var {
            return Ok(Answer::Maybe);
        }
        if let Some(answer) = self.by_clauses(self.environment, None, goal)? {
            return Ok(answer);
        }
        if let Some(answer) = builtin {
            return Ok(answer);
        }
        if facts.is_alias {
            let args = self.types.args(goal);
            for &clause in world.clauses(of) {
                let clause = self.clause(clause, &args)?;
                if clause != Clause::Trait(goal) {
                    self.register(Goal::Clause(clause));
                }
            }
            return Ok(Answer::Yes);
        }
        match kind {
            Kind::Rigid | Kind::Opaque => {
                if let Some(answer) = self.by_bounds(me, goal)? {
                    return Ok(answer);
                }
            }
            Kind::Dyn => {
                let shape = world.shape(self.types.data(me));
                if shape.autos.contains(&of) {
                    return Ok(Answer::Yes);
                }
                if let Some(principal) = shape.principal {
                    let args = self.principal_args(me, shape.args);
                    if principal == of {
                        let itself = self.types.make(Kind::Trait, of.0, &args);
                        return Ok(self.equal(itself, goal));
                    }
                    if let Some(answer) = self.by_clauses(&world.a_trait(principal).supers, Some(&args), goal)? {
                        return Ok(answer);
                    }
                }
            }
            Kind::Coroutine if facts.known == Some(Known::Future) => return Ok(Answer::Yes),
            Kind::FnDef | Kind::FnPtr | Kind::Closure => {
                if let Some(Known::Fn | Known::FnMut | Known::FnOnce) = facts.known
                    && let Some((inputs, _)) = self.callable(me)?
                {
                    let asked = self.types.arg(goal, 1);
                    return Ok(self.equal(asked, inputs));
                }
            }
            _ => {}
        }
        if facts.is_auto {
            return self.auto(goal, of, me, kind);
        }
        match self.choose(goal, of, me, kind)? {
            Choice::None => Ok(Answer::No),
            Choice::Many => Ok(Answer::Maybe),
            Choice::One(found) if world.implementation(found).is_negative => Ok(Answer::No),
            Choice::One(found) => Ok(if self.apply(found, goal).is_ok() { Answer::Yes } else { Answer::No }),
        }
    }

    fn equal(&mut self, a: Term, b: Term) -> Answer {
        if self.unify(a, b).is_ok() { Answer::Yes } else { Answer::No }
    }

    /// The arguments of the principal trait of a `dyn` type, with the type itself as `Self`.
    pub fn principal_args(&self, dynamic: Term, count: usize) -> Vec<Term> {
        std::iter::once(dynamic).chain(self.types.view(dynamic).args().take(count)).collect()
    }

    /// Looks for the goal among clauses. No answer means that none of them is about it.
    fn by_clauses(&mut self, clauses: &[Clause], args: Option<&[Term]>, goal: Term) -> Checks<Option<Answer>> {
        let of = self.types.data(goal);
        let mut found = None;
        let mut several = false;
        for &clause in clauses {
            let Clause::Trait(clause) = clause else { continue };
            if self.types.data(clause) != of {
                continue;
            }
            let clause = match args {
                Some(args) => self.instance(clause, args)?,
                None => clause,
            };
            if clause == goal {
                return Ok(Some(Answer::Yes));
            }
            if found != Some(clause) && self.may_equal(clause, goal) {
                several |= found.is_some();
                found = Some(clause);
            }
        }
        Ok(match found {
            None => None,
            Some(_) if several => Some(Answer::Maybe),
            Some(clause) => Some(self.equal(clause, goal)),
        })
    }

    /// What the declarations of associated and opaque types say. `type Outer: Trait<Inner: Bound>` is a bound of the outer
    /// type about the inner one, so the search goes outwards.
    fn by_bounds(&mut self, me: Term, goal: Term) -> Checks<Option<Answer>> {
        let mut ty = me;
        while let Kind::Rigid | Kind::Opaque = self.types.kind(ty) {
            let args = self.types.args(ty);
            let bounds = self.world.bounds(self.types.def(ty));
            if let Some(answer) = self.by_clauses(bounds, Some(&args), goal)? {
                return Ok(Some(answer));
            }
            match args.first() {
                Some(&outer) => ty = outer,
                None => break,
            }
        }
        Ok(None)
    }

    /// Whether two terms could become equal. Parameters stand for themselves here.
    fn may_equal(&self, a: Term, b: Term) -> bool {
        let (a, b) = (self.shallow(a), self.shallow(b));
        if a == b {
            return true;
        }
        let (view, other) = (self.types.view(a), self.types.view(b));
        match (Kind::of(&view), Kind::of(&other)) {
            (Kind::Var | Kind::Alias, _) | (_, Kind::Var | Kind::Alias) => true,
            (Kind::IntVar, kind) | (kind, Kind::IntVar) => kind.is_integral(),
            (Kind::FloatVar, kind) | (kind, Kind::FloatVar) => kind.is_float(),
            (kind, other_kind) => {
                kind == other_kind
                    && view.data() == other.data()
                    && view.len() == other.len()
                    && !view.is_empty()
                    && view.args().zip(other.args()).all(|(one, two)| self.may_equal(one, two))
            }
        }
    }

    /// Traits whose answer follows from the head of the type.
    fn builtin(&mut self, known: Known, of: Def, me: Term, kind: Kind) -> Option<Answer> {
        use Kind::*;
        let yes = Some(Answer::Yes);
        let no = Some(Answer::No);
        match known {
            Known::MetaSized | Known::PointeeSized | Known::Destruct | Known::Pointee | Known::DiscriminantKind => {
                return yes;
            }
            Known::Tuple if kind != Var => return if kind == Tuple { yes } else { None },
            Known::FnPtrTrait if kind != Var && kind != Param => return if kind == FnPtr { yes } else { no },
            _ => {}
        }
        let sized = known == Known::Sized;
        let copied = matches!(known, Known::Copy | Known::Clone);
        if !sized && !copied {
            return None;
        }
        match kind {
            IntVar | FloatVar if sized => yes,
            // `{integer}: Clone` stays open in rustc until the type is known, although every candidate has it.
            Var | IntVar | FloatVar | Param | Rigid | Opaque | Alias => None,
            Str | Slice | Dyn => no,
            Bool | Char | Int | Uint | Float | Never | FnDef | FnPtr | Ptr => yes,
            Ref => {
                if sized || self.types.data(me) == 0 {
                    yes
                } else {
                    no
                }
            }
            // What a closure captures is found out after its types.
            Array | Closure | Coroutine | Pattern if sized => yes,
            Closure => yes,
            Pattern => {
                let on = self.types.arg(me, 0);
                self.parts(of, &[on]);
                yes
            }
            Tuple => {
                let parts = self.types.args(me);
                let skipped = if sized { parts.len().saturating_sub(1) } else { 0 };
                self.parts(of, &parts[skipped..]);
                yes
            }
            Adt if sized => {
                let world = self.world;
                if let Some(last) = world.adt(self.types.def(me)).sized_if {
                    let args = self.types.args(me);
                    match self.instance(last, &args) {
                        Ok(last) => self.parts(of, &[last]),
                        Err(_) => return no,
                    }
                }
                yes
            }
            _ => None,
        }
    }

    /// The goal holds if it holds for these types.
    fn parts(&mut self, of: Def, parts: &[Term]) {
        for &part in parts {
            let goal = self.types.make(Kind::Trait, of.0, &[part]);
            self.register(Goal::Clause(Clause::Trait(goal)));
        }
    }

    /// Auto traits: if there are implementations for the head of the type they decide, otherwise the parts of the type.
    fn auto(&mut self, goal: Term, of: Def, me: Term, kind: Kind) -> Checks<Answer> {
        if self.types.has(goal, Flags::INFER) {
            // The answer cannot tell anything about the variables.
            return Ok(Answer::Maybe);
        }
        let world = self.world;
        let impls = world.impls(of);
        let head = self.types.head(me);
        if !impls.blanket.is_empty() || head.is_some_and(|head| impls.by_head.contains_key(&head)) {
            return Ok(match self.choose(goal, of, me, kind)? {
                Choice::None => Answer::No,
                Choice::Many => Answer::Maybe,
                Choice::One(found) if world.implementation(found).is_negative => Answer::No,
                Choice::One(found) => {
                    self.apply(found, goal)?;
                    Answer::Yes
                }
            });
        }
        match kind {
            Kind::Param | Kind::Rigid | Kind::Dyn | Kind::Foreign => return Ok(Answer::No),
            Kind::Coroutine if world.is(of, Known::Unpin) => return Ok(Answer::No),
            // Its hidden type decides, which another body knows.
            Kind::Opaque => return Ok(Answer::Yes),
            Kind::Ref | Kind::Ptr | Kind::Slice | Kind::Array | Kind::Pattern => {
                let to = self.types.arg(me, 0);
                self.parts(of, &[to]);
            }
            Kind::Tuple => {
                let parts = self.types.args(me);
                self.parts(of, &parts);
            }
            Kind::Adt => {
                let args = self.types.args(me);
                let facts = world.adt(self.types.def(me));
                if facts.is_phantom {
                    self.parts(of, &args[..1]);
                }
                for field in facts.variants.iter().flat_map(|variant| &variant.fields) {
                    let ty = self.instance(field.ty, &args)?;
                    self.parts(of, &[ty]);
                }
            }
            _ => {}
        }
        Ok(Answer::Yes)
    }

    /// The inputs of something that can be called, as a tuple, and its output.
    pub fn callable(&mut self, ty: Term) -> Checks<Option<(Term, Term)>> {
        let pointer = match self.types.kind(ty) {
            Kind::FnDef => {
                let args = self.types.args(ty);
                let signature = self.world.signature(self.types.def(ty));
                self.instance(signature.pointer, &args)?
            }
            Kind::Closure => self.types.arg(ty, 0),
            Kind::FnPtr => ty,
            _ => return Ok(None),
        };
        let mut inputs = self.types.args(pointer);
        let output = inputs.pop().expect("a function pointer has an output");
        Ok(Some((self.types.tuple(&inputs), output)))
    }

    /// Finds the implementations for the goal.
    fn choose(&mut self, goal: Term, of: Def, me: Term, kind: Kind) -> Checks<Choice> {
        let world = self.world;
        let impls = world.impls(of);
        let mut found = Vec::new();
        let mut slots = Vec::new();
        let mut look_at = |this: &Self, all: &[Def]| {
            for &one in all {
                slots.clear();
                slots.resize(world.generics(one).params.len(), None);
                let header = world.implementation(one).trait_ref.expect("an impl of a trait has a header");
                let fit = this.fit(header, goal, &mut slots);
                if fit != Fit::No {
                    found.push(one);
                }
            }
        };
        match self.types.head(me) {
            Some(head) => {
                if let Some(all) = impls.by_head.get(&head) {
                    look_at(self, all);
                }
            }
            None if matches!(kind, Kind::IntVar | Kind::FloatVar) => {
                for (head, all) in &impls.by_head {
                    if kind == Kind::IntVar && head.kind.is_integral() || kind == Kind::FloatVar && head.kind.is_float()
                    {
                        look_at(self, all);
                    }
                }
            }
            None => {}
        }
        look_at(self, &impls.blanket);
        if found.len() > 1 {
            let mut applicable = Vec::new();
            self.choices += 1;
            // `impl From<Cow<B>> for Arc<B> where Arc<B>: From<..>` would lead to the same choice again and again.
            let looks_ahead = self.choices <= 2;
            for one in found {
                let applies =
                    self.probe(|this| this.apply(one, goal).is_ok() && (!looks_ahead || this.finish() != Answer::No));
                if applies {
                    applicable.push(one);
                    if applicable.len() == 2 {
                        break;
                    }
                }
            }
            self.choices -= 1;
            found = applicable;
        }
        Ok(match found[..] {
            [] => Choice::None,
            [one] => Choice::One(one),
            // One of them specializes the other.
            [one, ..] if !self.types.has(goal, Flags::INFER) => Choice::One(one),
            _ => Choice::Many,
        })
    }

    /// Compares an impl header with a goal without changing anything. If it fits, `found` has the values of the parameters.
    pub(crate) fn fit(&self, pattern: Term, term: Term, found: &mut [Option<Term>]) -> Fit {
        let term = self.shallow(term);
        if pattern == term && !self.types.has(pattern, Flags::PARAM.with(ALIAS)) {
            return Fit::Yes;
        }
        let (view, other) = (self.types.view(pattern), self.types.view(term));
        let (kind, other_kind) = (Kind::of(&view), Kind::of(&other));
        match (kind, other_kind) {
            (Kind::Param, _) => {
                let slot = &mut found[view.data() as usize];
                let bound = *slot.get_or_insert(term);
                if bound == term {
                    Fit::Yes
                } else if self.may_equal(bound, term) {
                    Fit::Open
                } else {
                    Fit::No
                }
            }
            (Kind::Alias, _) | (_, Kind::Var) => Fit::Open,
            (_, Kind::IntVar) if kind.is_integral() => Fit::Open,
            (_, Kind::FloatVar) if kind.is_float() => Fit::Open,
            _ if kind != other_kind || view.data() != other.data() || view.len() != other.len() => Fit::No,
            _ if view.is_empty() => Fit::No,
            _ => {
                let mut sum = Fit::Yes;
                for (one, two) in view.args().zip(other.args()) {
                    sum = sum.max(self.fit(one, two, found));
                    if sum == Fit::No {
                        break;
                    }
                }
                sum
            }
        }
    }

    /// A variable for each generic parameter that has no value yet.
    pub fn fresh_args(&mut self, of: Def, known: impl Fn(usize) -> Option<Term>) -> Vec<Term> {
        let world = self.world;
        let mut args = Vec::with_capacity(world.generics(of).params.len());
        for (n, param) in world.generics(of).params.iter().enumerate() {
            args.push(match (known(n), param) {
                (Some(known), _) => known,
                (None, ParamKind::Region) => self.types.common.erased,
                (None, _) => self.variable(),
            });
        }
        args
    }

    /// Uses an implementation for the goal. Its `where` clauses become pending. Returns the values of its parameters.
    fn apply(&mut self, found: Def, goal: Term) -> Checks<Vec<Term>> {
        let world = self.world;
        let header = world.implementation(found).trait_ref.expect("an impl of a trait has a header");
        let mut slots = vec![None; world.generics(found).params.len()];
        let args = match self.fit(header, goal, &mut slots) {
            Fit::No => return Err(Stop::Mismatch("an impl does not apply")),
            Fit::Yes => self.fresh_args(found, |n| slots[n]),
            Fit::Open => {
                let args = self.fresh_args(found, |_| None);
                let header = self.instance(header, &args)?;
                self.unify(header, goal)?;
                args
            }
        };
        self.register_clauses(world.clauses(found), &args)?;
        Ok(args)
    }

    /// What an associated type is. Its arguments are normalized. No answer: that depends on variables.
    pub fn project(&mut self, alias: Term) -> Checks<Option<Term>> {
        let alias = self.resolve(alias);
        if self.types.has(alias, Flags::INFER) {
            return self.project_open(alias);
        }
        let cache = self.cache(alias);
        if let Some(&known) = self.projections[cache].get(&alias) {
            return Ok(Some(known));
        }
        if self.active.len() > 100 {
            return Err(Stop::Unsupported("types nested too deeply"));
        }
        self.active.push(alias);
        let choices = std::mem::replace(&mut self.choices, 0);
        let known = self.probe(|this| {
            let Some(known) = this.project_open(alias)? else { return Ok(None) };
            // Something like `T` in `impl<I: Iterator<Item = T>, T> Trait for Type<I>` is known only now.
            this.select()?;
            Ok(Some(this.resolve(known)))
        });
        self.choices = choices;
        self.active.pop();
        let known = known?;
        if let Some(known) = known {
            if self.types.has(known, Flags::INFER) {
                return Err(Stop::Unknown("an associated type stays open"));
            }
            self.projections[cache].insert(alias, known);
        }
        Ok(known)
    }

    fn project_open(&mut self, alias: Term) -> Checks<Option<Term>> {
        let world = self.world;
        let of = self.types.def(alias);
        let args = self.types.args(alias);
        let generics = world.generics(of);
        let me = args[0];
        let kind = self.types.kind(me);
        if kind == Kind::Var {
            return Ok(None);
        }
        if let Some(found) = self.projection_by_clauses(self.environment, None, alias)? {
            return Ok(found);
        }
        let parent = generics.parent.expect("an associated type belongs to a trait");
        let goal = self.types.make(Kind::Trait, parent.0, &args[..generics.outer]);
        let is_given = match self.by_clauses(self.environment, None, goal)? {
            Some(Answer::Maybe) => return Ok(None),
            answer => answer == Some(Answer::Yes),
        };
        match kind {
            Kind::Rigid | Kind::Opaque => {
                let mut ty = me;
                while let Kind::Rigid | Kind::Opaque = self.types.kind(ty) {
                    let outer = self.types.args(ty);
                    let bounds = world.bounds(self.types.def(ty));
                    if let Some(found) = self.projection_by_clauses(bounds, Some(&outer), alias)? {
                        return Ok(found);
                    }
                    match outer.first() {
                        Some(&outer) => ty = outer,
                        None => break,
                    }
                }
                if !is_given {
                    match self.by_bounds(me, goal)? {
                        Some(Answer::Maybe) => return Ok(None),
                        Some(Answer::Yes) => return Ok(Some(self.types.make(Kind::Rigid, of.0, &args))),
                        _ => {}
                    }
                }
            }
            Kind::Dyn if !is_given => {
                let shape = world.shape(self.types.data(me));
                if let Some(at) = shape.types.iter().position(|&given| given == of) {
                    if shape.principal == Some(parent) {
                        let principal = self.principal_args(me, shape.args);
                        for (&one, two) in args.iter().zip(principal) {
                            self.unify(one, two)?;
                        }
                    }
                    return Ok(Some(self.types.arg(me, shape.args + at)));
                }
            }
            _ => {}
        }
        if is_given {
            // The clause says that there is such a type, and not which one it is.
            return Ok(Some(self.types.make(Kind::Rigid, of.0, &args)));
        }
        if world.is(of, Known::FnOnceOutput)
            && let Some((inputs, output)) = self.callable(me)?
        {
            self.unify(args[1], inputs)?;
            return Ok(Some(output));
        }
        if kind == Kind::Coroutine && world.is(of, Known::FutureOutput) {
            return Ok(Some(self.types.arg(me, 0)));
        }
        if world.is(of, Known::Discriminant) {
            return Ok(Some(match kind {
                Kind::Adt => world.adt(self.types.def(me)).discriminant,
                Kind::Param | Kind::Rigid | Kind::Opaque => self.types.make(Kind::Rigid, of.0, &args),
                _ => self.types.common.u8,
            }));
        }
        if world.is(of, Known::Metadata) {
            let unit = self.types.common.unit;
            let last = match kind {
                Kind::Str | Kind::Slice => return Ok(Some(self.types.common.usize)),
                Kind::Dyn => {
                    let holder = world.known(Known::DynMetadata).ok_or(Stop::Unsupported("metadata of a pointer"))?;
                    return Ok(Some(self.types.make(Kind::Adt, holder.0, &[me])));
                }
                Kind::Param | Kind::Rigid | Kind::Opaque => {
                    let sized = world.known(Known::Sized).ok_or(Stop::Unsupported("metadata of a pointer"))?;
                    let sized = self.types.make(Kind::Trait, sized.0, &[me]);
                    let is_sized = self.by_clauses(self.environment, None, sized)? == Some(Answer::Yes)
                        || self.by_bounds(me, sized)? == Some(Answer::Yes);
                    return Ok(Some(if is_sized { unit } else { self.types.make(Kind::Rigid, of.0, &args) }));
                }
                Kind::Tuple => self.types.args(me).last().copied(),
                Kind::Adt => match world.adt(self.types.def(me)).sized_if {
                    Some(last) => {
                        let args = self.types.args(me);
                        Some(self.instance(last, &args)?)
                    }
                    None => None,
                },
                _ => None,
            };
            let Some(last) = last else { return Ok(Some(unit)) };
            let inner = self.types.make(Kind::Alias, of.0, &[last]);
            return Ok(Some(self.normalize(inner)?));
        }
        match self.choose(goal, parent, me, kind)? {
            Choice::None => Ok(Some(self.types.make(Kind::Rigid, of.0, &args))),
            Choice::Many => Ok(None),
            Choice::One(found) => {
                let mut values = self.apply(found, goal)?;
                let Some(&ty) = world.implementation(found).types.get(&of) else {
                    return Err(Stop::Unsupported("an associated type without a value"));
                };
                values.extend_from_slice(&args[generics.outer..]);
                Ok(Some(self.instance(ty, &values)?))
            }
        }
    }

    /// The outer layer: whether a clause is about this associated type. The inner one: whether it is known which.
    fn projection_by_clauses(
        &mut self,
        clauses: &[Clause],
        args: Option<&[Term]>,
        alias: Term,
    ) -> Checks<Option<Option<Term>>> {
        let of = self.types.data(alias);
        let mut found: Option<(Term, Term)> = None;
        let mut several = false;
        for &clause in clauses {
            let Clause::Projection(about, _) = clause else { continue };
            if self.types.data(about) != of {
                continue;
            }
            let Clause::Projection(about, value) = (match args {
                Some(args) => self.clause(clause, args)?,
                None => clause,
            }) else {
                continue;
            };
            if about == alias {
                return Ok(Some(Some(value)));
            }
            // Only the arguments: the alias itself could be any type.
            let fits = || {
                let (view, other) = (self.types.view(about), self.types.view(alias));
                view.args().zip(other.args()).all(|(one, two)| self.may_equal(one, two))
            };
            if found.is_none_or(|(known, _)| known != about) && fits() {
                several |= found.is_some();
                found = Some((about, value));
            }
        }
        Ok(match found {
            None => None,
            Some(_) if several => Some(None),
            Some((about, value)) => {
                self.unify(about, alias)?;
                Some(Some(value))
            }
        })
    }
}
