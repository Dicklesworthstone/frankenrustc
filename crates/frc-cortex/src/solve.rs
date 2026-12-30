//! Trait goals and associated types (plan §11.13).
//!
//! The rules are those that spike K6 compared with rustc. A goal with variables is decided only if a single candidate is
//! left, and deciding it may give values to variables. A goal without variables is answered once.

use std::collections::HashMap;

use frc_base::{Flags, Term};

use crate::exact::rename;
use crate::facts::{Clause, Fast, Known, Loader, ParamKind, is_fixed};
use crate::infer::{Checks, Goal, Infer, Stop};
use crate::types::{ALIAS, Def, Kind, Types};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Answer {
    Yes,
    No,
    Maybe,
}

/// Something that is kept, with the number of goals that were nested below it.
#[derive(Clone, Copy, Debug)]
pub struct Kept<T> {
    pub value: T,
    pub depth: usize,
}

/// What [`Infer::ascend`] goes back to.
#[derive(Clone, Copy)]
struct Level {
    /// The place among the active goals.
    at: usize,
    relied_on: usize,
    deepest: usize,
    choices: u32,
    /// How many goals were assumed.
    assumed: usize,
}

/// What an answer rests on, if nothing was cut off.
struct Ground {
    /// How many goals were nested below it.
    depth: usize,
    /// The first goal further out that it relies on, and that is not answered yet.
    relied_on: Option<usize>,
}

/// Goals that hold if active goals hold which are not answered yet: the provisional cache of rustc
/// (`rustc_type_ir/src/search_graph/mod.rs` at 6f5af70d5, MIT or Apache-2.0), but only for the answer "yes". Without it,
/// a goal inside a cycle is answered again on every way that leads to it, and the number of ways grows exponentially.
#[derive(Default)]
pub struct Assumed {
    /// In the order of their answers, so that those since a certain time are at the end.
    goals: Vec<Term>,
    /// Where a goal is in `goals`, and how many goals were nested below it.
    places: HashMap<Term, (usize, usize), Fast>,
    /// Where goals begin in `goals` that rely on the same active goal, and which one that is.
    groups: Vec<(usize, usize)>,
}

impl Assumed {
    /// The first active goal that this one relies on, and how many goals were nested below it.
    fn get(&self, goal: Term) -> Option<(usize, usize)> {
        let &(place, depth) = self.places.get(&goal)?;
        let after = self.groups.partition_point(|&(start, _)| start <= place);
        Some((self.groups[after - 1].1, depth))
    }

    fn push(&mut self, goal: Term, depth: usize) {
        self.places.insert(goal, (self.goals.len(), depth));
        self.goals.push(goal);
    }

    /// Something is answered, and the answer relies on a goal further out. So does now whatever relied on it, which are
    /// the goals from `start` on.
    fn rely(&mut self, start: usize, relied_on: usize) {
        self.ungroup(start);
        if start < self.goals.len() {
            self.groups.push((start, relied_on));
        }
    }

    /// Takes the goals from there on out.
    fn take(&mut self, start: usize) -> Vec<Term> {
        self.ungroup(start);
        let mut goals = self.goals.split_off(start);
        goals.retain(|goal| self.places.remove(goal).is_some());
        goals
    }

    fn ungroup(&mut self, start: usize) {
        while self.groups.last().is_some_and(|&(first, _)| first >= start) {
            self.groups.pop();
        }
    }

    fn len(&self) -> usize {
        self.goals.len()
    }

    pub fn clear(&mut self) {
        self.goals.clear();
        self.places.clear();
        self.groups.clear();
    }
}

/// Only a mismatch is a "no". Whatever else stopped an attempt also stops the body: there, the answer is not known.
pub(crate) fn verdict<T>(attempt: Checks<T>) -> Checks<Answer> {
    match attempt {
        Ok(_) => Ok(Answer::Yes),
        Err(Stop::Mismatch(_)) => Ok(Answer::No),
        Err(stop) => Err(stop),
    }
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

impl<'w, L: Loader> Infer<'w, '_, L> {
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

    /// Which cache is right for a term: what mentions no parameter means the same in all bodies, unless a clause of this
    /// body does not either, as in `where u32: Trait`.
    pub(crate) fn cache(&self, term: Term) -> usize {
        usize::from(self.is_special || self.types.has(term, Flags::PARAM))
    }

    /// Uses something that is kept, if there is room below the limit for the goals that it took. Otherwise a goal would
    /// have an answer here that it does not have if nothing is kept.
    fn recall<T>(&mut self, kept: Option<Kept<T>>) -> Option<T> {
        let Kept { value, depth } = kept?;
        let deepest = self.active.len() + depth;
        if deepest > self.world.depth {
            return None;
        }
        self.deepest = self.deepest.max(deepest);
        Some(value)
    }

    /// The answer if the goal or associated type is being answered already. As in rustc, a cycle holds if all its trait
    /// goals are about auto traits or `Sized`, and otherwise it stays open (`step_kind_to_nested` in
    /// `rustc_next_trait_solver/src/solve/eval_ctxt/mod.rs`).
    fn cycle(&mut self, of: Term) -> Option<Answer> {
        let at = self.active.iter().position(|&active| active == of)?;
        self.relied_on = self.relied_on.min(at);
        Some(if self.may_close(at) { Answer::Yes } else { Answer::Maybe })
    }

    /// Whether a cycle holds that goes back to this active goal.
    fn may_close(&self, at: usize) -> bool {
        self.active[at..].iter().filter(|&&step| self.types.kind(step) == Kind::Trait).all(|&step| {
            let of = self.types.def(step);
            self.world.a_trait(of).is_auto || self.world.is_about_size(of)
        })
    }

    /// Whether an associated type that is being answered already is answered once more: if the cycle holds, its value is
    /// the one it will have. An example is `struct Node { next: AtomicPtr<Node> }`, where the size of the field depends on
    /// an associated type, and the implementation with this type wants `Node: Sized`. rustc instead repeats the first
    /// answer until it stays the same. What came up since the last time is active now, so this ends.
    fn may_repeat(&self, alias: Term) -> bool {
        let mut since = self.active.iter().rev().take_while(|&&step| step != alias);
        since.any(|&step| self.types.kind(step) == Kind::Trait)
    }

    /// Uses a goal that was answered inside a cycle which is still open. Answering it again would lead back to the same
    /// active goal, so it counts only if that cycle holds from here as well.
    fn recall_assumed(&mut self, goal: Term) -> Option<Answer> {
        let (relied_on, depth) = self.assumed.get(goal)?;
        if !self.may_close(relied_on) {
            return None;
        }
        let answer = self.recall(Some(Kept { value: Answer::Yes, depth }))?;
        self.relied_on = self.relied_on.min(relied_on);
        Some(answer)
    }

    /// Starts to answer a goal or associated type without variables, unless it is nested too deeply. That leaves it open.
    fn descend(&mut self, of: Term) -> Option<Level> {
        let at = self.active.len();
        if at > self.world.depth {
            self.deepest = self.deepest.max(at);
            return None;
        }
        self.active.push(of);
        Some(Level {
            at,
            relied_on: std::mem::replace(&mut self.relied_on, usize::MAX),
            deepest: std::mem::replace(&mut self.deepest, at),
            // What is kept must not depend on where the goal came up.
            choices: std::mem::replace(&mut self.choices, 0),
            assumed: self.assumed.len(),
        })
    }

    /// Ends what [`Infer::descend`] started. The result must not be kept if it relies on a goal further out, which is not
    /// answered yet, or on the limit. In the second case there is no [`Ground`].
    fn ascend(&mut self, level: Level) -> Option<Ground> {
        self.active.pop();
        self.choices = level.choices;
        let relied_on = Some(self.relied_on).filter(|&first| first < level.at);
        let is_whole = self.deepest <= self.world.depth;
        let ground = is_whole.then(|| Ground { depth: self.deepest - level.at, relied_on });
        self.relied_on = relied_on.unwrap_or(usize::MAX).min(level.relied_on);
        self.deepest = self.deepest.max(level.deepest);
        ground
    }

    /// Answers a trait goal. What it depends on becomes pending if the goal has variables.
    pub fn prove(&mut self, goal: Term) -> Checks<Answer> {
        let goal = self.resolve(goal);
        if self.types.has(goal, Flags::INFER) {
            return self.candidates(goal);
        }
        if self.is_exact {
            return self.with_any_lifetimes(goal, Self::answer, |_, answer, _| answer);
        }
        self.answer(goal)
    }

    /// The same for a goal without variables. If terms have lifetimes, those of this one are all open.
    fn answer(&mut self, goal: Term) -> Checks<Answer> {
        let cache = self.cache(goal);
        if let Some(known) = self.recall(self.answers[cache].get(&goal).copied()) {
            self.recall_demands(cache, goal);
            return Ok(known);
        }
        if let Some(answer) = self.cycle(goal) {
            return Ok(answer);
        }
        if let Some(answer) = self.recall_assumed(goal) {
            return Ok(answer);
        }
        let Some(level) = self.descend(goal) else { return Ok(Answer::Maybe) };
        let (first, mut limits) = (self.opened, Vec::new());
        let answer = self.probe(|this| match this.candidates(goal)? {
            Answer::Yes => {
                let answer = this.finish();
                limits = std::mem::take(&mut this.limits);
                answer
            }
            other => Ok(other),
        });
        let holds = answer == Ok(Answer::Yes);
        if holds {
            self.limits = limits;
            self.settle(&mut [], first);
        }
        match self.ascend(level) {
            Some(Ground { depth, relied_on: Some(first) }) if holds => {
                self.assumed.push(goal, depth);
                self.assumed.rely(level.assumed, first);
            }
            ground => {
                let inside = self.assumed.take(level.assumed);
                if let (Some(Ground { depth, relied_on: None }), Ok(value)) = (ground, answer) {
                    if value == Answer::No {
                        self.refused.push(goal);
                    }
                    self.answers[cache].insert(goal, Kept { value, depth });
                    self.keep_demands(cache, goal, first);
                    // The cycles are complete: whatever relied on this goal holds with it. What each of them demands of
                    // lifetimes is not known.
                    for one in inside.into_iter().filter(|_| holds && !self.is_exact) {
                        let cache = self.cache(one);
                        self.answers[cache].insert(one, Kept { value, depth });
                    }
                }
            }
        }
        answer
    }

    fn candidates(&mut self, goal: Term) -> Checks<Answer> {
        let answer = self.usual_candidates(goal)?;
        if answer == Answer::No
            && let Some(answer) = self.by_clauses(self.last_resort, None, goal)?
        {
            return Ok(answer);
        }
        Ok(answer)
    }

    fn usual_candidates(&mut self, goal: Term) -> Checks<Answer> {
        let world = self.world;
        let of = self.types.def(goal);
        let facts = world.a_trait(of);
        let me = self.types.arg(goal, 0);
        let kind = self.types.kind(me);
        if self.in_coherence && (kind == Kind::Opaque || !self.is_knowable(goal)) {
            return Ok(Answer::Maybe);
        }
        // Clauses come before the structure of a type: `where (A, B): Clone` holds whatever `A` is, and `where Self: Sized`
        // whatever the last field of `Self` is.
        let has_structure = match kind {
            Kind::Tuple => true,
            Kind::Adt => world.is_about_size(of) && world.adt(self.types.def(me)).sized_if.is_some(),
            _ => false,
        };
        if has_structure && let Some(answer) = self.by_clauses(self.environment, None, goal)? {
            return Ok(answer);
        }
        let builtin = match facts.known {
            Some(Known::Unsize) => Some(self.may_unsize(me, self.types.arg(goal, 1))?),
            Some(known) => self.builtin(known, of, me, kind)?,
            None => None,
        };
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
                    if self.in_coherence && self.types.has(goal, Flags::INFER) {
                        // The type itself and an `impl` for it may have different answers.
                        return Ok(Answer::Maybe);
                    }
                    let inside = self.unbind(me);
                    let mut args = self.principal_args(inside, shape.args);
                    args[0] = me;
                    let itself = self.types.make(Kind::Trait, principal.0, &args);
                    let asks = |arg| self.types.has(arg, Flags::INFER);
                    if itself != goal && self.types.view(goal).args().skip(1).any(asks) && self.has_impl(goal, me)? {
                        // Both may say what the variables are.
                        return Ok(Answer::Maybe);
                    }
                    let answer = if principal == of {
                        self.by_clauses(&[Clause::Trait(itself)], None, goal)?
                    } else {
                        self.by_clauses(&world.a_trait(principal).supers, Some(&args), goal)?
                    };
                    if let Some(answer) = answer {
                        // The checks of items, which know lifetimes, do not ask for this yet.
                        if answer == Answer::Yes && !self.is_exact && !self.in_coherence {
                            self.require_of_dyn(me, goal)?;
                        }
                        return Ok(answer);
                    }
                }
            }
            Kind::Coroutine if facts.known == Some(Known::Future) => return Ok(Answer::Yes),
            Kind::FnDef | Kind::FnPtr | Kind::Closure => {
                if let Some(Known::Fn | Known::FnMut | Known::FnOnce) = facts.known
                    && let Some((inputs, output)) = self.callable(me)?
                {
                    if !self.is_free(me) {
                        return Ok(Answer::No);
                    }
                    if let Some(sized) = world.known(Known::Sized)
                        && !self.is_plainly_sized(output)
                    {
                        let sized = self.types.make(Kind::Trait, sized.0, &[output]);
                        self.register(Goal::Clause(Clause::Trait(sized)));
                    }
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
            Choice::None if facts.is_builtin && facts.known.is_none() => {
                Err(Stop::Unsupported("a trait that only the compiler implements"))
            }
            Choice::None => Ok(Answer::No),
            Choice::Many => Ok(Answer::Maybe),
            Choice::One(found) if world.implementation(found).is_negative => Ok(Answer::No),
            Choice::One(found) => verdict(self.apply(found, goal)),
        }
    }

    /// A `dyn` type has its trait only if the types that it gives are what the trait says about its associated types.
    fn require_of_dyn(&mut self, me: Term, goal: Term) -> Checks<()> {
        let world = self.world;
        let of = self.types.def(goal);
        let mut args = self.types.args(goal);
        args[0] = me;
        for &clause in &world.a_trait(of).supers {
            if let Clause::Projection(..) = clause {
                let clause = self.clause(clause, &args)?;
                self.register(Goal::Clause(clause));
            }
        }
        for &one in &world.dyn_rules(of)?.types {
            let alias = self.object_type(of, one, me, &args)?;
            let given = self.normalize(alias)?;
            let its_args = self.types.args(alias);
            let itself = self.types.make(Kind::Rigid, one.0, &its_args);
            if given == itself {
                continue;
            }
            for &bound in world.bounds(one).all() {
                let bound = self.bound_of(bound, &its_args, itself, given)?;
                self.register(Goal::Clause(bound));
            }
        }
        Ok(())
    }

    /// What the declaration of an associated or opaque type says, about another type in its place.
    pub(crate) fn bound_of(&mut self, bound: Clause, args: &[Term], itself: Term, other: Term) -> Checks<Clause> {
        let mut about = |term| {
            let term = self.types.instantiate(term, args);
            self.types.exchange(term, itself, other)
        };
        Ok(match bound {
            Clause::Trait(of) => {
                let of = about(of);
                Clause::Trait(self.normalize(of)?)
            }
            Clause::Projection(alias, value) => {
                let (alias, value) = (about(alias), about(value));
                Clause::Projection(self.normalize_args(alias)?, self.normalize(value)?)
            }
        })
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
        if args.is_none() && clauses.contains(&Clause::Trait(goal)) {
            return Ok(Some(Answer::Yes));
        }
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
            Some(clause) => {
                let [clause] = self.for_some([clause]);
                Some(self.equal(clause, goal))
            }
        })
    }

    /// What the declarations of associated and opaque types say. `type Outer: Trait<Inner: Bound>` is a bound of the outer
    /// type about the inner one, so the search goes outwards.
    fn by_bounds(&mut self, me: Term, goal: Term) -> Checks<Option<Answer>> {
        let mut next = Some(me);
        while let Some((bounds, args)) = self.bounds_of(me, &mut next) {
            if let Some(answer) = self.by_clauses(bounds, Some(&args), goal)? {
                return Ok(Some(answer));
            }
        }
        Ok(None)
    }

    /// The bounds of the next type on the way outwards that may be about the innermost one, `me`, and its arguments.
    fn bounds_of(&self, me: Term, next: &mut Option<Term>) -> Option<(&'w [Clause], Vec<Term>)> {
        let ty = next.take()?;
        let kind = self.types.kind(ty);
        if !matches!(kind, Kind::Rigid | Kind::Opaque) {
            return None;
        }
        let bounds = self.world.bounds(self.types.def(ty));
        let args = self.types.args(ty);
        if kind == Kind::Rigid {
            *next = Some(args[0]);
        }
        Some((if ty == me { bounds.own() } else { bounds.inner() }, args))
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
            (Kind::Opaque, _) | (_, Kind::Opaque) if self.in_coherence => true,
            (kind, other_kind) if kind.is_lifetime() && other_kind.is_lifetime() => true,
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
    fn builtin(&mut self, known: Known, of: Def, me: Term, kind: Kind) -> Checks<Option<Answer>> {
        use Kind::*;
        let yes = Ok(Some(Answer::Yes));
        let no = Ok(Some(Answer::No));
        match known {
            // Only `extern` types have no size at all. For a type that is not known yet, `Infer::well_named` asks again.
            Known::MetaSized if kind == Foreign => return no,
            Known::MetaSized if kind == Adt => {
                if let Some(last) = self.world.adt(self.types.def(me)).sized_if {
                    let args = self.types.args(me);
                    let last = self.instance(last, &args)?;
                    self.parts(of, &[last]);
                }
                return yes;
            }
            Known::MetaSized | Known::PointeeSized | Known::Destruct | Known::Pointee | Known::DiscriminantKind => {
                return yes;
            }
            Known::Tuple if kind != Var => return if kind == Tuple { yes } else { Ok(None) },
            Known::FnPtrTrait if kind != Var && kind != Param => return if kind == FnPtr { yes } else { no },
            _ => {}
        }
        let sized = known == Known::Sized;
        let copied = matches!(known, Known::Copy | Known::Clone);
        if !sized && !copied {
            return Ok(None);
        }
        match kind {
            IntVar | FloatVar if sized => yes,
            // `{integer}: Clone` stays open in rustc until the type is known, although every candidate has it.
            Var | IntVar | FloatVar | Param | Rigid | Opaque | Alias => Ok(None),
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
            Closure => {
                if let Some(parts) = self.captures.get(&self.types.def(me)).cloned() {
                    self.parts(of, &parts);
                }
                yes
            }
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
                    let last = self.instance(last, &args)?;
                    self.parts(of, &[last]);
                }
                yes
            }
            _ => Ok(None),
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
            // The hidden type decides, and what lives across an `await`. Only the body that they come from tells.
            Kind::Opaque | Kind::Coroutine if world.is(of, Known::Freeze) => {
                return Err(Stop::Unknown("what an opaque type or a coroutine holds"));
            }
            Kind::Opaque => return Ok(Answer::Yes),
            // The checker of types does not know yet what it captures, and takes any.
            Kind::Closure => {
                if let Some(parts) = self.captures.get(&self.types.def(me)).cloned() {
                    self.parts(of, &parts);
                }
            }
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

    /// Whether anyone may call a function in any way, so that it has the `Fn` traits: it is safe, not variadic, and needs
    /// no special features of the target.
    fn is_free(&self, ty: Term) -> bool {
        let pointer = match self.types.kind(ty) {
            Kind::FnDef => {
                let signature = self.world.signature(self.types.def(ty));
                if signature.needs_features {
                    return false;
                }
                signature.pointer
            }
            Kind::Closure => return true,
            _ => ty,
        };
        self.types.data(pointer) & 3 == 0
    }

    /// The inputs of something that can be called, as a tuple, and its output.
    pub fn callable(&mut self, ty: Term) -> Checks<Option<(Term, Term)>> {
        let pointer = match self.types.kind(ty) {
            Kind::FnDef => {
                let args = self.types.args(ty);
                let signature = self.world.signature(self.types.def(ty));
                let pointer = self.instance(signature.pointer, &args)?;
                self.for_some([pointer])[0]
            }
            Kind::Closure => self.types.arg(ty, 0),
            Kind::FnPtr => self.unbind(ty),
            _ => return Ok(None),
        };
        let mut inputs = self.types.args(pointer);
        let output = inputs.pop().expect("a function pointer has an output");
        Ok(Some((self.types.tuple(&inputs), output)))
    }

    /// Whether a `dyn` type may have a trait of its own also from an `impl`, such as `impl<T: ?Sized> Trait for T`.
    fn has_impl(&mut self, goal: Term, me: Term) -> Checks<bool> {
        let of = self.types.def(goal);
        let found = match self.choose(goal, of, me, Kind::Dyn)? {
            Choice::None => return Ok(false),
            Choice::Many => return Ok(true),
            Choice::One(found) => found,
        };
        let answer = self.probe(|this| match verdict(this.apply(found, goal))? {
            Answer::Yes => this.finish(),
            answer => Ok(answer),
        });
        Ok(answer? != Answer::No)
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
                if let Some(alike) = impls.by_head.get(&head) {
                    // Nothing in the goal is an associated type that could still become something else. For coherence, an
                    // opaque type could.
                    let is_known = |arg| match self.in_coherence {
                        true => is_fixed(&self.types, arg),
                        false => !self.types.has(arg, Flags::INFER),
                    };
                    for some in alike.near(goal, me, &self.types, world, is_known) {
                        look_at(self, some);
                    }
                }
            }
            None if matches!(kind, Kind::IntVar | Kind::FloatVar) => {
                for (head, alike) in &impls.by_head {
                    if kind == Kind::IntVar && head.kind.is_integral() || kind == Kind::FloatVar && head.kind.is_float()
                    {
                        look_at(self, &alike.all);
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
            let mut stopped = Ok(());
            for one in found {
                let applies = self.probe(|this| match verdict(this.apply(one, goal))? {
                    Answer::Yes if looks_ahead => this.finish(),
                    answer => Ok(answer),
                });
                match applies {
                    Ok(Answer::No) => {}
                    Ok(_) => applicable.push(one),
                    Err(stop) => stopped = Err(stop),
                }
                if applicable.len() == 2 || stopped.is_err() {
                    break;
                }
            }
            self.choices -= 1;
            stopped?;
            found = applicable;
        }
        Ok(match found[..] {
            [] => Choice::None,
            [one] => Choice::One(one),
            // One of them specializes the other. For coherence that is the question, and in this crate it is an error.
            [one, ..]
                if !self.in_coherence
                    && !self.types.has(goal, Flags::INFER)
                    && !found.iter().any(|&one| world.loader.is_local(one)) =>
            {
                Choice::One(one)
            }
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
            (Kind::Param | Kind::Life, _) => {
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
            (Kind::Opaque, _) | (_, Kind::Opaque) if self.in_coherence => Fit::Open,
            _ if kind.is_lifetime() && other_kind.is_lifetime() => {
                if pattern == term {
                    Fit::Yes
                } else {
                    Fit::Open
                }
            }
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
                (None, ParamKind::Region) if self.is_exact => self.lifetime(),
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
        if self.is_exact {
            self.register_limits(world.limits(found), &args)?;
        }
        Ok(args)
    }

    /// What an associated type is. Its arguments are normalized. No answer: that depends on variables.
    pub fn project(&mut self, alias: Term) -> Checks<Option<Term>> {
        let alias = self.resolve(alias);
        if self.types.has(alias, Flags::INFER) {
            // An implementation whose clauses mention the type itself would never end. The other path sees such a cycle.
            if self.nested > self.world.depth {
                return Err(Stop::Unsupported("associated types that are nested too deeply"));
            }
            self.nested += 1;
            let known = self.project_open(alias);
            self.nested -= 1;
            return known;
        }
        if self.is_exact {
            let put = |types: &mut Types<'_>, known: Option<Term>, table: &[Term]| {
                known.map(|known| rename(types, known, table))
            };
            return self.with_any_lifetimes(alias, Self::project_closed, put);
        }
        self.project_closed(alias)
    }

    /// The same for one without variables. If terms have lifetimes, those of this one are all open.
    fn project_closed(&mut self, alias: Term) -> Checks<Option<Term>> {
        let cache = self.cache(alias);
        if let Some(known) = self.recall(self.projections[cache].get(&alias).copied()) {
            self.recall_demands(cache, alias);
            return Ok(Some(known));
        }
        if let Some(answer) = self.cycle(alias)
            && (answer != Answer::Yes || !self.may_repeat(alias))
        {
            return Ok(None);
        }
        let Some(level) = self.descend(alias) else { return Ok(None) };
        let (first, mut limits) = (self.opened, Vec::new());
        let known = self.probe(|this| {
            let Some(known) = this.project_open(alias)? else { return Ok(None) };
            // Something like `T` in `impl<I: Iterator<Item = T>, T> Trait for Type<I>` is known only now.
            this.select()?;
            limits = std::mem::take(&mut this.limits);
            // If a clause of the implementation stays open, because of a cycle or the limit, so does this.
            Ok(if this.waits() { None } else { Some(this.resolve(known)) })
        });
        let ground = self.ascend(level);
        match ground {
            Some(Ground { relied_on: Some(first), .. }) if known.is_ok() => self.assumed.rely(level.assumed, first),
            _ => drop(self.assumed.take(level.assumed)),
        }
        let depth = ground.filter(|ground| ground.relied_on.is_none()).map(|ground| ground.depth);
        let Some(mut value) = known? else { return Ok(None) };
        self.limits = limits;
        self.settle(std::slice::from_mut(&mut value), first);
        if self.types.has(value, Flags::INFER) {
            // A goal that would decide it is open itself, because of a cycle or the limit.
            return if depth.is_none() { Ok(None) } else { Err(Stop::Unknown("an associated type stays open")) };
        }
        if let Some(depth) = depth {
            self.projections[cache].insert(alias, Kept { value, depth });
            self.keep_demands(cache, alias, first);
        }
        Ok(Some(value))
    }

    fn project_open(&mut self, alias: Term) -> Checks<Option<Term>> {
        let known = self.value_of(alias)?;
        let of = self.types.def(alias);
        if self.is_exact
            && let Some(value) = known
            && (self.types.kind(value), self.types.data(value)) != (Kind::Rigid, of.0)
        {
            // Whoever replaces the type has to know that it exists for these arguments.
            let (clauses, limits) = self.world.own(of);
            if !clauses.is_empty() || !limits.is_empty() {
                let args = self.types.args(alias);
                self.register_clauses(clauses, &args)?;
                self.register_limits(limits, &args)?;
            }
        }
        Ok(known)
    }

    fn value_of(&mut self, alias: Term) -> Checks<Option<Term>> {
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
        if self.in_coherence {
            let may_have_several = kind == Kind::Dyn && self.types.has(goal, Flags::INFER);
            if kind == Kind::Opaque || may_have_several || !self.is_knowable(goal) {
                return Ok(None);
            }
        }
        let is_given = match self.by_clauses(self.environment, None, goal)? {
            Some(Answer::Maybe) => return Ok(None),
            answer => answer == Some(Answer::Yes),
        };
        match kind {
            Kind::Rigid | Kind::Opaque => {
                let mut next = Some(me);
                while let Some((bounds, outer)) = self.bounds_of(me, &mut next) {
                    if let Some(found) = self.projection_by_clauses(bounds, Some(&outer), alias)? {
                        return Ok(found);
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
                    if shape.types.get(at + 1) == Some(&of) {
                        return Err(Stop::Unsupported("a trait object with the types of a supertrait twice"));
                    }
                    if self.has_impl(goal, me)? {
                        // It may have another value there.
                        return Ok(None);
                    }
                    let inside = self.unbind(me);
                    if shape.principal == Some(parent) {
                        let principal = self.principal_args(inside, shape.args);
                        for (&one, two) in args.iter().zip(principal).skip(1) {
                            self.unify(one, two)?;
                        }
                    }
                    return Ok(Some(self.types.arg(inside, shape.args + at)));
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
            // Without clauses nobody promises that there is an implementation, so this is not a type of its own.
            Choice::None if self.in_coherence => Ok(None),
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
                let [about, value] = self.for_some([about, value]);
                self.unify(about, alias)?;
                Some(Some(value))
            }
        })
    }
}

#[cfg(test)]
mod tests {
    use std::collections::HashMap;

    use frc_base::{Interner, Terms};

    use super::*;
    use crate::facts::{
        Adt, Bounds, DynRules, DynShape, Fast, Field, Generics, Impl, Impls, Lookup, Member, Signature, Skips, Trait,
        TypeHead, Variant, World,
    };
    use crate::types::{Name, Types};

    /// `auto trait Auto {}` and `trait Plain { type Out; }`.
    const AUTO: Def = Def(0);
    const PLAIN: Def = Def(1);
    const OUT: Def = Def(2);
    const IMPLS: u32 = 10;
    const STRUCTS: u32 = 100;
    /// As in rustc, if a crate asks for nothing else.
    const LIMIT: usize = 256;

    /// `impl Trait for Struct where .. { type Out = ..; }`
    struct SmallImpl {
        header: Term,
        of: Def,
        on: TypeHead,
        clauses: Vec<Clause>,
        out: Option<Term>,
    }

    /// A world of structs without parameters. For each of them, the types of its fields.
    struct Small {
        structs: Vec<Vec<Term>>,
        impls: Vec<SmallImpl>,
        unit: Term,
    }

    impl Loader for Small {
        fn generics(&self, item: Def) -> Generics {
            let parent = (item == OUT).then_some(PLAIN);
            let count = usize::from(item.0 < IMPLS);
            Generics { parent, outer: usize::from(parent.is_some()), params: vec![ParamKind::Type; count] }
        }

        fn clauses(&self, item: Def) -> Vec<Clause> {
            self.impls[(item.0 - IMPLS) as usize].clauses.clone()
        }

        fn adt(&self, adt: Def) -> Adt {
            let fields = &self.structs[(adt.0 - STRUCTS) as usize];
            let fields = fields.iter().map(|&ty| Field { name: Name(0), ty, visible_in: None }).collect();
            Adt {
                variants: vec![Variant { fields, may_grow: false }],
                is_enum: false,
                is_union: false,
                may_grow: false,
                is_box: false,
                is_phantom: false,
                is_fundamental: false,
                sized_if: None,
                discriminant: self.unit,
                is_number: false,
                inside: None,
            }
        }

        fn a_trait(&self, of: Def) -> Trait {
            Trait {
                members: HashMap::default(),
                supers: vec![],
                known: None,
                is_auto: of == AUTO,
                is_alias: false,
                is_marker: false,
                is_fundamental: false,
                has_rules: false,
                is_builtin: false,
                skips: Skips::default(),
            }
        }

        fn is_local(&self, _: Def) -> bool {
            true
        }

        fn implementation(&self, of: Def) -> Impl {
            let SmallImpl { header, out, .. } = &self.impls[(of.0 - IMPLS) as usize];
            let types = out.iter().map(|&out| (OUT, out)).collect();
            Impl { trait_ref: Some(*header), self_type: self.unit, is_negative: false, types }
        }

        fn impls(&self, of: Def) -> Impls {
            let mut found = Impls::default();
            for (number, one) in (IMPLS..).zip(&self.impls).filter(|(_, one)| one.of == of) {
                found.add(Some(one.on), Def(number));
            }
            found
        }

        fn signature(&self, _: Def) -> Signature {
            unreachable!("no goal is about functions")
        }

        fn type_of(&self, _: Def) -> Term {
            unreachable!("no goal is about constants")
        }

        fn inherent(&self, _: TypeHead) -> HashMap<Name, Vec<Member>, Fast> {
            unreachable!("nothing looks up methods")
        }

        fn in_scope(&self, _: Lookup) -> Vec<Member> {
            unreachable!("nothing looks up methods")
        }

        fn bounds(&self, _: Def) -> Bounds {
            unreachable!("there are no opaque types")
        }

        fn shape(&self, _: u32) -> DynShape {
            unreachable!("there are no trait objects")
        }

        fn dyn_rules(&self, _: Def) -> Checks<DynRules> {
            unreachable!("there are no trait objects")
        }

        fn const_types(&self, _: Def) -> Vec<Term> {
            unreachable!("no parameter is a constant")
        }
    }

    impl Small {
        fn new(types: &Types<'_>, structs: Vec<Vec<Term>>) -> Self {
            Small { structs, impls: vec![], unit: types.common.unit }
        }

        /// Adds an impl for the type that the goal is about.
        fn with(mut self, types: &Types<'_>, header: Term, clauses: &[Term], out: Option<Term>) -> Self {
            let on = types.head(types.arg(header, 0)).unwrap();
            let clauses = clauses.iter().map(|&clause| Clause::Trait(clause)).collect();
            self.impls.push(SmallImpl { header, of: types.def(header), on, clauses, out });
            self
        }
    }

    fn holds(types: &mut Types<'_>, on: Term, of: Def) -> Term {
        types.make(Kind::Trait, of.0, &[on])
    }

    /// Asks one solver for all goals, each in its own body, once starting with each of them.
    fn always(small: Small, terms: &Terms, goals: &[Term], expected: &[Answer]) {
        let world = World::new(small, LIMIT, |_, _| None);
        for first in 0..goals.len() {
            let mut infer = Infer::new(&world, Interner::new(terms));
            for n in (first..goals.len()).chain(0..first) {
                infer.next_body(&[]);
                assert_eq!(infer.prove(goals[n]), Ok(expected[n]), "goal {n}, starting with {first}");
            }
        }
    }

    #[test]
    fn a_cycle_of_auto_traits_holds() {
        // struct A(B); struct B(A);
        let terms = Terms::new(None);
        let types = &mut Types::new(Interner::new(&terms));
        let [a, b] = [0, 1].map(|n| types.leaf(Kind::Adt, STRUCTS + n));
        let goals = [a, b].map(|on| holds(types, on, AUTO));
        always(Small::new(types, vec![vec![b], vec![a]]), &terms, &goals, &[Answer::Yes; 2]);
    }

    /// rustc rejects a program that needs one of these goals: "overflow evaluating the requirement".
    #[test]
    fn a_cycle_through_another_trait_stays_open() {
        // struct A(B); struct B; impl Auto for B where A: Plain {} impl Plain for A where A: Auto {}
        let terms = Terms::new(None);
        let types = &mut Types::new(Interner::new(&terms));
        let [a, b] = [0, 1].map(|n| types.leaf(Kind::Adt, STRUCTS + n));
        let [auto_a, auto_b] = [a, b].map(|on| holds(types, on, AUTO));
        let plain_a = holds(types, a, PLAIN);
        let small = Small::new(types, vec![vec![b], vec![]]);
        let small = small.with(types, auto_b, &[plain_a], None).with(types, plain_a, &[auto_a], None);
        always(small, &terms, &[auto_a, auto_b, plain_a], &[Answer::Maybe; 3]);
    }

    /// There are 11! ways through these cycles, which is more than the limit on the number of goals.
    #[test]
    fn a_goal_in_a_cycle_is_answered_once() {
        // struct S0(S0, S1, ..); struct S1(S0, S1, ..); and so on
        const COUNT: usize = 12;
        let terms = Terms::new(None);
        let types = &mut Types::new(Interner::new(&terms));
        let all: Vec<_> = (0..COUNT as u32).map(|n| types.leaf(Kind::Adt, STRUCTS + n)).collect();
        let goals: Vec<_> = all.iter().map(|&on| holds(types, on, AUTO)).collect();
        let world = World::new(Small::new(types, vec![all.clone(); COUNT]), LIMIT, |_, _| None);
        let mut infer = Infer::new(&world, Interner::new(&terms));
        infer.next_body(&[]);
        assert_eq!(infer.prove(goals[0]), Ok(Answer::Yes));
        assert_eq!(infer.steps as usize, COUNT * COUNT, "one for each field");
        // The others hold with it.
        for &goal in &goals {
            infer.next_body(&[]);
            assert_eq!((infer.prove(goal), infer.steps), (Ok(Answer::Yes), 0));
        }
        always(Small::new(types, vec![all; COUNT]), &terms, &goals, &[Answer::Yes; COUNT]);
    }

    #[test]
    fn what_relied_on_a_goal_that_fails_is_forgotten() {
        // struct A(B, C); struct B(A); struct C; impl Auto for C where C: Plain {}
        let terms = Terms::new(None);
        let types = &mut Types::new(Interner::new(&terms));
        let [a, b, c] = [0, 1, 2].map(|n| types.leaf(Kind::Adt, STRUCTS + n));
        let goals = [a, b, c].map(|on| holds(types, on, AUTO));
        let plain_c = holds(types, c, PLAIN);
        let small = Small::new(types, vec![vec![b, c], vec![a], vec![]]);
        let small = small.with(types, goals[2], &[plain_c], None);
        always(small, &terms, &goals, &[Answer::No; 3]);
    }

    /// `B: Auto` holds if `A: Auto` does, but the second way to it leads through a trait whose cycles do not hold.
    #[test]
    fn what_is_assumed_counts_only_if_the_cycle_holds_from_there() {
        // struct A(B, C); struct B(A); struct C; impl Auto for C where C: Plain {} impl Plain for C where B: Auto {}
        let terms = Terms::new(None);
        let types = &mut Types::new(Interner::new(&terms));
        let [a, b, c] = [0, 1, 2].map(|n| types.leaf(Kind::Adt, STRUCTS + n));
        let [auto_a, auto_b, auto_c] = [a, b, c].map(|on| holds(types, on, AUTO));
        let plain_c = holds(types, c, PLAIN);
        let small = Small::new(types, vec![vec![b, c], vec![a], vec![]]);
        let small = small.with(types, auto_c, &[plain_c], None).with(types, plain_c, &[auto_b], None);
        always(small, &terms, &[auto_a, auto_b, auto_c, plain_c], &[Answer::Maybe; 4]);
    }

    /// While `A: Auto` is not answered yet, `Out` has a value only because of the cycle. That must not be kept.
    #[test]
    fn a_type_from_an_open_cycle_is_not_kept() {
        // struct A(<A as Plain>::Out, B); struct B; impl Plain for A where A: Auto { type Out = (); }
        // impl Auto for B where B: Plain {}
        let terms = Terms::new(None);
        let types = &mut Types::new(Interner::new(&terms));
        let [a, b] = [0, 1].map(|n| types.leaf(Kind::Adt, STRUCTS + n));
        let out = types.make(Kind::Alias, OUT.0, &[a]);
        let [auto_a, auto_b] = [a, b].map(|on| holds(types, on, AUTO));
        let [plain_a, plain_b] = [a, b].map(|on| holds(types, on, PLAIN));
        let small = Small::new(types, vec![vec![out, b], vec![]]);
        let unit = types.common.unit;
        let small = small.with(types, plain_a, &[auto_a], Some(unit)).with(types, auto_b, &[plain_b], None);
        let world = World::new(small, LIMIT, |_, _| None);
        for goal_first in [true, false] {
            let mut infer = Infer::new(&world, Interner::new(&terms));
            if goal_first {
                infer.next_body(&[]);
                assert_eq!(infer.prove(auto_a), Ok(Answer::No));
            }
            infer.next_body(&[]);
            assert_eq!(infer.project(out), Err(Stop::Mismatch("a goal does not hold")), "{goal_first}");
        }
    }

    /// Like `struct Node { next: AtomicPtr<Node> }`. Nothing decides a type that is only said to be itself.
    #[test]
    fn a_type_has_a_value_in_a_cycle_that_holds() {
        // struct A(<A as Plain>::Out); impl Plain for A where A: Auto { type Out = (); } or { type Out = Self::Out; }
        let terms = Terms::new(None);
        let types = &mut Types::new(Interner::new(&terms));
        let a = types.leaf(Kind::Adt, STRUCTS);
        let out = types.make(Kind::Alias, OUT.0, &[a]);
        let [auto_a, plain_a] = [AUTO, PLAIN].map(|of| holds(types, a, of));
        let unit = types.common.unit;
        for (value, known, answer) in [(unit, Some(unit), Answer::Yes), (out, None, Answer::Maybe)] {
            let small = Small::new(types, vec![vec![out]]).with(types, plain_a, &[auto_a], Some(value));
            let world = World::new(small, LIMIT, |_, _| None);
            for goal_first in [true, false] {
                let mut infer = Infer::new(&world, Interner::new(&terms));
                for is_goal in [goal_first, !goal_first] {
                    infer.next_body(&[]);
                    if is_goal {
                        assert_eq!(infer.prove(auto_a), Ok(answer), "{goal_first}");
                    } else {
                        assert_eq!(infer.project(out), Ok(known), "{goal_first}");
                    }
                }
            }
        }
    }

    #[test]
    fn the_limit_does_not_depend_on_what_is_kept() {
        // struct S0(S1); struct S1(S2); and so on
        const COUNT: usize = LIMIT + 50;
        let terms = Terms::new(None);
        let types = &mut Types::new(Interner::new(&terms));
        let all: Vec<_> = (0..COUNT as u32).map(|n| types.leaf(Kind::Adt, STRUCTS + n)).collect();
        let small = Small::new(types, (1..=COUNT).map(|n| all.get(n).copied().into_iter().collect()).collect());
        let goals: Vec<_> = all.iter().map(|&on| holds(types, on, AUTO)).collect();
        let world = World::new(small, LIMIT, |_, _| None);
        for backwards in [false, true] {
            let mut infer = Infer::new(&world, Interner::new(&terms));
            for n in 0..COUNT {
                let n = if backwards { COUNT - 1 - n } else { n };
                infer.next_body(&[]);
                let expected = if COUNT - 1 - n <= LIMIT { Answer::Yes } else { Answer::Maybe };
                assert_eq!(infer.prove(goals[n]), Ok(expected), "S{n}, backwards: {backwards}");
            }
        }
    }

    #[test]
    fn what_is_not_supported_is_not_a_no() {
        // struct A; struct B; struct C(B); impl Plain for A {} without its `Out`.
        // impl Auto for B where <A as Plain>::Out: Auto {}
        let terms = Terms::new(None);
        let types = &mut Types::new(Interner::new(&terms));
        let [a, b, c] = [0, 1, 2].map(|n| types.leaf(Kind::Adt, STRUCTS + n));
        let out = types.make(Kind::Alias, OUT.0, &[a]);
        let [auto_out, auto_b, auto_c] = [out, b, c].map(|on| holds(types, on, AUTO));
        let plain_a = holds(types, a, PLAIN);
        let small = Small::new(types, vec![vec![], vec![], vec![b]]);
        let small = small.with(types, plain_a, &[], None).with(types, auto_b, &[auto_out], None);
        let world = World::new(small, LIMIT, |_, _| None);
        let mut infer = Infer::new(&world, Interner::new(&terms));
        // Twice, because nothing may be kept.
        for goal in [auto_b, auto_c, auto_b, auto_c] {
            infer.next_body(&[]);
            assert_eq!(infer.prove(goal), Err(Stop::Unsupported("an associated type without a value")));
        }
    }

    #[test]
    fn what_one_body_assumes_does_not_hold_in_others() {
        // struct A; fn one() where A: Plain {} fn other() {}
        let terms = Terms::new(None);
        let types = &mut Types::new(Interner::new(&terms));
        let a = types.leaf(Kind::Adt, STRUCTS);
        let goal = holds(types, a, PLAIN);
        let world = World::new(Small::new(types, vec![vec![]]), LIMIT, |_, _| None);
        let assumed: &[Clause] = &[Clause::Trait(goal)];
        let mut infer = Infer::new(&world, Interner::new(&terms));
        for (environment, expected) in [(assumed, Answer::Yes), (&assumed[1..], Answer::No), (assumed, Answer::Yes)] {
            infer.next_body(environment);
            assert_eq!(infer.prove(goal), Ok(expected));
        }
    }
}
