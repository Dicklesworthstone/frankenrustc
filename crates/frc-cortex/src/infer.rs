//! Inference variables, unification, and the goals that wait for variables, for one body at a time (plan §11.4).

use std::collections::HashMap;

use frc_base::{Flags, Interner, Term};

use crate::exact::Demands;
use crate::facts::{Clause, Fast, Known, Limit, Loader, World};
use crate::solve::{Answer, Assumed, Kept, verdict};
use crate::types::{ALIAS, Def, Kind, Types};
use crate::well::Fine;

/// Why a body was not checked to its end.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Stop {
    /// Two types should be equal and are not, or something does not hold. For a correct program, the checker is wrong.
    Mismatch(&'static str),
    /// The type has to be known here and is not.
    Unknown(&'static str),
    /// The checker cannot do this yet.
    Unsupported(&'static str),
}

pub type Checks<T> = Result<T, Stop>;

#[derive(Clone, Copy, Debug)]
pub(crate) enum Goal {
    Clause(Clause),
    /// Of a coercion between two variables. It becomes an equation as soon as one of them is known.
    Equal(Term, Term),
}

#[derive(Clone, Copy)]
struct Pending {
    goal: Goal,
    /// Trying it again is useless while all of these variables are open.
    waits_for: [u32; 3],
    waits: Waits,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Waits {
    /// It was not tried yet, or too many variables matter.
    Never,
    For(u8),
}

struct Variable {
    value: Option<Term>,
    kind: Kind,
    /// The term for the variable itself.
    term: Term,
}

/// The state that [`Infer::undo_to`] goes back to.
pub(crate) struct Mark {
    changes: usize,
    variables: usize,
    goals: usize,
    diverging: usize,
    limits: usize,
    dirty: bool,
}

pub(crate) struct Infer<'w, 's, L> {
    pub world: &'w World<L>,
    pub types: Types<'s>,
    /// The clauses in scope of the body.
    pub environment: &'w [Clause],
    /// Those that count only if nothing else answers. See [`crate::tree::Body::last_resort`].
    pub last_resort: &'w [Clause],
    /// The item that is checked, for the types of its parameters.
    pub within: Option<Def>,
    pub fine: Fine,
    variables: Vec<Variable>,
    /// Variables that got a value since the first open mark.
    changes: Vec<u32>,
    marks: u32,
    goals: Vec<Pending>,
    /// Whether a goal is new or a variable got a value since the last [`Infer::select`].
    dirty: bool,
    /// Types of expressions that never end. They become `!` if nothing else decides.
    pub diverging: Vec<Term>,
    /// Answers for goals without variables, for all bodies and for this body.
    pub answers: [HashMap<Term, Kept<Answer>, Fast>; 2],
    /// The same for normalized associated types.
    pub projections: [HashMap<Term, Kept<Term>, Fast>; 2],
    /// Whether this body has clauses that mention no parameter.
    pub is_special: bool,
    /// Whether "no" has to be right for all crates that there may be, and variables stand for every type. Such answers must
    /// not be mixed with others, so this never changes.
    pub in_coherence: bool,
    /// Goals and associated types without variables that are being answered, for cycles.
    pub active: Vec<Term>,
    /// The first active goal that an answer since then has relied on.
    pub relied_on: usize,
    /// How deep goals were nested since then. It is above the limit if something was cut off.
    pub deepest: usize,
    /// How many associated types with variables are being looked up, each because of the one before.
    pub nested: usize,
    /// Goals that hold if active goals hold which are not answered yet.
    pub assumed: Assumed,
    /// How many goals this body has tried, to stop before it takes forever.
    pub steps: u32,
    /// How many variables got a value.
    bound: u32,
    /// For messages: the last goals that do not hold, those that caused others first.
    pub refused: Vec<Term>,
    /// For messages: the last types that are not equal.
    pub unequal: Option<[Term; 2]>,
    /// How many choices between implementations are open around the current one.
    pub choices: u32,
    /// The closures of this body that mention variables from outside. They cannot become function pointers.
    pub capturing: Vec<Def>,
    /// What closures hold, for whoever asks after the types of the body are found.
    pub captures: HashMap<Def, Vec<Term>, Fast>,
    /// Whether terms have their lifetimes, see [`crate::exact`]. This never changes either.
    pub is_exact: bool,
    /// What the answers since the current goal demand of lifetimes. It goes away with the attempt that they belong to.
    pub limits: Vec<Limit>,
    /// How many lifetimes are to be found out in the current goal.
    pub opened: u32,
    /// What the answers and associated types that are kept demand.
    pub demands: [HashMap<Term, Demands, Fast>; 2],
}

impl<'w, 's, L: Loader> Infer<'w, 's, L> {
    pub fn new(world: &'w World<L>, terms: Interner<'s>) -> Self {
        Infer {
            world,
            types: Types::new(terms),
            environment: &[],
            last_resort: &[],
            within: None,
            fine: Default::default(),
            variables: Vec::new(),
            changes: Vec::new(),
            marks: 0,
            goals: Vec::new(),
            dirty: false,
            diverging: Vec::new(),
            answers: Default::default(),
            projections: Default::default(),
            is_special: false,
            in_coherence: false,
            active: Vec::new(),
            relied_on: usize::MAX,
            deepest: 0,
            nested: 0,
            assumed: Assumed::default(),
            steps: 0,
            bound: 0,
            refused: Vec::new(),
            unequal: None,
            choices: 0,
            capturing: Vec::new(),
            captures: HashMap::default(),
            is_exact: false,
            limits: Vec::new(),
            opened: 0,
            demands: Default::default(),
        }
    }

    /// Forgets everything about the last body.
    pub fn next_body(&mut self, environment: &'w [Clause]) {
        self.types.terms.next_body();
        self.environment = environment;
        self.last_resort = &[];
        self.variables.clear();
        self.changes.clear();
        self.marks = 0;
        self.goals.clear();
        self.dirty = false;
        self.diverging.clear();
        self.answers[1].clear();
        self.projections[1].clear();
        self.fine[1].clear();
        self.is_special = environment.iter().any(|&clause| {
            let (Clause::Trait(about) | Clause::Projection(about, _)) = clause;
            // Goals are kept without their lifetimes, so parameters that are lifetimes do not count.
            !self.types.has(about, Flags::PARAM) || self.is_exact && !self.has_type_param(about)
        });
        self.demands[1].clear();
        self.limits.clear();
        self.opened = 0;
        self.active.clear();
        self.relied_on = usize::MAX;
        self.deepest = 0;
        self.assumed.clear();
        self.steps = 0;
        self.choices = 0;
        self.unequal = None;
        self.refused.clear();
        self.capturing.clear();
    }

    fn has_type_param(&self, term: Term) -> bool {
        let view = self.types.view(term);
        Kind::of(&view) == Kind::Param
            || view.flags().has_any(Flags::PARAM) && view.args().any(|arg| self.has_type_param(arg))
    }

    #[inline]
    pub fn open(&mut self, kind: Kind) -> Term {
        let term = self.types.leaf(kind, self.variables.len() as u32);
        self.variables.push(Variable { value: None, kind, term });
        term
    }

    #[inline]
    pub fn variable(&mut self) -> Term {
        self.open(Kind::Var)
    }

    /// The type itself, or what is known about a variable.
    #[inline]
    pub fn shallow(&self, mut ty: Term) -> Term {
        loop {
            let view = self.types.view(ty);
            if !Kind::of(&view).is_variable() {
                return ty;
            }
            match self.variables[view.data() as usize].value {
                Some(value) => ty = value,
                None => return ty,
            }
        }
    }

    /// Whether all variables of the term still exist.
    pub fn is_live(&self, term: Term) -> bool {
        let view = self.types.view(term);
        if Kind::of(&view).is_variable() {
            return (view.data() as usize) < self.variables.len();
        }
        view.args().all(|arg| self.is_live(arg))
    }

    #[inline]
    pub fn kind(&self, ty: Term) -> Kind {
        self.types.kind(self.shallow(ty))
    }

    pub fn is_open(&self, ty: Term) -> bool {
        self.kind(ty) == Kind::Var
    }

    /// Puts what is known in the place of all variables.
    pub fn resolve(&mut self, term: Term) -> Term {
        if !self.types.has(term, Flags::INFER) {
            return term;
        }
        let known = self.shallow(term);
        if known != term {
            return self.resolve(known);
        }
        let view = self.types.view(term);
        if view.is_empty() {
            return term;
        }
        let (kind, data) = (Kind::of(&view), view.data());
        let old = self.types.args(term);
        let new: Vec<_> = old.iter().map(|&arg| self.resolve(arg)).collect();
        if new == old { term } else { self.types.make(kind, data, &new) }
    }

    /// Makes both types equal, or reports that they cannot be. Variables may have got values even then, so a caller that
    /// goes on afterwards uses [`Infer::attempt`].
    pub fn unify(&mut self, a: Term, b: Term) -> Checks<()> {
        let (a, b) = (self.shallow(a), self.shallow(b));
        if a == b {
            return Ok(());
        }
        let (view, other) = (self.types.view(a), self.types.view(b));
        let (kind, other_kind) = (Kind::of(&view), Kind::of(&other));
        match (kind, other_kind) {
            (Kind::Var, Kind::Var) if view.data() < other.data() => return self.bind(b, a),
            (Kind::Var, _) => return self.bind(a, b),
            (_, Kind::Var) => return self.bind(b, a),
            (Kind::IntVar, _) if other_kind.is_integral() => return self.bind(a, b),
            (_, Kind::IntVar) if kind.is_integral() => return self.bind(b, a),
            (Kind::FloatVar, _) if other_kind.is_float() => return self.bind(a, b),
            (_, Kind::FloatVar) if kind.is_float() => return self.bind(b, a),
            _ if self.is_exact && kind.is_lifetime() && other_kind.is_lifetime() => return self.same_lifetime(a, b),
            _ => {}
        }
        if kind != other_kind || view.data() != other.data() || view.len() != other.len() || view.is_empty() {
            if self.in_coherence && (kind == Kind::Opaque || other_kind == Kind::Opaque) {
                return Err(Stop::Unsupported("a hidden type that may be equal to another type"));
            }
            self.unequal = Some([a, b]);
            return Err(Stop::Mismatch("types differ"));
        }
        for n in 0..view.len() {
            let (one, two) = (self.types.arg(a, n), self.types.arg(b, n));
            self.unify(one, two)?;
        }
        Ok(())
    }

    fn bind(&mut self, variable: Term, to: Term) -> Checks<()> {
        if self.types.has(to, Flags::INFER) && self.mentions(to, variable) {
            return Err(Stop::Mismatch("infinite type"));
        }
        let number = self.types.data(variable);
        self.variables[number as usize].value = Some(to);
        self.bound += 1;
        if self.marks > 0 {
            self.changes.push(number);
        }
        self.dirty = true;
        Ok(())
    }

    /// Whether the variable, which is open, is a part of the type.
    pub fn mentions(&self, ty: Term, variable: Term) -> bool {
        let ty = self.shallow(ty);
        if ty == variable {
            return true;
        }
        let view = self.types.view(ty);
        view.flags().has_any(Flags::INFER) && view.args().any(|arg| self.mentions(arg, variable))
    }

    fn mark(&mut self) -> Mark {
        self.marks += 1;
        Mark {
            changes: self.changes.len(),
            variables: self.variables.len(),
            goals: self.goals.len(),
            diverging: self.diverging.len(),
            limits: self.limits.len(),
            dirty: self.dirty,
        }
    }

    fn undo_to(&mut self, mark: Mark) {
        for &changed in &self.changes[mark.changes..] {
            self.variables[changed as usize].value = None;
        }
        self.changes.truncate(mark.changes);
        self.variables.truncate(mark.variables);
        self.goals.truncate(mark.goals);
        self.diverging.truncate(mark.diverging);
        self.limits.truncate(mark.limits);
        self.dirty = mark.dirty;
        self.marks -= 1;
    }

    /// Does something that has no effect if it fails. It must not call [`Infer::select`].
    pub fn attempt<T>(&mut self, act: impl FnOnce(&mut Self) -> Checks<T>) -> Checks<T> {
        let mark = self.mark();
        let result = act(self);
        if result.is_err() {
            self.undo_to(mark);
        } else {
            self.marks -= 1;
            if self.marks == 0 {
                self.changes.clear();
            }
        }
        result
    }

    /// Does something that has no effect in any case. It does not see the goals that are pending, and types with
    /// variables that it made are void afterwards.
    pub fn probe<T>(&mut self, act: impl FnOnce(&mut Self) -> T) -> T {
        let goals = std::mem::take(&mut self.goals);
        let mark = self.mark();
        self.dirty = false;
        let result = act(self);
        self.undo_to(mark);
        self.goals = goals;
        result
    }

    /// Notes that something has to hold.
    pub fn register(&mut self, goal: Goal) {
        self.goals.push(Pending { goal, waits_for: [0; 3], waits: Waits::Never });
        self.dirty = true;
    }

    /// Whether a goal is still open.
    pub fn waits(&self) -> bool {
        !self.goals.is_empty()
    }

    /// Notes that the clauses of an item have to hold for these arguments.
    pub fn register_clauses(&mut self, clauses: &[Clause], args: &[Term]) -> Checks<()> {
        for &clause in clauses {
            let clause = self.clause(clause, args)?;
            self.register(Goal::Clause(clause));
        }
        Ok(())
    }

    /// A clause for these arguments.
    pub fn clause(&mut self, clause: Clause, args: &[Term]) -> Checks<Clause> {
        Ok(match clause {
            Clause::Trait(of) => Clause::Trait(self.instance(of, args)?),
            Clause::Projection(alias, value) => {
                // The alias itself stays, because the clause is about it.
                let alias = self.types.instantiate(alias, args);
                let alias = self.normalize_args(alias)?;
                Clause::Projection(alias, self.instance(value, args)?)
            }
        })
    }

    /// A type with everything that is known about it, and with the types behind opaque ones. A recursive call mentions the
    /// opaque type of its own function.
    pub fn uncovered(&mut self, ty: Term, hidden: &[(Def, Term)]) -> Term {
        let ty = self.resolve(ty);
        if hidden.is_empty() {
            return ty;
        }
        let view = self.types.view(ty);
        let (kind, data) = (Kind::of(&view), view.data());
        let old = self.types.args(ty);
        if kind == Kind::Opaque
            && let Some(&(_, behind)) = hidden.iter().find(|(of, _)| of.0 == data)
        {
            let behind = self.resolve(behind);
            return self.types.instantiate(behind, &old);
        }
        let new: Vec<_> = old.iter().map(|&arg| self.uncovered(arg, hidden)).collect();
        if new == old { ty } else { self.types.make(kind, data, &new) }
    }

    /// Goals that wait for something, for the search of what is expected of a closure.
    pub fn pending(&self) -> impl Iterator<Item = Goal> + '_ {
        self.goals.iter().map(|pending| pending.goal)
    }

    /// Goes through the goals until none of them makes progress.
    pub fn select(&mut self) -> Checks<()> {
        // An `impl` next to all others needs few, unless its clauses lead back to themselves.
        let limit = if self.in_coherence { 10_000 } else { 200_000 };
        while self.dirty {
            self.dirty = false;
            let mut goals = std::mem::take(&mut self.goals);
            let mut kept = 0;
            for n in 0..goals.len() {
                let mut pending = goals[n];
                if !self.is_stalled(&pending) {
                    self.steps += 1;
                    if self.steps > limit {
                        self.deepest = usize::MAX;
                        return Err(Stop::Unsupported("too many goals"));
                    }
                    if self.marks == 0 {
                        self.refused.clear();
                    }
                    let (added, dirty, bound) = (self.goals.len(), self.dirty, self.bound);
                    let limits = self.limits.len();
                    match self.step(pending.goal)? {
                        Answer::Yes => continue,
                        Answer::No => {
                            if let Goal::Clause(Clause::Trait(of) | Clause::Projection(of, _)) = pending.goal {
                                self.refused.push(of);
                            }
                            return Err(Stop::Mismatch("a goal does not hold"));
                        }
                        Answer::Maybe => {
                            if self.bound == bound {
                                // Goals of an attempt that led to nothing. The next one makes them again.
                                self.goals.truncate(added);
                                self.limits.truncate(limits);
                                self.dirty = dirty;
                            }
                            self.stall(&mut pending);
                        }
                    }
                }
                goals[kept] = pending;
                kept += 1;
            }
            goals.truncate(kept);
            goals.append(&mut self.goals);
            self.goals = goals;
        }
        Ok(())
    }

    /// The answer to all goals of a [`Infer::probe`] together.
    pub fn finish(&mut self) -> Checks<Answer> {
        Ok(match verdict(self.select())? {
            Answer::Yes if !self.goals.is_empty() => Answer::Maybe,
            answer => answer,
        })
    }

    fn is_stalled(&self, pending: &Pending) -> bool {
        match pending.waits {
            Waits::Never => false,
            Waits::For(count) => pending.waits_for[..usize::from(count)]
                .iter()
                .all(|&variable| self.variables[variable as usize].value.is_none()),
        }
    }

    fn stall(&mut self, pending: &mut Pending) {
        let about = match pending.goal {
            Goal::Clause(Clause::Trait(of) | Clause::Projection(of, _)) => of,
            Goal::Equal(a, b) => {
                let numbers = [a, b].map(|ty| self.types.data(self.shallow(ty)));
                pending.waits_for[..2].copy_from_slice(&numbers);
                pending.waits = Waits::For(2);
                return;
            }
        };
        let me = self.shallow(self.types.arg(about, 0));
        let mut found = Vec::new();
        self.open_in(if self.types.kind(me) == Kind::Var { me } else { about }, &mut found);
        pending.waits = Waits::Never;
        if (1..=pending.waits_for.len()).contains(&found.len()) {
            pending.waits_for[..found.len()].copy_from_slice(&found);
            pending.waits = Waits::For(found.len() as u8);
        }
    }

    fn open_in(&self, term: Term, found: &mut Vec<u32>) {
        let term = self.shallow(term);
        let view = self.types.view(term);
        if Kind::of(&view).is_variable() {
            if !found.contains(&view.data()) {
                found.push(view.data());
            }
        } else if view.flags().has_any(Flags::INFER) {
            view.args().for_each(|arg| self.open_in(arg, found));
        }
    }

    /// The type itself, or what the pending goals say about it.
    pub fn known(&mut self, ty: Term) -> Checks<Term> {
        if self.types.has(ty, Flags::INFER) && self.dirty {
            self.select()?;
        }
        Ok(self.shallow(ty))
    }

    /// The same for a place where the type must be known.
    pub fn demand(&mut self, ty: Term) -> Checks<Term> {
        let ty = self.known(ty)?;
        if self.types.kind(ty) == Kind::Var { Err(Stop::Unknown("type annotations needed")) } else { Ok(ty) }
    }

    /// What is left open becomes `!` for expressions that never end, `i32` and `f64`, as in
    /// `rustc_hir_typeck/src/fallback.rs` at 6f5af70d5 (MIT or Apache-2.0).
    pub fn fall_back(&mut self) -> Checks<()> {
        self.select()?;
        for ty in std::mem::take(&mut self.diverging) {
            if self.is_open(ty) {
                self.unify(ty, self.types.common.never)?;
            }
        }
        for float in self.short_floats() {
            let short = self.types.leaf(Kind::Float, 4);
            self.unify(float, short)?;
        }
        for n in 0..self.variables.len() {
            let Variable { value: None, kind, term } = self.variables[n] else { continue };
            match kind {
                Kind::IntVar => self.unify(term, self.types.common.i32)?,
                Kind::FloatVar => self.unify(term, self.types.common.f64)?,
                _ => {}
            }
        }
        self.select()
    }

    /// Numbers of which nothing is known but that `f32: From<_>` has to hold for them. They become `f32`.
    fn short_floats(&self) -> Vec<Term> {
        let Some(from) = self.world.known(Known::From) else { return vec![] };
        let about = self.pending().filter_map(|goal| match goal {
            Goal::Clause(Clause::Trait(of)) if self.types.def(of) == from => Some(of),
            _ => None,
        });
        let asked = about.filter_map(|of| {
            let (me, other) = (self.shallow(self.types.arg(of, 0)), self.shallow(self.types.arg(of, 1)));
            let is_short = self.types.kind(me) == Kind::Float && self.types.data(me) == 4;
            (is_short && self.types.kind(other) == Kind::FloatVar).then_some(other)
        });
        asked.collect()
    }

    /// A written type, with a variable for each hole.
    pub fn written(&mut self, ty: Term) -> Checks<Term> {
        let ty = self.fill(ty, &mut Vec::new());
        self.normalize(ty)
    }

    fn fill(&mut self, ty: Term, holes: &mut Vec<(u32, Term)>) -> Term {
        let view = self.types.view(ty);
        let (kind, data) = (Kind::of(&view), view.data());
        if kind == Kind::Hole {
            if let Some(&(_, known)) = holes.iter().find(|(number, _)| *number == data) {
                return known;
            }
            let new = self.variable();
            holes.push((data, new));
            return new;
        }
        if view.is_empty() || !view.flags().has_any(Flags::PARAM) {
            return ty;
        }
        let old = self.types.args(ty);
        let new: Vec<_> = old.iter().map(|&arg| self.fill(arg, holes)).collect();
        if new == old { ty } else { self.types.make(kind, data, &new) }
    }

    /// The part of a signature or clause for these arguments, with its associated types normalized.
    #[inline]
    pub fn instance(&mut self, term: Term, args: &[Term]) -> Checks<Term> {
        let term = self.types.instantiate(term, args);
        self.normalize(term)
    }

    /// A type without variables, with every associated type replaced by what it is.
    pub fn normal(&mut self, ty: Term) -> Checks<Term> {
        if !self.types.has(ty, ALIAS) {
            return Ok(ty);
        }
        let ty = self.normalize(ty)?;
        if !self.types.has(ty, Flags::INFER) {
            return Ok(ty);
        }
        self.select()?;
        let ty = self.resolve(ty);
        if self.types.has(ty, Flags::INFER) { Err(Stop::Unknown("an associated type stays open")) } else { Ok(ty) }
    }

    /// After an error, for whoever goes on with another question about the same body.
    pub fn forget_goals(&mut self) {
        self.goals.clear();
        self.dirty = false;
    }

    /// Replaces associated types by what they are.
    #[inline]
    pub fn normalize(&mut self, term: Term) -> Checks<Term> {
        if self.types.has(term, ALIAS) { self.normalize_alias(term) } else { Ok(term) }
    }

    fn normalize_alias(&mut self, term: Term) -> Checks<Term> {
        let term = self.normalize_args(term)?;
        if self.types.kind(term) != Kind::Alias {
            return Ok(term);
        }
        if let Some(known) = self.project(term)? {
            return Ok(known);
        }
        let value = self.variable();
        self.register(Goal::Clause(Clause::Projection(term, value)));
        Ok(value)
    }

    pub(crate) fn normalize_args(&mut self, term: Term) -> Checks<Term> {
        let view = self.types.view(term);
        let (kind, data) = (Kind::of(&view), view.data());
        let mut args = self.types.args(term);
        let mut changed = false;
        for arg in &mut args {
            let new = self.normalize(*arg)?;
            changed |= new != *arg;
            *arg = new;
        }
        Ok(if changed { self.types.make(kind, data, &args) } else { term })
    }
}
