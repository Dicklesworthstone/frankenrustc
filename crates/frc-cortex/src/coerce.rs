//! Coercions: what may happen to a value on its way to a place of another type.
//!
//! What is tried, and in which order, follows `rustc_hir_typeck/src/coercion.rs` at 6f5af70d5 (MIT or Apache-2.0).

use frc_base::{Flags, Term};

use crate::check::Checker;
use crate::facts::{Clause, DynShape, Known, Loader};
use crate::infer::{Checks, Goal, Infer, Stop};
use crate::solve::{Answer, verdict};
use crate::tree::ExprId;
use crate::types::{Def, Kind};

const MISMATCH: Stop = Stop::Mismatch("no coercion");

/// Values from several places that have to get one type, such as the arms of a `match`.
#[derive(Default)]
pub(crate) struct Merge {
    /// The type that is asked for. Missing if nothing is.
    pub expected: Option<Term>,
    merged: Option<Term>,
    exprs: Vec<ExprId>,
}

impl Merge {
    pub fn new(expected: Option<Term>) -> Self {
        Merge { expected, ..Merge::default() }
    }
}

/// Whether a pointer to a function of the first sort can become one of the second: they are equal, or safe and unsafe.
fn may_become(from: u32, to: u32) -> bool {
    from == to || from | 1 == to
}

impl<L: Loader> Checker<'_, '_, L> {
    /// Adds the value of an expression.
    pub(crate) fn merge(&mut self, all: &mut Merge, expr: ExprId, ty: Term) -> Checks<()> {
        let merged = if let (Some(merged), [_, ..]) = (all.merged, &all.exprs[..]) {
            self.common(&all.exprs, merged, expr, ty)?
        } else if let Some(expected) = all.expected {
            self.coerce(expr, ty, expected)?
        } else {
            self.coerce_to_any(expr, ty)?
        };
        all.merged = Some(merged);
        all.exprs.push(expr);
        Ok(())
    }

    /// Adds `()` without an expression, such as that of a missing `else`.
    pub(crate) fn merge_unit(&mut self, all: &mut Merge) -> Checks<()> {
        let unit = self.infer.types.common.unit;
        match all.merged.or(all.expected) {
            Some(before) => self.infer.unify(before, unit)?,
            // This decides what the next one may be, as in `break; .. break 3`.
            None => all.expected = Some(unit),
        }
        all.merged = Some(unit);
        Ok(())
    }

    /// The type of all values together. It is `!` if there are none.
    pub(crate) fn merged(&self, all: Merge) -> Term {
        all.merged.unwrap_or(self.infer.types.common.never)
    }

    /// A value whose type nobody asks for. Only `!` changes: it may still become anything.
    pub(crate) fn coerce_to_any(&mut self, expr: ExprId, ty: Term) -> Checks<Term> {
        let ty = self.infer.known(ty)?;
        if self.infer.types.kind(ty) != Kind::Never {
            return Ok(ty);
        }
        let any = self.infer.variable();
        self.coerce(expr, ty, any)
    }

    /// Lets the value of an expression become `to`.
    pub(crate) fn coerce(&mut self, expr: ExprId, from: Term, to: Term) -> Checks<Term> {
        let from = self.infer.known(from)?;
        let target = self.infer.coerce(from, to, false)?;
        self.adjust(expr, from, target);
        Ok(target)
    }

    fn adjust(&mut self, expr: ExprId, from: Term, to: Term) {
        if from != to {
            self.out.adjusted[expr.index()] = Some(to);
        }
    }

    /// The common type of values before and a new one.
    fn common(&mut self, exprs: &[ExprId], before: Term, expr: ExprId, ty: Term) -> Checks<Term> {
        let (before, ty) = (self.infer.known(before)?, self.infer.known(ty)?);
        let (before, ty) = (self.infer.resolve(before), self.infer.resolve(ty));
        if before == ty {
            return Ok(before);
        }
        let kinds = (self.infer.types.kind(before), self.infer.types.kind(ty));
        if let (Kind::FnDef | Kind::Closure, Kind::FnDef | Kind::Closure) = kinds {
            if kinds.0 == kinds.1 && self.infer.attempt(|infer| infer.unify(before, ty)).is_ok() {
                return Ok(before);
            }
            if !self.infer.has_pointer(before) || !self.infer.has_pointer(ty) {
                return Err(MISMATCH);
            }
            let (mut one, mut two) = (self.infer.as_pointer(before)?, self.infer.as_pointer(ty)?);
            let (sort, other) = (self.infer.types.data(one), self.infer.types.data(two));
            // One `unsafe` function makes all of them `unsafe`.
            if may_become(sort, other) {
                let args = self.infer.types.args(one);
                one = self.infer.types.make(Kind::FnPtr, other, &args);
            } else if may_become(other, sort) {
                let args = self.infer.types.args(two);
                two = self.infer.types.make(Kind::FnPtr, sort, &args);
            }
            self.infer.unify(one, two)?;
            for &expr in exprs.iter().chain([&expr]) {
                self.adjust(expr, before, one);
            }
            return Ok(one);
        }
        if self.out.adjusted[expr.index()].is_none()
            && let Ok(target) = self.infer.coerce(ty, before, true)
        {
            self.adjust(expr, ty, target);
            return Ok(target);
        }
        let target = self.infer.coerce(before, ty, true)?;
        for &expr in exprs {
            self.adjust(expr, before, target);
        }
        Ok(target)
    }
}

impl<L: Loader> Infer<'_, '_, L> {
    /// Finds the coercion between two types and returns what the target is then. A failure has no effect. With `common`,
    /// neither type is the one that counts.
    pub fn coerce(&mut self, from: Term, to: Term, common: bool) -> Checks<Term> {
        let (from, to) = (self.shallow(from), self.shallow(to));
        if from == to {
            return Ok(to);
        }
        let (kind, to_kind) = (self.types.kind(from), self.types.kind(to));
        if kind == Kind::Never {
            if to_kind == Kind::Var {
                self.diverging.push(to);
            }
            return Ok(to);
        }
        if kind == Kind::Var {
            if to_kind != Kind::Var {
                return self.equate(from, to);
            }
            if !common {
                self.register(Goal::Equal(from, to));
                return Ok(to);
            }
            let both = self.variable();
            self.register(Goal::Equal(from, both));
            self.register(Goal::Equal(to, both));
            return Ok(both);
        }
        match self.attempt(|infer| infer.unsize(from, to)) {
            Ok(()) => return Ok(to),
            Err(Stop::Mismatch(_)) => {}
            Err(stop) => return Err(stop),
        }
        match (kind, to_kind) {
            (Kind::Ref | Kind::Ptr, Kind::Ptr) => {
                self.check_mutability(from, to)?;
                let (one, two) = (self.types.arg(from, 0), self.types.arg(to, 0));
                self.equate(one, two)?;
                Ok(to)
            }
            (Kind::Ref, Kind::Ref) => {
                self.check_mutability(from, to)?;
                let target = self.types.arg(to, 0);
                let mut ty = from;
                while let Some((next, _)) = self.deref(ty, false)? {
                    if self.equate(next, target).is_ok() {
                        return Ok(to);
                    }
                    ty = next;
                }
                Err(MISMATCH)
            }
            (Kind::FnDef | Kind::Closure | Kind::FnPtr, Kind::FnPtr) => {
                let pointer = self.as_pointer(from)?;
                let (sort, to_sort) = (self.types.data(pointer), self.types.data(to));
                if !may_become(sort, to_sort) || !self.has_pointer(from) {
                    return Err(MISMATCH);
                }
                if kind == Kind::FnDef && to_sort & 1 == 0 && self.world.signature(self.types.def(from)).needs_features
                {
                    // Code that has these features itself may do this.
                    return Err(Stop::Unsupported("a pointer to a function that needs features"));
                }
                let args = self.types.args(pointer);
                let pointer = self.types.make(Kind::FnPtr, to_sort, &args);
                self.equate(pointer, to)?;
                Ok(to)
            }
            _ => self.equate(from, to),
        }
    }

    fn equate(&mut self, from: Term, to: Term) -> Checks<Term> {
        self.attempt(|infer| infer.unify(from, to))?;
        Ok(to)
    }

    fn check_mutability(&self, from: Term, to: Term) -> Checks<()> {
        if self.types.data(from) < self.types.data(to) { Err(MISMATCH) } else { Ok(()) }
    }

    /// Whether a function or closure can become a function pointer.
    fn has_pointer(&self, ty: Term) -> bool {
        match self.types.kind(ty) {
            Kind::FnDef => !self.world.signature(self.types.def(ty)).is_intrinsic,
            Kind::Closure => !self.capturing.contains(&self.types.def(ty)),
            _ => true,
        }
    }

    /// The function pointer that a function, closure or function pointer can become.
    pub fn as_pointer(&mut self, ty: Term) -> Checks<Term> {
        match self.types.kind(ty) {
            Kind::FnDef => {
                let args = self.types.args(ty);
                let signature = self.world.signature(self.types.def(ty));
                self.instance(signature.pointer, &args)
            }
            Kind::Closure => Ok(self.types.arg(ty, 0)),
            _ => Ok(ty),
        }
    }

    /// The coercion to a pointer with more information, such as from `&[T; 3]` to `&[T]`. The heads of the types decide.
    /// What else has to hold becomes pending.
    fn unsize(&mut self, from: Term, to: Term) -> Checks<()> {
        let (from, to) = (self.shallow(from), self.shallow(to));
        match (self.types.kind(from), self.types.kind(to)) {
            (Kind::Ref, Kind::Ref | Kind::Ptr) | (Kind::Ptr, Kind::Ptr) => {
                self.check_mutability(from, to)?;
                self.unsize_target(self.types.arg(from, 0), self.types.arg(to, 0))
            }
            (Kind::Adt, Kind::Adt) if self.types.def(from) == self.types.def(to) => {
                let world = self.world;
                let (Some(coerce), Some(unsize)) = (world.known(Known::CoerceUnsized), world.known(Known::Unsize))
                else {
                    return Err(MISMATCH);
                };
                let head = self.types.head(from).expect("an ADT has a head");
                let Some(&[found]) = world.impls(coerce).by_head.get(&head).map(|alike| &alike.all[..]) else {
                    return Err(MISMATCH);
                };
                let args = self.fresh_args(found, |_| None);
                let header = world.implementation(found).trait_ref.expect("an impl of a trait has a header");
                let header = self.instance(header, &args)?;
                let goal = self.types.make(Kind::Trait, coerce.0, &[from, to]);
                self.unify(header, goal)?;
                for &clause in world.clauses(found) {
                    let clause = self.clause(clause, &args)?;
                    if let Clause::Trait(of) = clause {
                        let (def, one) = (self.types.def(of), self.types.arg(of, 0));
                        if def == unsize {
                            self.unsize_target(one, self.types.arg(of, 1))?;
                            continue;
                        } else if def == coerce {
                            self.unsize(one, self.types.arg(of, 1))?;
                            continue;
                        }
                    }
                    self.register(Goal::Clause(clause));
                }
                Ok(())
            }
            _ => Err(MISMATCH),
        }
    }

    /// The answer to the goal `from: Unsize<to>`.
    pub(crate) fn may_unsize(&mut self, from: Term, to: Term) -> Checks<Answer> {
        let (from, to) = (self.shallow(from), self.shallow(to));
        let kinds = (self.types.kind(from), self.types.kind(to));
        if let (Kind::Var, _) | (_, Kind::Var) = kinds {
            return Ok(Answer::Maybe);
        }
        if from == to && kinds.0 == Kind::Dyn {
            return Ok(Answer::Yes);
        }
        verdict(self.attempt(|infer| infer.unsize_target(from, to)))
    }

    /// `from: Unsize<to>`
    fn unsize_target(&mut self, from: Term, to: Term) -> Checks<()> {
        let (from, to) = (self.shallow(from), self.shallow(to));
        match (self.types.kind(from), self.types.kind(to)) {
            (Kind::Array, Kind::Slice) => self.unify(self.types.arg(from, 0), self.types.arg(to, 0)),
            (Kind::Str | Kind::Slice, Kind::Dyn) => Err(MISMATCH),
            // It could still become the trait object itself.
            (Kind::Var, Kind::Dyn) if !self.is_sized(from) => Err(MISMATCH),
            (Kind::Dyn, Kind::Dyn) => self.upcast(from, to),
            (_, Kind::Dyn) => {
                let shape = self.world.shape(self.types.data(to));
                if let Some(principal) = shape.principal
                    && !self.world.dyn_rules(principal)?.is_allowed
                {
                    return Err(MISMATCH);
                }
                if !self.is_plainly_sized(from)
                    && let Some(sized) = self.world.known(Known::Sized)
                {
                    let goal = self.types.make(Kind::Trait, sized.0, &[from]);
                    if !self.types.has(goal, Flags::INFER) && self.prove(goal)? == Answer::No {
                        return Err(MISMATCH);
                    }
                    self.register(Goal::Clause(Clause::Trait(goal)));
                }
                let mut parts = self.types.args(to);
                let types = parts.split_off(shape.args);
                parts.insert(0, from);
                if let Some(principal) = shape.principal {
                    let goal = self.types.make(Kind::Trait, principal.0, &parts);
                    self.register(Goal::Clause(Clause::Trait(goal)));
                    for (&of, ty) in shape.types.iter().zip(types) {
                        let alias = self.object_type(principal, of, from, &parts)?;
                        self.register(Goal::Clause(Clause::Projection(alias, ty)));
                    }
                }
                for of in &shape.autos {
                    let goal = self.types.make(Kind::Trait, of.0, &[from]);
                    self.register(Goal::Clause(Clause::Trait(goal)));
                }
                Ok(())
            }
            (Kind::Adt, Kind::Adt) if self.types.def(from) == self.types.def(to) => {
                let facts = self.world.adt(self.types.def(from));
                let fields = facts.variants.first().and_then(|variant| variant.fields.split_last());
                let (false, Some(_), Some((last, before))) = (facts.is_enum, facts.sized_if, fields) else {
                    return Err(MISMATCH);
                };
                // Only parameters that no other field mentions may change.
                let (mut open, mut fixed) = (Vec::new(), Vec::new());
                self.params_in(last.ty, &mut open);
                before.iter().for_each(|field| self.params_in(field.ty, &mut fixed));
                open.retain(|param| !fixed.contains(param));
                if open.is_empty() {
                    return Err(MISMATCH);
                }
                let (args, others) = (self.types.args(from), self.types.args(to));
                let mut changed = args.clone();
                for param in open {
                    changed[param as usize] = others[param as usize];
                }
                let changed = self.types.make(Kind::Adt, self.types.data(from), &changed);
                self.unify(changed, to)?;
                let (one, two) = (self.instance(last.ty, &args)?, self.instance(last.ty, &others)?);
                self.unsize_target(one, two)
            }
            _ => Err(MISMATCH),
        }
    }

    /// Whether something has asked for a variable to be `Sized`.
    fn is_sized(&self, var: Term) -> bool {
        let sized = self.world.known(Known::Sized);
        self.pending().any(|goal| match goal {
            Goal::Clause(Clause::Trait(of)) => {
                Some(self.types.def(of)) == sized && self.shallow(self.types.arg(of, 0)) == var
            }
            _ => false,
        })
    }

    /// The numbers of the parameters that a type mentions.
    fn params_in(&self, ty: Term, found: &mut Vec<u32>) {
        let view = self.types.view(ty);
        if Kind::of(&view) == Kind::Param {
            found.push(view.data());
        }
        view.args().for_each(|arg| self.params_in(arg, found));
    }

    /// An associated type of `me`, for the trait of a `dyn` type or one of its supertraits.
    pub(crate) fn object_type(&mut self, principal: Def, of: Def, me: Term, principal_args: &[Term]) -> Checks<Term> {
        let world = self.world;
        let parent = world.generics(of).parent.expect("an associated type belongs to a trait");
        if parent == principal {
            return Ok(self.types.make(Kind::Alias, of.0, principal_args));
        }
        for &clause in &world.a_trait(principal).supers {
            if let Clause::Trait(above) = clause
                && self.types.def(above) == parent
            {
                let mut args = principal_args.to_vec();
                args[0] = me;
                let above = self.instance(above, &args)?;
                let args = self.types.args(above);
                return Ok(self.types.make(Kind::Alias, of.0, &args));
            }
        }
        Err(Stop::Unsupported("an associated type of a trait object"))
    }

    /// From one trait object to another one that promises less.
    fn upcast(&mut self, from: Term, to: Term) -> Checks<()> {
        if from == to {
            return Err(MISMATCH);
        }
        let world = self.world;
        let (shape, wanted) = (world.shape(self.types.data(from)), world.shape(self.types.data(to)));
        if let Some(principal) = wanted.principal {
            let Some(mine) = shape.principal else { return Err(MISMATCH) };
            let args = self.principal_args(from, shape.args);
            let goal: Vec<_> = std::iter::once(from).chain(self.types.view(to).args().take(wanted.args)).collect();
            let goal = self.types.make(Kind::Trait, principal.0, &goal);
            if mine == principal {
                let itself = self.types.make(Kind::Trait, mine.0, &args);
                self.unify(itself, goal)?;
            } else {
                let mut above = None;
                for &clause in &world.a_trait(mine).supers {
                    let Clause::Trait(of) = clause else { continue };
                    if self.types.def(of) != principal {
                        continue;
                    }
                    let of = self.instance(of, &args)?;
                    if self.probe(|this| this.unify(of, goal).is_ok())
                        && above.replace(of).is_some_and(|other| other != of)
                    {
                        return Err(Stop::Unknown("which supertrait of a trait object"));
                    }
                }
                self.unify(above.ok_or(MISMATCH)?, goal)?;
            }
            for (n, of) in wanted.types.iter().enumerate() {
                let asked = self.types.arg(to, wanted.args + n);
                let mut given = None;
                for (at, _) in shape.types.iter().enumerate().filter(|(_, given)| *given == of) {
                    let one = self.types.arg(from, shape.args + at);
                    if self.probe(|this| this.unify(one, asked).is_ok()) && given.replace(one).is_some() {
                        return Err(Stop::Unknown("which associated type of a trait object"));
                    }
                }
                self.unify(given.ok_or(MISMATCH)?, asked)?;
            }
        }
        if self.has_autos(shape, wanted) { Ok(()) } else { Err(MISMATCH) }
    }

    /// Whether the first trait object has all auto traits of the second one. Its trait may imply some of them.
    pub(crate) fn has_autos(&self, shape: &DynShape, wanted: &DynShape) -> bool {
        let is_implied = |auto: Def| {
            let is_it = |clause: &Clause| matches!(*clause, Clause::Trait(of) if self.types.def(of) == auto);
            shape.principal.is_some_and(|principal| self.world.a_trait(principal).supers.iter().any(is_it))
        };
        wanted.autos.iter().all(|&auto| shape.autos.contains(&auto) || is_implied(auto))
    }
}
