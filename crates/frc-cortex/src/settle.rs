//! What is checked at the end of a body, when its types are known: casts, sizes, and whether types are well formed.
//!
//! The rules follow `rustc_hir_typeck/src/cast.rs`, `rustc_hir_typeck/src/gather_locals.rs`,
//! `rustc_hir_typeck/src/expr.rs` and `rustc_hir_typeck/src/fn_ctxt/checks.rs` at 6f5af70d5 (MIT or Apache-2.0).

use frc_base::{Flags, Term};

use crate::check::Checker;
use crate::facts::{Known, Loader};
use crate::infer::{Checks, Stop};
use crate::solve::Answer;
use crate::tree::ExprId;
use crate::types::Kind;

const NO_CAST: Stop = Stop::Mismatch("no such cast");

/// What has to be true of a type that may not be known yet.
#[derive(Clone, Copy)]
pub(crate) enum Need {
    WellFormed(Term),
    Sized(Term),
    /// It is not one of the numbers without a sign.
    Signed(Term),
}

/// What a cast is about: the types that can be cast, as far as the rules tell them apart.
#[derive(Clone, Copy)]
enum Class {
    /// An integer.
    Int,
    Float,
    Bool,
    Char,
    /// An enum without fields.
    Enum,
    Function,
    /// To this type.
    Pointer(Term),
}

/// What a pointer has besides the address.
enum Tail {
    Nothing,
    Length,
    /// The table of this `dyn` type.
    Table(Term),
    /// Whatever this type turns out to need.
    Of(Term),
}

impl<L: Loader> Checker<'_, '_, L> {
    pub(crate) fn need(&mut self, need: Need) {
        self.needs.push((self.at, need));
    }

    /// The type of a place or value has to have a size.
    pub(crate) fn need_size(&mut self, ty: Term) {
        let ty = self.infer.shallow(ty);
        if !self.infer.is_plainly_sized(ty) {
            self.need(Need::Sized(ty));
        }
    }

    /// A type as it is written, which has to be well formed.
    pub(crate) fn written(&mut self, ty: Term) -> Checks<Term> {
        let ty = self.infer.written(ty)?;
        let view = self.infer.types.view(ty);
        if !view.is_empty() || Kind::of(&view) == Kind::Dyn {
            self.need_well(ty);
        }
        Ok(ty)
    }

    /// A type has to be well formed.
    pub(crate) fn need_well(&mut self, ty: Term) {
        if !self.infer.fine.iter().any(|fine| fine.contains(&ty)) {
            self.need(Need::WellFormed(ty));
        }
    }

    /// The value of `[value; 2]` is copied. This may tell its type, so it comes before anything is guessed.
    pub(crate) fn settle_repeats(&mut self) -> Checks<()> {
        for (expr, ty, count) in std::mem::take(&mut self.repeats) {
            self.at = expr;
            let count = self.infer.known(count)?;
            if self.infer.types.kind(count) == Kind::Var {
                return Err(Stop::Unknown("how often a value is repeated"));
            }
            if !matches!(self.infer.types.known_length(count), Some(0 | 1)) {
                let ty = self.infer.resolve(ty);
                self.infer.hold_known(Known::Copy, ty)?;
            }
        }
        Ok(())
    }

    /// Checks what was put off until now.
    pub(crate) fn settle(&mut self) -> Checks<()> {
        for (expr, from, to) in std::mem::take(&mut self.casts) {
            self.at = expr;
            self.cast(expr, from, to)?;
        }
        self.infer.select()?;
        if self.infer.pending().next().is_some() {
            return Err(Stop::Unknown("goals stay open"));
        }
        for (expr, need) in std::mem::take(&mut self.needs) {
            self.at = expr;
            match need {
                Need::WellFormed(ty) => {
                    let ty = self.infer.resolve(ty);
                    if self.infer.types.has(ty, Flags::INFER) {
                        return Err(Stop::Unknown("a written type stays open"));
                    }
                    self.infer.well(ty)?;
                }
                Need::Sized(ty) => {
                    let ty = self.infer.resolve(ty);
                    self.infer.sized(ty)?;
                }
                Need::Signed(ty) => {
                    if self.infer.kind(ty) == Kind::Uint {
                        return Err(Stop::Mismatch("a number without a sign"));
                    }
                }
            }
        }
        Ok(())
    }

    fn cast(&mut self, expr: ExprId, from: Term, to: Term) -> Checks<()> {
        // A cast does not decide either type: `text.parse().unwrap() as u8` leaves open what is parsed.
        let (from, to) = (self.infer.demand(from)?, self.infer.demand(to)?);
        // Many casts are coercions, and only those change the type of the operand.
        if self.coerce(expr, from, to).is_ok() {
            return Ok(());
        }
        let target = self.class(to).ok_or(NO_CAST)?;
        let source = match self.infer.types.kind(from) {
            Kind::FnDef => {
                let pointer = self.infer.as_pointer(from)?;
                self.coerce(expr, from, pointer)?;
                Class::Function
            }
            Kind::Ref => {
                // A reference to an array may become a pointer to its first element.
                let array = self.infer.known(self.infer.types.arg(from, 0))?;
                let is_mutable = self.infer.types.data(from);
                let Class::Pointer(element) = target else { return Err(NO_CAST) };
                if self.infer.types.kind(array) != Kind::Array || is_mutable < self.infer.types.data(to) {
                    return Err(NO_CAST);
                }
                let pointer = self.infer.types.make(Kind::Ptr, is_mutable, &[array]);
                self.coerce(expr, from, pointer)?;
                return self.infer.unify(self.infer.types.arg(array, 0), element);
            }
            _ => self.class(from).ok_or(NO_CAST)?,
        };
        let is_byte = self.infer.types.kind(from) == Kind::Uint && self.infer.types.data(from) == 1;
        let is_possible = match (source, target) {
            (_, Class::Enum | Class::Function | Class::Bool) => false,
            (_, Class::Char) => is_byte,
            (Class::Int | Class::Float, Class::Int | Class::Float) => true,
            (Class::Bool | Class::Char | Class::Enum | Class::Function, Class::Int) => true,
            (Class::Pointer(one), Class::Pointer(two)) => self.may_point(one, two)?,
            (Class::Pointer(thin), Class::Int) | (Class::Int | Class::Function, Class::Pointer(thin)) => {
                matches!(self.tail(thin)?, Tail::Nothing)
            }
            _ => false,
        };
        if is_possible { Ok(()) } else { Err(NO_CAST) }
    }

    fn class(&self, ty: Term) -> Option<Class> {
        let types = &self.infer.types;
        Some(match types.kind(ty) {
            Kind::Int | Kind::Uint | Kind::IntVar => Class::Int,
            Kind::Float | Kind::FloatVar => Class::Float,
            Kind::Bool => Class::Bool,
            Kind::Char => Class::Char,
            Kind::Adt if self.infer.world.adt(types.def(ty)).is_number => Class::Enum,
            Kind::FnPtr => Class::Function,
            Kind::Ptr => Class::Pointer(types.arg(ty, 0)),
            _ => return None,
        })
    }

    /// Whether a pointer to the first type can be cast to one to the second.
    fn may_point(&mut self, from: Term, to: Term) -> Checks<bool> {
        let to = self.tail(to)?;
        if let Tail::Nothing = to {
            return Ok(true);
        }
        Ok(match (self.tail(from)?, to) {
            (Tail::Length, Tail::Length) => true,
            (Tail::Of(one), Tail::Of(two)) => one == two,
            (Tail::Table(one), Tail::Table(two)) => self.have_same_table(one, two),
            _ => false,
        })
    }

    /// Whether both `dyn` types have the same trait, and the second one adds no auto trait.
    fn have_same_table(&mut self, from: Term, to: Term) -> bool {
        let (world, types) = (self.infer.world, &self.infer.types);
        let (one, two) = (world.shape(types.data(from)), world.shape(types.data(to)));
        if one.principal.is_none() && two.principal.is_none() {
            return true;
        }
        if one.principal != two.principal || one.types != two.types || !self.infer.has_autos(one, two) {
            return false;
        }
        let pairs: Vec<_> = types.args(from).into_iter().zip(types.args(to)).collect();
        pairs.into_iter().all(|(one, two)| self.infer.unify(one, two).is_ok())
    }

    fn tail(&mut self, ty: Term) -> Checks<Tail> {
        let mut ty = self.infer.demand(ty)?;
        loop {
            ty = self.infer.resolve(ty);
            if self.infer.is_plainly_sized(ty) {
                return Ok(Tail::Nothing);
            }
            let sized = self.infer.world.known(Known::Sized).ok_or(Stop::Unsupported("no Sized"))?;
            let goal = self.infer.types.make(Kind::Trait, sized.0, &[ty]);
            if self.infer.prove(goal)? == Answer::Yes {
                return Ok(Tail::Nothing);
            }
            ty = match self.infer.types.kind(ty) {
                Kind::Slice | Kind::Str => return Ok(Tail::Length),
                Kind::Dyn => return Ok(Tail::Table(ty)),
                // They have no size, but nobody says how large they are.
                Kind::Foreign => return Ok(Tail::Nothing),
                Kind::Adt => {
                    let facts = self.infer.world.adt(self.infer.types.def(ty));
                    let last = facts.variants.first().and_then(|variant| variant.fields.last());
                    let last = last.ok_or(Stop::Unsupported("a pointer to a type without a size"))?;
                    let args = self.infer.types.args(ty);
                    self.infer.instance(last.ty, &args)?
                }
                Kind::Tuple => *self.infer.types.args(ty).last().expect("`()` has a size"),
                _ => return Ok(Tail::Of(ty)),
            };
        }
    }
}
