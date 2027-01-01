//! What the places, operands and constants of an instance are.
//!
//! Each place is followed from the type of its local, step by step, and every field is looked up in the layout of the type
//! before it. So what code reads and writes is known to exist, and how large it is.

use std::cell::Cell;

use crate::check::{Beside, Checked, Checker, Rule, need};
use crate::*;

/// One instance with its body.
pub(crate) struct Here<'c, 't, 'a> {
    pub c: &'c Checker<'t, 'a>,
    pub body: &'c Body,
    pub filled: &'c Filled,
    /// Whether anything leads to the block that is looked at.
    pub runs: Cell<bool>,
    /// How many places were followed.
    pub found: Cell<usize>,
}

impl<'t> Here<'_, 't, '_> {
    pub fn slot(&self, slot: TySlot) -> TyId {
        self.filled.types[slot.index()]
    }

    pub fn local(&self, local: Local) -> TyId {
        self.slot(self.body.locals[local.index()].ty)
    }

    pub fn link(&self, slot: LinkSlot) -> &Link {
        &self.filled.links[slot.index()]
    }

    /// The layout of what code touches.
    pub fn layout(&self, ty: TyId) -> Checked<&'t Layout> {
        self.c.layout(ty).map_err(|why| (Rule::Place, why))
    }

    /// The type of the elements of an array or a slice, and how many there are. Nothing is known about those of a slice.
    fn elements(&self, ty: TyId) -> Checked<(TyId, Option<u64>)> {
        let layout = self.layout(ty)?;
        match &layout.shape {
            Shape::Array { of, count, .. } => Ok((*of, layout.sized.then_some(*count))),
            _ => Err((Rule::Place, format!("{} has no elements", self.c.name(ty)))),
        }
    }

    /// The types of the fields that have an offset, in one variant or outside of all. Nothing for a variant that no
    /// value can have.
    pub fn fields(&self, ty: TyId, variant: Option<u32>) -> Checked<Option<Vec<TyId>>> {
        let layout = self.layout(ty)?;
        let placed = |fields: &[Placed]| Some(fields.iter().map(|field| field.ty).collect());
        let (is_enum, count) = match self.c.ty(ty) {
            Type::Adt { def, .. } => {
                let adt = self.c.t.adt(*def);
                (adt.is_some_and(|adt| adt.kind == AdtKind::Enum), adt.map(|adt| adt.variants.len()))
            }
            _ => (false, None),
        };
        let is_made_of_fields = matches!(
            self.c.ty(ty),
            Type::Adt { .. }
                | Type::Tuple { .. }
                | Type::Closure { .. }
                | Type::Coroutine { .. }
                | Type::CoroutineClosure { .. }
        );
        need!(Place, is_made_of_fields, "{} has no fields", self.c.name(ty));
        match (variant, &layout.variants) {
            (Some(at), variants) => {
                let count = match variants {
                    Variants::Many { all, .. } => all.len(),
                    _ => count.unwrap_or(0),
                };
                need!(Place, (at as usize) < count, "{} has no variant {at}", self.c.name(ty));
                match variants {
                    Variants::Many { all, .. } => return Ok(placed(&all[at as usize].fields)),
                    Variants::One { index } if *index == at => {}
                    Variants::None | Variants::One { .. } => return Ok(None),
                }
            }
            (None, _) => need!(Place, !is_enum, "a field of {}, but of no variant", self.c.name(ty)),
        }
        match &layout.shape {
            Shape::Struct { fields } => Ok(placed(fields)),
            Shape::Union { fields } => Ok(Some(fields.clone())),
            _ => Err((Rule::Place, format!("{} has no fields", self.c.name(ty)))),
        }
    }

    /// The type of a place, if every step on the way to it has a layout.
    pub fn place(&self, place: &Place) -> Checked<TyId> {
        self.found.set(self.found.get() + 1);
        let mut ty = self.local(place.local);
        let mut variant = None;
        for step in &place.projection {
            let within = variant.take();
            ty = match step {
                Projection::Deref => match self.c.t.pointee(ty) {
                    Some(to) => to,
                    None => return Err((Rule::Place, format!("{} is no pointer", self.c.name(ty)))),
                },
                Projection::Field { index, ty: declared } => {
                    let declared = self.slot(*declared);
                    if let Some(fields) = self.fields(ty, within)? {
                        let name = || self.c.name(ty);
                        match fields.get(*index as usize) {
                            Some(found) if self.c.same(*found, declared) => {}
                            Some(found) => {
                                let (found, declared) = (self.c.name(*found), self.c.name(declared));
                                let why = format!("field {index} of {} is {found}, not {declared}", name());
                                return Err((Rule::Place, why));
                            }
                            None => {
                                let why = format!("{} has {} fields, but no number {index}", name(), fields.len());
                                return Err((Rule::Place, why));
                            }
                        }
                    }
                    declared
                }
                Projection::Index { local } => {
                    let index = self.local(*local);
                    let fits = *self.c.ty(index) == Type::Usize;
                    need!(Place, fits, "{} is the number of an element", self.c.name(index));
                    self.elements(ty)?.0
                }
                Projection::ConstantIndex { offset, min_length, from_end } => {
                    let (of, count) = self.elements(ty)?;
                    let fits = match from_end {
                        true => (1..=*min_length).contains(offset),
                        false => offset < min_length,
                    };
                    // Behind a bounds check that always fails `rustc` leaves the access, with a length to match.
                    let fits = fits && (!self.runs.get() || count.is_none_or(|count| *min_length <= count));
                    need!(Place, fits, "{step:?} of {}", self.c.name(ty));
                    of
                }
                Projection::Subslice { from, to, from_end, ty: declared } => {
                    let declared = self.slot(*declared);
                    let ((of, count), (part_of, part)) = (self.elements(ty)?, self.elements(declared)?);
                    // The length of a slice is not known here, and its part is a slice as well.
                    let fits = match count {
                        Some(count) => !from_end && *to <= count && to.checked_sub(*from) == part && part.is_some(),
                        None => *from_end && part.is_none(),
                    };
                    let name = |ty| self.c.name(ty);
                    need!(Place, self.c.same(of, part_of) && fits, "{step:?} of {} is no {}", name(ty), name(declared));
                    declared
                }
                Projection::Downcast { variant: to } => {
                    let has_variants = matches!(self.c.ty(ty), Type::Adt { .. } | Type::Coroutine { .. });
                    need!(Place, has_variants, "{} has no variants", self.c.name(ty));
                    variant = Some(*to);
                    ty
                }
                Projection::UnwrapBinder { ty: declared } => {
                    let (from, to) = (self.c.ty(ty), self.slot(*declared));
                    let fits = matches!(from, Type::Binder { of } if self.c.same(*of, to));
                    need!(Place, fits, "{} holds no {}", self.c.name(ty), self.c.name(to));
                    to
                }
                Projection::OpaqueCast { .. }
                | Projection::PhantomDeref
                | Projection::MaybeDangling
                | Projection::View { .. } => {
                    return Err((Rule::Construct, format!("{step:?} has no meaning in a final body")));
                }
            };
        }
        need!(Place, variant.is_none(), "a variant of {}, but no field of it", self.c.name(ty));
        self.layout(ty)?;
        Ok(ty)
    }

    /// The type of a constant that code uses, if it is a value.
    pub fn constant(&self, slot: ConstSlot) -> Checked<TyId> {
        let id = self.filled.consts[slot.index()];
        let Some(ty) = self.c.t.consts[id.index()].ty else {
            return Err((Rule::Constant, format!("{id:?} has no type")));
        };
        self.layout(ty)?;
        need!(Constant, self.c.values[id.index()], "{id:?} is no value of {}", self.c.name(ty));
        Ok(ty)
    }

    pub fn operand(&self, operand: &Operand) -> Checked<TyId> {
        match operand {
            Operand::Copy { place } | Operand::Move { place } => {
                let ty = self.place(place)?;
                Ok(ty)
            }
            Operand::Const { value } => self.constant(*value),
            Operand::Check { .. } => match self.c.bool_ {
                Some(ty) => Ok(ty),
                None => Err((Rule::Operation, "a check in a crate without the type of its result".to_string())),
            },
        }
    }

    /// The number of an operand that does not depend on what the program does.
    pub fn known(&self, operand: &Operand) -> Option<u128> {
        match operand {
            Operand::Const { value } => match self.c.t.consts[self.filled.consts[value.index()].index()].value {
                ConstValue::Bits { bits, .. } => Some(bits),
                _ => None,
            },
            Operand::Check { which } => Some(match which {
                RuntimeCheck::UndefinedBehaviour => self.c.t.meta.debug_assertions.into(),
                RuntimeCheck::Overflow => self.c.t.meta.overflow_checks.into(),
                RuntimeCheck::Contracts => 0,
            }),
            _ => None,
        }
    }

    /// What a raw pointer or reference leads to, and what it carries beside the address.
    pub fn behind(&self, pointer: TyId) -> Checked<(TyId, Beside)> {
        let Some(to) = self.c.t.pointee(pointer) else {
            return Err((Rule::Operation, format!("{} is no pointer", self.c.name(pointer))));
        };
        match self.c.halves(self.layout(pointer)?) {
            Some(beside) => Ok((to, beside)),
            None => Err((Rule::Place, format!("nobody knows what {} consists of", self.c.name(pointer)))),
        }
    }
}
