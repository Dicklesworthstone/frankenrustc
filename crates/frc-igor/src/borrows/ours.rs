//! Gives a body that Custody has built the numbers that the borrow checker's facts have.
//!
//! The builder and the borrow checker use the same form of a body, but each numbers types and constants on its own, and the
//! builder asks nobody what a type demands from regions. So this goes through a body once, translates the numbers, and
//! has a fact made for everything that needs one. [`super::Converter`] does the same for a body of rustc.

use frc_custody::body::{
    self, Action, Ascription, Body, Constant, Operand, Operands, Place, Step, Value, Variable, Written,
};
use frc_custody::build::graph::Built;
use rustc_abi::{FieldIdx, VariantIdx};
use rustc_data_structures::fx::FxHashMap;
use rustc_hir::def_id::{DefIndex, LocalDefId};
use rustc_middle::mir::PlaceTy;
use rustc_middle::ty::{self, Ty};

use super::{captures, named, says_more};
use crate::bodies::table::{self, Table};
use crate::plans::{Named, Result, Root};

/// Fills in everything but the signature.
pub fn convert<'tcx>(
    root: &mut Root<'_, 'tcx>,
    table: &Table<'tcx>,
    numbers: &FxHashMap<LocalDefId, u32>,
    def: LocalDefId,
    built: &Built,
    out: &mut Body,
) -> Result<()> {
    let promoted = &built.promoted;
    for &n in &built.written {
        let (written, ty) = table.written_of(n);
        out.written.push(Written { ty: root.ty(*ty)?, plan: root.written(*ty, written)? });
    }
    let mut converter = Converter { root, table, numbers, promoted, from: &built.body, written: &built.written };
    converter.body(out)?;
    for one in promoted {
        let mut body = Body::default();
        converter.from = &one.body;
        converter.body(&mut body)?;
        out.promoted.push(body);
    }
    out.captures = captures(root.tcx, def);
    Ok(())
}

struct Converter<'a, 'p, 'tcx> {
    root: &'a mut Root<'p, 'tcx>,
    table: &'a Table<'tcx>,
    /// The bodies of closures, in the order in which they are checked.
    numbers: &'a FxHashMap<LocalDefId, u32>,
    promoted: &'a [Built],
    from: &'a Body,
    /// See [`Built::written`].
    written: &'a [u32],
}

impl<'tcx> Converter<'_, '_, 'tcx> {
    fn body(&mut self, out: &mut Body) -> Result<()> {
        let from = self.from;
        out.arguments = from.arguments;
        for &Variable { ty, is_mutable, is_thread_local } in &from.locals {
            out.locals.push(Variable { ty: self.ty(ty)?, is_mutable, is_thread_local });
        }
        for &Ascription { place, variance, written, first, len } in &from.ascriptions {
            let place = self.place(out, place)?.0;
            let mut ty = PlaceTy::from_ty(self.written(written).1);
            let start = out.steps.len() as u32;
            for &step in &from.steps[first as usize..][..len as usize] {
                let step = self.step(step, &mut ty)?;
                out.steps.push(step);
            }
            out.ascriptions.push(Ascription { place, variance, written, first: start, len });
        }
        out.declared = from.declared;
        for &action in &from.actions {
            let action = self.action(out, action)?;
            out.actions.push(action);
        }
        out.blocks.clone_from(&from.blocks);
        out.successors.clone_from(&from.successors);
        Ok(())
    }

    fn ty(&mut self, ty: body::Ty) -> Result<body::Ty> {
        self.root.ty(self.table.type_of(ty))
    }

    /// The type that the program wrote, and the one that rustc has found out for it.
    fn written(&self, written: u32) -> &(ty::CanonicalUserType<'tcx>, Ty<'tcx>) {
        self.table.written_of(self.written[written as usize])
    }

    /// The type is the one that the step starts from, and becomes the one that it leads to.
    fn step(&mut self, step: Step, ty: &mut PlaceTy<'tcx>) -> Result<Step> {
        let of = *ty;
        let inside =
            |ty: Option<Ty<'tcx>>| ty.map(PlaceTy::from_ty).ok_or("a step into something that has no such part");
        Ok(match step {
            Step::Deref => {
                *ty = inside(of.ty.builtin_deref(true))?;
                step
            }
            Step::Field(field, wanted) => {
                let number = self.root.field(of.ty, of.variant_index, FieldIdx::from_u32(field))?;
                *ty = PlaceTy::from_ty(self.table.type_of(wanted));
                if number != self.root.ty(ty.ty)? {
                    return Err("a field with another type than in the body".into());
                }
                Step::Field(field, number)
            }
            Step::Variant(variant) => {
                ty.variant_index = Some(VariantIdx::from_u32(variant));
                step
            }
            Step::Index(_) | Step::Element { .. } => {
                *ty = inside(of.ty.builtin_index())?;
                step
            }
            Step::Elements { from, to, from_end, ty: all } => {
                *ty = PlaceTy::from_ty(self.table.type_of(all));
                Step::Elements { from, to, from_end, ty: self.root.ty(ty.ty)? }
            }
        })
    }

    fn place(&mut self, out: &mut Body, place: Place) -> Result<(Place, Ty<'tcx>)> {
        let from = self.from;
        let mut ty = PlaceTy::from_ty(self.table.type_of(from.locals[place.local.0 as usize].ty));
        let first = out.steps.len() as u32;
        for &step in from.path(place) {
            let step = self.step(step, &mut ty)?;
            out.steps.push(step);
        }
        Ok((Place { local: place.local, first, len: place.len }, ty.ty))
    }

    /// The constant, and the type that the program wrote for it, if that says more than its own type.
    fn constant(&mut self, constant: Constant, written: Option<u32>) -> (ty::Ty<'tcx>, Option<u32>) {
        let written = written.filter(|&n| says_more(&self.written(n).0));
        (self.table.constant_of(constant).ty(), written)
    }

    fn operand(&mut self, out: &mut Body, operand: Operand) -> Result<(Operand, Ty<'tcx>)> {
        Ok(match operand {
            Operand::Copy(place) => {
                let (place, ty) = self.place(out, place)?;
                self.root.copied(ty)?;
                (Operand::Copy(place), ty)
            }
            Operand::Move(place) => {
                let (place, ty) = self.place(out, place)?;
                (Operand::Move(place), ty)
            }
            Operand::Constant(constant, written) => {
                let (ty, written) = self.constant(constant, written);
                let named = named(self.root.tcx, self.table.constant_of(constant))?;
                (Operand::Constant(self.root.constant(named)?, written), ty)
            }
            Operand::Promoted(n) => (operand, self.table.type_of(self.promoted[n as usize].body.locals[0].ty)),
        })
    }

    fn operands(&mut self, out: &mut Body, operands: Operands) -> Result<Operands> {
        let from = self.from;
        let first = out.operands.len() as u32;
        for &operand in from.operands(operands) {
            let operand = self.operand(out, operand)?.0;
            out.operands.push(operand);
        }
        Ok((first, operands.1))
    }

    fn action(&mut self, out: &mut Body, action: Action) -> Result<Action> {
        Ok(match action {
            Action::Assign(to, value) => {
                let (to, ty) = self.place(out, to)?;
                Action::Assign(to, self.value(out, value, ty)?)
            }
            Action::Look(place) => Action::Look(self.place(out, place)?.0),
            Action::Mention(place) => Action::Mention(self.place(out, place)?.0),
            Action::Consume(operand) => Action::Consume(self.operand(out, operand)?.0),
            Action::Switch(operand) => Action::Switch(self.operand(out, operand)?.0),
            Action::Drop { place, is_replaced, has_way_out } => {
                let (to, ty) = self.place(out, place)?;
                if place.len == 0 {
                    self.root.dropped(ty)?;
                }
                Action::Drop { place: to, is_replaced, has_way_out }
            }
            Action::Call { callee, arguments, destination, returns } => {
                let named = match callee {
                    Operand::Constant(constant, written) => {
                        let (ty, written) = self.constant(constant, written);
                        Some(ty).filter(|ty| matches!(ty.kind(), ty::FnDef(..)) && written.is_none())
                    }
                    _ => None,
                };
                let (callee, ty) = match named {
                    Some(ty) => (Operand::Constant(self.root.constant(Named::Called(ty))?, None), ty),
                    None => self.operand(out, callee)?,
                };
                self.root.call(ty, named.is_none())?;
                let arguments = self.operands(out, arguments)?;
                Action::Call { callee, arguments, destination: self.place(out, destination)?.0, returns }
            }
            Action::Assert(operands) => Action::Assert(self.operands(out, operands)?),
            Action::Yield { value, given } => {
                let value = self.operand(out, value)?.0;
                Action::Yield { value, given: self.place(out, given)?.0 }
            }
            Action::StorageLive(_)
            | Action::StorageDead(_)
            | Action::Ascribe(_)
            | Action::Nothing
            | Action::Return
            | Action::Resume
            | Action::Dropped => action,
        })
    }

    /// The type is the one of the place that gets the value.
    fn value(&mut self, out: &mut Body, value: Value, to: Ty<'tcx>) -> Result<Value> {
        Ok(match value {
            Value::Use(operand) => Value::Use(self.operand(out, operand)?.0),
            Value::Repeat { operand, has_copies } => {
                let (operand, ty) = self.operand(out, operand)?;
                if has_copies && matches!(operand, Operand::Move(_)) {
                    self.root.copied(ty)?;
                }
                self.root.built(to)?;
                Value::Repeat { operand, has_copies }
            }
            Value::Ref(borrow, place) => Value::Ref(borrow, self.place(out, place)?.0),
            Value::Raw(is_mutable, place) => Value::Raw(is_mutable, self.place(out, place)?.0),
            Value::Length(place) => Value::Length(self.place(out, place)?.0),
            Value::Cast(kind, operand, ty) => {
                let (operand, from) = self.operand(out, operand)?;
                let ty = self.table.type_of(ty);
                let kind = self.root.cast(table::kind(kind), from, ty)?;
                Value::Cast(kind, operand, self.root.ty(ty)?)
            }
            Value::Compute(operands) => Value::Compute(self.operands(out, operands)?),
            Value::Discriminant(place) => Value::Discriminant(self.place(out, place)?.0),
            Value::Aggregate { variant, field, operands, written } => {
                if to.is_adt() {
                    self.root.built(to)?;
                }
                if !to.is_array() {
                    let of = to.is_enum().then(|| VariantIdx::from_u32(variant));
                    self.fields(to, of, field, operands)?;
                }
                let operands = self.operands(out, operands)?;
                Value::Aggregate { variant, field, operands, written }
            }
            Value::Closure { body, operands } => {
                self.fields(to, None, None, operands)?;
                let def = LocalDefId { local_def_index: DefIndex::from_u32(body) };
                Value::Closure { body: self.numbers[&def], operands: self.operands(out, operands)? }
            }
            Value::ThreadLocal => value,
        })
    }

    /// Has a fact made about each field that gets a value.
    fn fields(&mut self, of: Ty<'tcx>, variant: Option<VariantIdx>, only: Option<u32>, values: Operands) -> Result<()> {
        for n in 0..values.1 {
            self.root.field(of, variant, FieldIdx::from_u32(only.unwrap_or(n)))?;
        }
        Ok(())
    }
}

/// The types of the result and the arguments.
pub fn types<'tcx>(table: &Table<'tcx>, body: &Body) -> Vec<Ty<'tcx>> {
    body.locals[..=body.arguments as usize].iter().map(|variable| table.type_of(variable.ty)).collect()
}
