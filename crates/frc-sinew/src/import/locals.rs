//! Which locals become values, and which need memory in the frame.
//!
//! Ported from `compiler/rustc_codegen_ssa/src/mir/analyze.rs` of `rustc` at 6f5af70d5 (MIT or Apache-2.0).

use frc_export as x;
use frc_export::{Operand, Projection, Rvalue, StatementKind, TerminatorKind, TyId};

use super::flow::Flow;
use super::program::Shape;
use super::{Result, Source};

/// Where a local gets its only value.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Definition {
    Argument,
    /// Statement `at` of a block.
    Statement {
        block: u32,
        at: u32,
    },
    /// The call at the end of this block, for those behind it.
    Call {
        block: u32,
        to: Option<x::Block>,
    },
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Kind {
    /// It has no bytes, and nobody asks where it is.
    Empty,
    Memory,
    /// Neither defined nor used so far.
    Unused,
    /// A value whose definition is on every way to its uses.
    Value(Definition),
}

/// What happens to a place.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Use {
    /// It is copied, moved, or asked for its metadata or discriminant.
    Reads,
    /// It has to be in memory for this.
    Needs,
    Drops,
}

/// Finds out for each local of a body what becomes of it.
pub(super) fn find(s: &Source<'_, '_>, flow: &Flow, kinds: &mut Vec<Kind>) -> Result {
    kinds.clear();
    for n in 0..s.body.locals.len() as u32 {
        let layout = s.p.layout(s.local_ty(x::Local(n)))?;
        kinds.push(if layout.size == 0 && layout.sized { Kind::Empty } else { Kind::Unused });
    }
    let mut finder = Finder { s, flow, kinds };
    if let x::PassMode::Indirect { .. } | x::PassMode::Cast { .. } = s.abi()?.ret.mode {
        finder.kinds[0] = Kind::Memory;
    }
    for local in (1..=s.body.args).map(x::Local) {
        finder.define(local, Definition::Argument)?;
    }
    if let Some(local) = s.body.spread {
        finder.kinds[local.index()] = Kind::Memory;
    }
    for block in &flow.order {
        finder.block(*block)?;
    }
    Ok(())
}

struct Finder<'s, 'f, 'a> {
    s: &'s Source<'f, 'a>,
    flow: &'s Flow,
    kinds: &'s mut Vec<Kind>,
}

impl Finder<'_, '_, '_> {
    fn define(&mut self, local: x::Local, by: Definition) -> Result {
        let shape = self.s.p.shape(self.s.local_ty(local))?;
        let kind = &mut self.kinds[local.index()];
        *kind = match *kind {
            Kind::Unused if shape != Shape::Memory => Kind::Value(by),
            Kind::Unused | Kind::Memory | Kind::Value(_) => Kind::Memory,
            Kind::Empty => Kind::Empty,
        };
        Ok(())
    }

    /// Whether a definition is on every way to statement `at` of a block, and before it.
    fn reaches(&self, by: Definition, block: u32, at: u32) -> bool {
        match by {
            Definition::Argument => true,
            Definition::Statement { block: from, at: earlier } if from == block => earlier < at,
            Definition::Statement { block: from, .. } => self.flow.dominates(from, block),
            Definition::Call { to: None, .. } => false,
            // The value is there on the way from the call to the block behind it. No other way may lead to that block.
            Definition::Call { block: from, to: Some(to) } => {
                from != to.0 && self.flow.dominates(from, to.0) && self.flow.dominates(to.0, block)
            }
        }
    }

    fn local(&mut self, local: x::Local, what: Use, block: u32, at: u32) -> Result {
        let kind = self.kinds[local.index()];
        let fits = match (what, kind) {
            (_, Kind::Memory) => return Ok(()),
            (Use::Reads, Kind::Empty) => true,
            (Use::Reads, Kind::Value(by)) => self.reaches(by, block, at),
            (Use::Reads, Kind::Unused) | (Use::Needs, _) => false,
            // Whoever drops a type that has nothing to drop does not ask where it is.
            (Use::Drops, _) => {
                let end = &self.s.body.blocks[block as usize].end.kind;
                matches!(end, TerminatorKind::Drop { link, .. } if *self.s.link(*link) == x::Link::NoDrop)
            }
        };
        if !fits {
            self.kinds[local.index()] = Kind::Memory;
        }
        Ok(())
    }

    fn place(&mut self, place: &x::Place, what: Use, block: u32, at: u32) -> Result {
        for step in &place.projection {
            if let Projection::Index { local } = step {
                self.local(*local, Use::Reads, block, at)?;
            }
        }
        match place.projection.first() {
            None => self.local(place.local, what, block, at),
            _ if self.kinds[place.local.index()] == Kind::Memory => Ok(()),
            // Only the address is read. What it leads to is in memory anyway.
            Some(Projection::Deref) => self.local(place.local, Use::Reads, block, at),
            _ if what == Use::Reads && self.is_part_of_a_value(place)? => self.local(place.local, what, block, at),
            _ => self.local(place.local, Use::Needs, block, at),
        }
    }

    /// Whether a place can be taken out of a value.
    fn is_part_of_a_value(&self, place: &x::Place) -> Result<bool> {
        let mut ty: TyId = self.s.local_ty(place.local);
        for step in &place.projection {
            match step {
                Projection::Field { .. } => {}
                Projection::Downcast { variant } => match self.s.p.layout(ty)?.variants {
                    x::Variants::One { index } if index == *variant => {}
                    _ => return Ok(false),
                },
                _ => return Ok(false),
            }
            ty = self.s.step(ty, step)?;
        }
        Ok(true)
    }

    fn operand(&mut self, operand: &Operand, block: u32, at: u32) -> Result {
        match operand {
            Operand::Copy { place } | Operand::Move { place } => self.place(place, Use::Reads, block, at),
            Operand::Const { .. } | Operand::Check { .. } => Ok(()),
        }
    }

    fn block(&mut self, block: u32) -> Result {
        let data = &self.s.body.blocks[block as usize];
        for (statement, at) in data.statements.iter().zip(0..) {
            match &statement.kind {
                StatementKind::Assign { to, value } => {
                    match self.s.local(to) {
                        Some(local) => self.define(local, Definition::Statement { block, at })?,
                        None => self.place(to, Use::Needs, block, at)?,
                    }
                    self.rvalue(value, block, at)?;
                }
                StatementKind::SetDiscriminant { place, .. } => self.place(place, Use::Needs, block, at)?,
                StatementKind::Assume { value } => self.operand(value, block, at)?,
                StatementKind::CopyNonOverlapping { from, to, count } => {
                    for operand in [from, to, count] {
                        self.operand(operand, block, at)?;
                    }
                }
                StatementKind::FakeRead { .. }
                | StatementKind::StorageLive { .. }
                | StatementKind::StorageDead { .. }
                | StatementKind::StorageAlloc { .. }
                | StatementKind::Mention { .. }
                | StatementKind::Ascribe { .. }
                | StatementKind::Coverage
                | StatementKind::ConstEvalCounter
                | StatementKind::Nop
                | StatementKind::DropHint { .. } => {}
            }
        }
        self.end(&data.end.kind, block, data.statements.len() as u32)
    }

    fn rvalue(&mut self, value: &Rvalue, block: u32, at: u32) -> Result {
        match value {
            Rvalue::Use { value }
            | Rvalue::UseWithoutRetag { value }
            | Rvalue::Repeat { value, .. }
            | Rvalue::Cast { value, .. }
            | Rvalue::WrapBinder { value, .. }
            | Rvalue::Unary { a: value, .. } => self.operand(value, block, at),
            Rvalue::Binary { a, b, .. } => {
                self.operand(a, block, at)?;
                self.operand(b, block, at)
            }
            Rvalue::Aggregate { fields, .. } => fields.iter().try_for_each(|field| self.operand(field, block, at)),
            Rvalue::Discriminant { place }
            | Rvalue::CopyForDeref { place }
            | Rvalue::Reborrow { place, .. }
            | Rvalue::RawPtr { for_metadata: true, place, .. } => self.place(place, Use::Reads, block, at),
            Rvalue::Ref { place, .. } | Rvalue::RawPtr { place, .. } => self.place(place, Use::Needs, block, at),
            Rvalue::ThreadLocal { .. } => Ok(()),
        }
    }

    fn end(&mut self, end: &TerminatorKind, block: u32, at: u32) -> Result {
        match end {
            TerminatorKind::Switch { on, .. } => self.operand(on, block, at),
            // It hands the result on.
            TerminatorKind::Return => self.local(x::Local(0), Use::Reads, block, at),
            TerminatorKind::Drop { place, .. } => self.place(place, Use::Drops, block, at),
            TerminatorKind::Call { func, args, result, to, .. } => {
                self.operand(func, block, at)?;
                args.iter().try_for_each(|arg| self.operand(arg, block, at))?;
                match self.s.local(result) {
                    Some(local) => self.define(local, Definition::Call { block, to: *to }),
                    None => self.place(result, Use::Needs, block, at),
                }
            }
            TerminatorKind::TailCall { func, args, .. } => {
                self.operand(func, block, at)?;
                args.iter().try_for_each(|arg| self.operand(arg, block, at))
            }
            TerminatorKind::Assert { cond, why, .. } => {
                self.operand(cond, block, at)?;
                operands(why).into_iter().flatten().try_for_each(|operand| self.operand(operand, block, at))
            }
            TerminatorKind::Asm { operands, .. } => operands.iter().try_for_each(|operand| match operand {
                x::AsmOperand::In { value, .. } => self.operand(value, block, at),
                x::AsmOperand::Out { place, .. } => {
                    place.iter().try_for_each(|place| self.place(place, Use::Needs, block, at))
                }
                x::AsmOperand::InOut { value, place, .. } => {
                    self.operand(value, block, at)?;
                    place.iter().try_for_each(|place| self.place(place, Use::Needs, block, at))
                }
                x::AsmOperand::Const { .. }
                | x::AsmOperand::Fn { .. }
                | x::AsmOperand::Static { .. }
                | x::AsmOperand::Label { .. } => Ok(()),
            }),
            TerminatorKind::Yield { value, argument, .. } => {
                self.operand(value, block, at)?;
                self.place(argument, Use::Needs, block, at)
            }
            TerminatorKind::Goto { .. }
            | TerminatorKind::UnwindResume
            | TerminatorKind::UnwindTerminate { .. }
            | TerminatorKind::Unreachable
            | TerminatorKind::CoroutineDrop
            | TerminatorKind::FalseEdge { .. }
            | TerminatorKind::FalseUnwind { .. } => Ok(()),
        }
    }
}

/// What an assertion hands to its panic function, in the order in which that wants it.
pub(super) fn operands(why: &x::Assertion) -> [Option<&Operand>; 2] {
    match why {
        x::Assertion::Bounds { len, index } => [Some(index), Some(len)],
        x::Assertion::Misaligned { required, found } => [Some(required), Some(found)],
        x::Assertion::InvalidEnum { value } => [Some(value), None],
        // Their operands only stand in messages of the compiler.
        x::Assertion::Overflow { .. }
        | x::Assertion::NegOverflow { .. }
        | x::Assertion::DivisionByZero { .. }
        | x::Assertion::RemainderByZero { .. }
        | x::Assertion::ResumedAfterReturn { .. }
        | x::Assertion::ResumedAfterPanic { .. }
        | x::Assertion::ResumedAfterDrop { .. }
        | x::Assertion::NullDereference
        | x::Assertion::NullReference => [None, None],
    }
}
