//! Operations on vectors for which every x86-64 has an instruction. [`by_lane`](frc_sinew::by_lane) has made all others
//! of operations on single lanes before.
//!
//! A vector lies in pieces of 16 bytes, and what is left of it in smaller ones. What a register holds above a piece means
//! nothing. No lane lies in two pieces.

use super::floats::bits_of;
use super::*;
use crate::sinew::plan::is_like;

type Both = fn(&mut Code, Xmm, Xmm) -> std::result::Result<(), Refused>;

/// For lanes of 1, 2, 4 and 8 bytes.
const ADD: [Both; 4] = [isa::paddb_x_x, isa::paddw_x_x, isa::paddd_x_x, isa::paddq_x_x];
const SUB: [Both; 4] = [isa::psubb_x_x, isa::psubw_x_x, isa::psubd_x_x, isa::psubq_x_x];
/// These set all bits of a lane, or none.
const EQUAL: [Both; 3] = [isa::pcmpeqb_x_x, isa::pcmpeqw_x_x, isa::pcmpeqd_x_x];
/// Whether the first one is greater, as numbers with a sign.
const GREATER: [Both; 3] = [isa::pcmpgtb_x_x, isa::pcmpgtw_x_x, isa::pcmpgtd_x_x];

/// Whether an operation can stay as it is.
pub fn keeps(body: &Body, inst: &Inst) -> bool {
    let of = |value: u32| body.inst(Value(value)).ty;
    match inst.op {
        // With more bytes, one side can have two registers for integers.
        Op::Bits => is_like(of(inst.words[0]), inst.ty) || inst.ty.bytes().is_some_and(|bytes| bytes <= 8),
        Op::Select => of(inst.words[0]) == Type::BOOL,
        _ => computes(body, inst),
    }
}

/// Whether [`Walk64::lanes`] writes the code of an instruction.
pub(super) fn computes(body: &Body, inst: &Inst) -> bool {
    let of = |value: u32| body.inst(Value(value)).ty;
    let ty = if matches!(inst.op, Op::Lane | Op::LaneBits) { of(inst.words[0]) } else { inst.ty };
    // The only lane of a vector lies where the same number would lie without one.
    let (Some(lane), Some(2..)) = (ty.lane(), ty.lanes()) else { return false };
    match inst.op {
        Op::And | Op::Or | Op::Xor | Op::Not => true,
        Op::Splat | Op::Lane | Op::Add | Op::Sub => lane.bytes() <= 8,
        Op::Eq | Op::Ne => lane.bytes() <= 4 && of(inst.words[0]).bytes() == ty.bytes(),
        Op::Lt => lane.bytes() <= 4 && of(inst.words[0]).bytes() == ty.bytes() && inst.flags.has(Flags::SIGNED),
        Op::LaneBits => lane.bytes() == 1 && inst.ty.bytes().is_some_and(|bytes| bytes <= 8),
        _ => false,
    }
}

impl Walk64<'_, '_> {
    pub(super) fn lanes(&mut self, result: &[u32], inst: &Inst) -> Result {
        let [a, b, ..] = inst.words;
        let lane = self.body.inst(Value(a)).ty.lane().ok_or(Skip("a vector without lanes"))?;
        let size = lane.bytes().trailing_zeros() as usize;
        match inst.op {
            Op::Splat => self.splat(result, self.one(a), lane.bytes() as u8),
            Op::Lane => self.lane(result[0], a, b * lane.bytes() as u32, lane.bytes() as u8),
            Op::LaneBits => self.lane_bits(result[0], a),
            Op::And => self.both(result, a, b, isa::andps_x_x, false),
            Op::Or => self.both(result, a, b, isa::orps_x_x, false),
            Op::Xor => self.both(result, a, b, isa::xorps_x_x, false),
            Op::Add => self.both(result, a, b, ADD[size], false),
            Op::Sub => self.both(result, a, b, SUB[size], false),
            Op::Eq => self.both(result, a, b, EQUAL[size], false),
            Op::Ne => self.both(result, a, b, EQUAL[size], true),
            Op::Lt => self.both(result, b, a, GREATER[size], false),
            Op::Not => {
                for (&piece, &from) in result.iter().zip(self.plan.of(Value(a))) {
                    let to = xmm(self.renew(piece, from)?);
                    self.flip(to)?;
                    self.unlock();
                }
                Ok(())
            }
            _ => Err(Skip("an operation on lanes")),
        }
    }

    /// An instruction for each piece, and then the opposite if it is `not` this.
    fn both(&mut self, result: &[u32], a: u32, b: u32, op: Both, not: bool) -> Result {
        let (a, b) = (self.plan.of(Value(a)), self.plan.of(Value(b)));
        for ((&piece, &a), &b) in result.iter().zip(a).zip(b) {
            let by = xmm(self.need(b)?);
            let to = xmm(self.renew(piece, a)?);
            ok(op(self.target.code(), to, by))?;
            if not {
                self.flip(to)?;
            }
            self.unlock();
        }
        Ok(())
    }

    /// The other value for every bit.
    fn flip(&mut self, to: Xmm) -> Result {
        let (c, ones) = (self.target.code(), xmm(SPARE_VECTOR));
        ok(isa::pcmpeqd_x_x(c, ones, ones))?;
        ok(isa::xorps_x_x(c, to, ones))
    }

    /// The same number in every lane.
    fn splat(&mut self, result: &[u32], from: u32, bytes: u8) -> Result {
        if self.known(from, bytes) == Some(0) {
            for &piece in result {
                let to = self.define(piece)?;
                self.target.number(Class::Vector, to, 0)?;
                self.unlock();
            }
            return Ok(());
        }
        let Some((&first, others)) = result.split_first() else { return Ok(()) };
        let to = match self.piece(from).class {
            Class::Vector => self.renew(first, from)?,
            Class::General => {
                let from = self.need(from)?;
                let to = self.define(first)?;
                ok(isa::movq_x_r64(self.target.code(), xmm(to), gpr(from)))?;
                to
            }
        };
        let (c, x) = (self.target.code(), xmm(to));
        if bytes == 1 {
            ok(isa::punpcklbw_x_x(c, x, x))?;
        }
        if bytes <= 2 {
            ok(isa::pshuflw_x_x_u8(c, x, x, 0))?;
        }
        ok(if bytes == 4 { isa::pshufd_x_x_u8(c, x, x, 0) } else { isa::punpcklqdq_x_x(c, x, x) })?;
        for &piece in others {
            self.lock_only(bit(to));
            let next = self.define(piece)?;
            self.target.copy(Class::Vector, next, to)?;
        }
        Ok(())
    }

    /// The lane of this many `bytes` that begins `at` a byte of a vector.
    fn lane(&mut self, result: u32, all: u32, mut at: u32, bytes: u8) -> Result {
        let mut pieces = self.plan.of(Value(all)).iter();
        let piece = loop {
            let &piece = pieces.next().ok_or(Skip("a lane that a vector does not have"))?;
            match at.checked_sub(self.piece(piece).bytes.into()) {
                Some(left) => at = left,
                None => break piece,
            }
        };
        let from = self.need(piece)?;
        let to = self.define(result)?;
        // The 4 bytes with the lane come first, and what follows them is next.
        let (word, rest) = (at / 4, at % 4);
        let order = i64::from(word | (((word + 1) % 4) << 2));
        let c = self.target.code();
        if self.plan.pieces[result as usize].class == Class::Vector {
            return ok(isa::pshufd_x_x_u8(c, xmm(to), xmm(from), order));
        }
        let from = if word == 0 {
            from
        } else {
            ok(isa::pshufd_x_x_u8(c, xmm(SPARE_VECTOR), xmm(from), order))?;
            SPARE_VECTOR
        };
        bits_of(c, bytes, gpr(to), xmm(from))?;
        shift(c, Shift::Right, 4, gpr(to), Some(8 * rest as u8))
    }

    /// The highest bit of every byte, and zeros above them.
    fn lane_bits(&mut self, result: u32, all: u32) -> Result {
        let to = self.define(result)?;
        let mut done = 0;
        for &piece in self.plan.of(Value(all)) {
            let from = xmm(self.need(piece)?);
            let count = self.piece(piece).bytes;
            let c = self.target.code();
            let part = if done == 0 { gpr(to) } else { SPARE };
            ok(isa::pmovmskb_r32_x(c, part, from))?;
            if count < 16 {
                two(c, Two::And, 4, part, Operand::Number((1 << count) - 1))?;
            }
            if done != 0 {
                shift(c, Shift::Left, 8, part, Some(done))?;
                two(c, Two::Or, 8, gpr(to), Operand::Register(part))?;
            }
            done += count;
            self.lock_only(bit(to));
        }
        Ok(())
    }
}
