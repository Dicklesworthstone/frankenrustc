//! Integers: division, results that do not fit, limits, and everything about single bits.
//!
//! Only instructions that every x86-64 has are used here. So `popcnt`, `lzcnt` and `tzcnt` are not: older processors take
//! the last two for `bsr` and `bsf`, and give another result without a word.

use super::*;

/// Three times halves that change places: of bytes, of those, and of those. Each mask takes the lower one.
const HALVES: [(u64, u8); 3] = [(0x0f0f_0f0f_0f0f_0f0f, 4), (0x3333_3333_3333_3333, 2), (0x5555_5555_5555_5555, 1)];

/// `to = to op mask`. It takes the spare register for 8 bytes.
pub(super) fn with_mask(c: &mut Code, op: Two, bytes: u8, to: Gpr, mask: u64) -> Result {
    if bytes == 8 {
        ok(isa::movabs_r64_i64(c, SPARE, mask as i64))?;
        return two(c, op, 8, to, Operand::Register(SPARE));
    }
    two(c, op, 4, to, Operand::Number(mask as u32 as i32))
}

/// Turns the bytes of a number around.
pub(super) fn turn_bytes(c: &mut Code, bytes: u8, to: Gpr) -> Result {
    ok(match bytes {
        1 => Ok(()),
        2 => isa::rol_r16_u5(c, to, 8),
        4 => isa::bswap_r32(c, to),
        _ => isa::bswap_r64(c, to),
    })
}

/// Turns the bytes around, then the halves of each byte, then those of each half, and then the bits of each pair.
pub(super) fn turn_bits(c: &mut Code, bytes: u8, to: Gpr, other: Gpr) -> Result {
    let wide = bytes.max(4);
    turn_bytes(c, bytes, to)?;
    for (mask, by) in HALVES {
        ok(isa::mov_r64_r64(c, other, to))?;
        shift(c, Shift::Right, wide, other, Some(by))?;
        with_mask(c, Two::And, wide, other, mask)?;
        with_mask(c, Two::And, wide, to, mask)?;
        shift(c, Shift::Left, wide, to, Some(by))?;
        two(c, Two::Or, wide, to, Operand::Register(other))?;
    }
    Ok(())
}

/// Adds up neighbours: single bits, then pairs, then halves of bytes, and then all bytes with one multiplication. There
/// are 4 or 8 of them.
pub(super) fn add_up_bits(c: &mut Code, wide: u8, to: Gpr, other: Gpr) -> Result {
    let [nibbles, pairs, ones] = HALVES;
    ok(isa::mov_r64_r64(c, other, to))?;
    shift(c, Shift::Right, wide, other, Some(ones.1))?;
    with_mask(c, Two::And, wide, other, ones.0)?;
    two(c, Two::Sub, wide, to, Operand::Register(other))?;
    ok(isa::mov_r64_r64(c, other, to))?;
    shift(c, Shift::Right, wide, other, Some(pairs.1))?;
    with_mask(c, Two::And, wide, other, pairs.0)?;
    with_mask(c, Two::And, wide, to, pairs.0)?;
    two(c, Two::Add, wide, to, Operand::Register(other))?;
    ok(isa::mov_r64_r64(c, other, to))?;
    shift(c, Shift::Right, wide, other, Some(nibbles.1))?;
    two(c, Two::Add, wide, to, Operand::Register(other))?;
    with_mask(c, Two::And, wide, to, nibbles.0)?;
    // The highest byte becomes the sum of all.
    if wide == 8 {
        ok(isa::movabs_r64_i64(c, SPARE, 0x0101_0101_0101_0101))?;
        ok(isa::imul_r64_r64(c, to, SPARE))?;
    } else {
        ok(isa::imul_r32_r32_i32(c, to, to, 0x0101_0101))?;
    }
    shift(c, Shift::Right, wide, to, Some(8 * wide - 8))
}

impl Walk64<'_, '_> {
    /// Copies a piece into the spare register, filled up from its size.
    fn fill_spare(&mut self, piece: u32, bytes: u8, signed: bool) -> Result {
        self.bring(piece, SPARE.number())?;
        if bytes == 8 { Ok(()) } else { extend(self.target.code(), SPARE, SPARE, bytes, signed) }
    }

    /// A register for the result, with the value of `from` filled up from its size.
    fn filled(&mut self, result: u32, from: u32, bytes: u8, signed: bool) -> Result<Gpr> {
        let (to, from) = self.follow(result, from)?;
        if bytes != 8 || to != from {
            extend(self.target.code(), gpr(to), gpr(from), bytes, signed)?;
        }
        Ok(gpr(to))
    }

    pub(super) fn divide(&mut self, result: u32, a: u32, b: u32, signed: bool, is_rest: bool) -> Result {
        self.whole(a)?;
        let bytes = self.bytes(a);
        let (a, b) = (self.one(a), self.one(b));
        if let (How::Number(by), false) = (self.piece(b).how, signed) {
            let by = by & (u64::MAX >> (64 - 8 * u32::from(bytes)));
            if by.is_power_of_two() {
                let to = self.filled(result, a, bytes, false)?;
                let c = self.target.code();
                return match i32::try_from(by - 1) {
                    _ if !is_rest => shift(c, Shift::Right, 8, to, Some(by.trailing_zeros() as u8)),
                    Ok(rest) => two(c, Two::And, 4, to, Operand::Number(rest)),
                    Err(_) => with_mask(c, Two::And, 8, to, by - 1),
                };
            }
        }
        // Either of the two registers that take part may hold the divisor.
        self.fill_spare(b, if bytes < 4 { bytes } else { 8 }, signed)?;
        self.claim_with(RAX, a, false)?;
        self.claim(RDX)?;
        let c = self.target.code();
        if bytes < 4 {
            extend(c, Gpr::RAX, Gpr::RAX, bytes, signed)?;
        }
        if signed {
            ok(if bytes == 8 { isa::cqo(c) } else { isa::cdq(c) })?;
            ok(if bytes == 8 { isa::idiv_r64(c, SPARE) } else { isa::idiv_r32(c, SPARE) })?;
        } else {
            two(c, Two::Xor, 4, Gpr::RDX, Operand::Register(Gpr::RDX))?;
            ok(if bytes == 8 { isa::div_r64(c, SPARE) } else { isa::div_r32(c, SPARE) })?;
        }
        self.put(result, if is_rest { RDX } else { RAX });
        Ok(())
    }

    /// The lower half of a product, and when the whole one does not fit.
    pub(super) fn multiply_over(&mut self, result: u32, a: u32, b: u32, signed: bool) -> Result<Test> {
        self.whole(a)?;
        let bytes = self.bytes(a);
        let (a, b) = (self.one(a), self.one(b));
        if signed && bytes > 1 {
            let by = gpr(self.need(b)?);
            let to = gpr(self.renew(result, a)?);
            let c = self.target.code();
            ok(match bytes {
                2 => isa::imul_r16_r16(c, to, by),
                4 => isa::imul_r32_r32(c, to, by),
                _ => isa::imul_r64_r64(c, to, by),
            })?;
            return Ok(Test::One(Cond::O));
        }
        self.fill_spare(b, bytes, signed)?;
        if bytes == 8 {
            self.claim_with(RAX, a, false)?;
            self.claim(RDX)?;
            ok(isa::mul_r64(self.target.code(), SPARE))?;
            self.put(result, RAX);
            return Ok(Test::One(Cond::B));
        }
        // The whole product fits into the register.
        let to = self.filled(result, a, bytes, signed)?;
        let c = self.target.code();
        ok(isa::imul_r64_r64(c, to, SPARE))?;
        if signed {
            extend(c, SPARE, to, bytes, true)?;
            two(c, Two::Compare, 4, to, Operand::Register(SPARE))?;
            Ok(Test::One(Cond::NE))
        } else if bytes == 4 {
            ok(isa::mov_r64_r64(c, SPARE, to))?;
            shift(c, Shift::Right, 8, SPARE, Some(32))?;
            Ok(Test::One(Cond::NE))
        } else {
            two(c, Two::Compare, 4, to, Operand::Number((1 << (8 * bytes)) - 1))?;
            Ok(Test::One(Cond::A))
        }
    }

    /// The sum or the difference, or the nearest number that fits.
    pub(super) fn limited(&mut self, result: u32, a: u32, b: u32, op: Two, signed: bool) -> Result {
        self.whole(a)?;
        let bytes = self.bytes(a);
        let by = self.operand(self.one(b), bytes)?;
        let to = gpr(self.renew(result, self.one(a))?);
        let over = self.target.label();
        two(self.target.code(), op, bytes, to, by)?;
        if signed {
            self.target.jump_one(Cond::NO, over)?;
            // The sign is the wrong one, so the limit is the one on the other side.
            let last = 8 * bytes - 1;
            let c = self.target.code();
            shift(c, Shift::RightSigned, bytes, to, Some(last))?;
            with_mask(c, Two::Xor, bytes, to, 1 << last)?;
        } else {
            self.target.jump_one(Cond::AE, over)?;
            self.target.number(Class::General, to.number(), if op == Two::Add { u64::MAX } else { 0 })?;
        }
        self.target.bind(over);
        Ok(())
    }

    /// Both halves of `a * b + c + d`.
    pub(super) fn multiply_wide(&mut self, result: &[u32], [a, b, c, d]: [u32; 4], signed: bool) -> Result {
        self.whole(a)?;
        let &[low, high] = result else { return Err(Skip("a product in more than two registers")) };
        let bytes = self.bytes(a);
        let [a, b, more, further] = [a, b, c, d].map(|value| self.one(value));
        self.fill_spare(b, bytes, signed)?;
        let is_added = a == more || a == further;
        if bytes < 8 {
            // Everything fits into 64 bits.
            if is_added {
                // So the product goes into another register.
                self.need(a)?;
            }
            let to = gpr(self.renew(low, a)?);
            let c = self.target.code();
            extend(c, to, to, bytes, signed)?;
            ok(isa::imul_r64_r64(c, to, SPARE))?;
            for more in [more, further] {
                self.fill_spare(more, bytes, signed)?;
                two(self.target.code(), Two::Add, 8, to, Operand::Register(SPARE))?;
            }
            let high = gpr(self.define(high)?);
            let c = self.target.code();
            ok(isa::mov_r64_r64(c, high, to))?;
            return shift(c, Shift::Right, 8, high, Some(8 * bytes));
        }
        self.claim_with(RAX, a, is_added)?;
        self.claim(RDX)?;
        let c = self.target.code();
        ok(if signed { isa::imul_r64(c, SPARE) } else { isa::mul_r64(c, SPARE) })?;
        for more in [more, further] {
            self.fill_spare(more, 8, false)?;
            let c = self.target.code();
            two(c, Two::Add, 8, Gpr::RAX, Operand::Register(SPARE))?;
            two(c, Two::AddCarry, 8, Gpr::RDX, Operand::Number(0))?;
            if signed {
                // The upper half of a number below zero is -1.
                shift(c, Shift::RightSigned, 8, SPARE, Some(63))?;
                two(c, Two::Add, 8, Gpr::RDX, Operand::Register(SPARE))?;
            }
        }
        self.put(low, RAX);
        self.put(high, RDX);
        Ok(())
    }

    /// The smaller or the larger one. The condition says when the first one is not it.
    pub(super) fn choose(&mut self, result: u32, a: u32, b: u32, cond: Cond) -> Result {
        self.whole(a)?;
        let bytes = self.bytes(a);
        let by = gpr(self.need(self.one(b))?);
        let to = gpr(self.renew(result, self.one(a))?);
        let c = self.target.code();
        two(c, Two::Compare, bytes, to, Operand::Register(by))?;
        ok(isa::cmovcc_r64_r64(c, cond, to, by))
    }

    pub(super) fn rotate(&mut self, result: u32, a: u32, b: u32, to_left: bool) -> Result {
        self.whole(a)?;
        let bytes = self.bytes(a);
        let size = bytes.trailing_zeros() as usize;
        let (from, by) = (self.one(a), self.one(b));
        if let How::Number(by) = self.piece(by).how {
            let to = gpr(self.renew(result, from)?);
            let left = [isa::rol_r8_u5, isa::rol_r16_u5, isa::rol_r32_u5, isa::rol_r64_u6];
            let right = [isa::ror_r8_u5, isa::ror_r16_u5, isa::ror_r32_u5, isa::ror_r64_u6];
            return match by as i64 & (8 * i64::from(bytes) - 1) {
                0 => Ok(()),
                by => ok((if to_left { left } else { right })[size](self.target.code(), to, by)),
            };
        }
        self.claim_with(RCX, by, by == from)?;
        let to = gpr(self.renew(result, from)?);
        // The processor takes the distance modulo 32 for 8 and 16 bits. A turn by 32 changes nothing there.
        let left = [isa::rol_r8_cl, isa::rol_r16_cl, isa::rol_r32_cl, isa::rol_r64_cl];
        let right = [isa::ror_r8_cl, isa::ror_r16_cl, isa::ror_r32_cl, isa::ror_r64_cl];
        ok((if to_left { left } else { right })[size](self.target.code(), to))
    }

    /// One half of two integers in a row that are shifted together, by less than their number of bits.
    pub(super) fn funnel(&mut self, result: u32, [a, b, by]: [u32; 3], to_left: bool) -> Result {
        self.whole(a)?;
        let bytes = self.bytes(a);
        let [upper, lower, by] = [a, b, by].map(|value| self.one(value));
        self.claim_with(RCX, by, by == upper || by == lower)?;
        if bytes >= 4 {
            // What the result begins as, and what moves in from its side.
            let (stays, comes) = if to_left { (upper, lower) } else { (lower, upper) };
            let from = gpr(self.need(comes)?);
            let to = gpr(self.renew(result, stays)?);
            let c = self.target.code();
            return ok(match (to_left, bytes) {
                (true, 4) => isa::shld_r32_r32_cl(c, to, from),
                (true, _) => isa::shld_r64_r64_cl(c, to, from),
                (false, 4) => isa::shrd_r32_r32_cl(c, to, from),
                (false, _) => isa::shrd_r64_r64_cl(c, to, from),
            });
        }
        // Both fit into 32 bits.
        self.fill_spare(lower, bytes, false)?;
        let to = gpr(self.renew(result, upper)?);
        let c = self.target.code();
        shift(c, Shift::Left, 4, to, Some(8 * bytes))?;
        two(c, Two::Or, 4, to, Operand::Register(SPARE))?;
        if to_left {
            shift(c, Shift::Left, 4, to, None)?;
            shift(c, Shift::Right, 4, to, Some(8 * bytes))
        } else {
            shift(c, Shift::Right, 4, to, None)
        }
    }

    pub(super) fn count_ones(&mut self, result: u32, a: u32) -> Result {
        self.whole(a)?;
        let bytes = self.bytes(a);
        let to = self.filled(result, self.one(a), bytes, false)?;
        let other = gpr(self.scratch(result)?);
        add_up_bits(self.target.code(), bytes.max(4), to, other)
    }

    /// How many zeros stand before the highest one.
    pub(super) fn leading_zeros(&mut self, result: u32, a: u32) -> Result {
        self.whole(a)?;
        let bytes = self.bytes(a);
        let to = self.filled(result, self.one(a), bytes, false)?;
        let c = self.target.code();
        if bytes == 8 {
            // Without any one, `bsr` gives nothing. 127 becomes 64.
            ok(isa::mov_r32_u32(c, SPARE, 127))?;
            ok(isa::bsr_r64_r64(c, to, to))?;
            ok(isa::cmovcc_r64_r64(c, Cond::E, to, SPARE))?;
            return two(c, Two::Xor, 4, to, Operand::Number(63));
        }
        // With one more bit at the end, there is always something to find.
        ok(isa::lea_r64_mem(c, to, Mem::indexed(to, to, Scale::One, 1)))?;
        ok(isa::bsr_r64_r64(c, SPARE, to))?;
        ok(isa::mov_r32_u32(c, to, 8 * i64::from(bytes)))?;
        two(c, Two::Sub, 4, to, Operand::Register(SPARE))
    }

    /// How many zeros stand behind the lowest one.
    pub(super) fn trailing_zeros(&mut self, result: u32, a: u32) -> Result {
        self.whole(a)?;
        let bytes = self.bytes(a);
        let to = gpr(self.renew(result, self.one(a))?);
        let c = self.target.code();
        if bytes == 8 {
            ok(isa::mov_r32_u32(c, SPARE, 64))?;
            ok(isa::bsf_r64_r64(c, to, to))?;
            return ok(isa::cmovcc_r64_r64(c, Cond::E, to, SPARE));
        }
        // With one more bit above the number, there is always something to find.
        with_mask(c, Two::Or, if bytes == 4 { 8 } else { 4 }, to, 1 << (8 * bytes))?;
        ok(isa::bsf_r64_r64(c, to, to))
    }

    pub(super) fn swap_bytes(&mut self, result: u32, a: u32) -> Result {
        self.whole(a)?;
        let bytes = self.bytes(a);
        let to = gpr(self.renew(result, self.one(a))?);
        turn_bytes(self.target.code(), bytes, to)
    }

    pub(super) fn reverse_bits(&mut self, result: u32, a: u32) -> Result {
        self.whole(a)?;
        let bytes = self.bytes(a);
        let to = gpr(self.renew(result, self.one(a))?);
        let other = gpr(self.scratch(result)?);
        turn_bits(self.target.code(), bytes, to, other)
    }

    /// -1 if the first one is smaller, 0 if they are equal, and else 1.
    pub(super) fn order(&mut self, result: u32, a: u32, b: u32, signed: bool) -> Result {
        self.whole(a)?;
        let bytes = self.bytes(a);
        let by = self.operand(self.one(b), bytes)?;
        let (to, from) = self.follow(result, self.one(a))?;
        let c = self.target.code();
        two(c, Two::Compare, bytes, gpr(from), by)?;
        let (more, less) = if signed { (Cond::G, Cond::L) } else { (Cond::A, Cond::B) };
        ok(isa::setcc_r8(c, more, gpr(to)))?;
        ok(isa::setcc_r8(c, less, SPARE))?;
        two(c, Two::Sub, 1, gpr(to), Operand::Register(SPARE))
    }
}
