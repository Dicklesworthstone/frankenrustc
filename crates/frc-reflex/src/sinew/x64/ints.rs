//! Integers: division, results that do not fit, limits, and everything about single bits.
//!
//! Only instructions that every x86-64 has are used here. So `popcnt`, `lzcnt` and `tzcnt` are not, and older processors
//! take the last two for something else without a word.

use super::*;

/// What to do with a result that does not fit.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Op2 {
    Add,
    Sub,
}

/// Which bits a mask takes for [`Walk64::count_ones`] and [`Walk64::reverse_bits`].
const HALVES: [(u64, u8); 3] =
    [(0x0f0f_0f0f_0f0f_0f0f, 4), (0x3333_3333_3333_3333, 2), (0x5555_5555_5555_5555, 1)];

/// `to = to op mask`. The upper half of the mask matters only for 8 bytes.
fn with_mask(c: &mut Code, op: Two, bytes: u8, to: Gpr, mask: u64) -> Result {
    if bytes == 8 {
        ok(isa::movabs_r64_i64(c, SPARE, mask as i64))?;
        return two(c, op, 8, to, Operand::Register(SPARE));
    }
    two(c, op, 4, to, Operand::Number(mask as u32 as i32))
}

impl Walk64<'_, '_> {
    /// Copies a piece into the spare register, filled up from its size.
    fn aside(&mut self, piece: u32, bytes: u8, signed: bool) -> Result {
        let from = gpr(self.need(piece)?);
        extend(self.target.code(), SPARE, from, bytes, signed)?;
        self.unlock();
        Ok(())
    }

    /// A register for the result, with the value of `from` filled up from its size.
    fn filled(&mut self, result: u32, from: u32, bytes: u8, signed: bool) -> Result<Gpr> {
        let (to, from) = self.follow(result, from)?;
        extend(self.target.code(), gpr(to), gpr(from), bytes, signed)?;
        Ok(gpr(to))
    }

    pub fn divide(&mut self, result: u32, a: u32, b: u32, signed: bool, is_rest: bool) -> Result {
        self.whole(a)?;
        let bytes = self.bytes(a);
        let (a, b) = (self.one(a), self.one(b));
        if let (How::Number(by), false) = (self.piece(b).how, signed) {
            let by = by & (u64::MAX >> (64 - 8 * u32::from(bytes)));
            if by.is_power_of_two() {
                let power = by.trailing_zeros() as u8;
                let to = self.filled(result, a, bytes, false)?;
                return match (is_rest, power) {
                    (false, _) => shift(self.target.code(), Shift::Right, 8, to, Some(power)),
                    (true, 0..=30) => two(self.target.code(), Two::And, 8, to, Operand::Number(by as i32 - 1)),
                    (true, _) => with_mask(self.target.code(), Two::And, 8, to, by - 1),
                };
            }
        }
        // The two registers that take part may both hold the divisor.
        self.aside(b, bytes, signed)?;
        self.claim_with(RAX, a, false)?;
        self.claim(RDX)?;
        let c = self.target.code();
        if bytes < 4 {
            extend(c, Gpr::RAX, Gpr::RAX, bytes, signed)?;
        }
        ok(match (bytes == 8, signed) {
            (false, false) => isa::xor_r32_r32(c, Gpr::RDX, Gpr::RDX).and_then(|()| isa::div_r32(c, SPARE)),
            (true, false) => isa::xor_r32_r32(c, Gpr::RDX, Gpr::RDX).and_then(|()| isa::div_r64(c, SPARE)),
            (false, true) => isa::cdq(c).and_then(|()| isa::idiv_r32(c, SPARE)),
            (true, true) => isa::cqo(c).and_then(|()| isa::idiv_r64(c, SPARE)),
        })?;
        self.put(result, if is_rest { RDX } else { RAX });
        Ok(())
    }

    /// The lower half of a product, and when the whole one does not fit.
    pub fn multiply_over(&mut self, result: u32, a: u32, b: u32, signed: bool) -> Result<Test> {
        self.whole(a)?;
        let bytes = self.bytes(a);
        let (a, b) = (self.one(a), self.one(b));
        match (bytes, signed) {
            (2.., true) => {
                let by = gpr(self.need(b)?);
                let to = gpr(self.renew(result, a)?);
                let c = self.target.code();
                ok(match bytes {
                    2 => isa::imul_r16_r16(c, to, by),
                    4 => isa::imul_r32_r32(c, to, by),
                    _ => isa::imul_r64_r64(c, to, by),
                })?;
                Ok(Test::One(Cond::O))
            }
            (8, false) => {
                self.claim_with(RAX, a, a == b)?;
                self.claim(RDX)?;
                let by = gpr(self.need(b)?);
                ok(isa::mul_r64(self.target.code(), by))?;
                self.put(result, RAX);
                Ok(Test::One(Cond::O))
            }
            // The whole product fits into the register.
            _ => {
                self.aside(b, bytes, signed)?;
                let to = self.filled(result, a, bytes, signed)?;
                let c = self.target.code();
                match bytes {
                    4 => {
                        ok(isa::imul_r64_r64(c, to, SPARE))?;
                        ok(isa::mov_r64_r64(c, SPARE, to))?;
                        shift(c, Shift::Right, 8, SPARE, Some(32))?;
                        Ok(Test::One(Cond::NE))
                    }
                    _ if signed => {
                        ok(isa::imul_r32_r32(c, to, SPARE))?;
                        extend(c, SPARE, to, bytes, true)?;
                        two(c, Two::Compare, 4, to, Operand::Register(SPARE))?;
                        Ok(Test::One(Cond::NE))
                    }
                    _ => {
                        ok(isa::imul_r32_r32(c, to, SPARE))?;
                        two(c, Two::Compare, 4, to, Operand::Number((1 << (8 * bytes)) - 1))?;
                        Ok(Test::One(Cond::A))
                    }
                }
            }
        }
    }

    /// The sum or the difference, or the nearest number that fits.
    pub fn limited(&mut self, result: u32, a: u32, b: u32, op: Op2, signed: bool) -> Result {
        self.whole(a)?;
        let bytes = self.bytes(a);
        let by = self.operand(self.one(b), bytes)?;
        let to = gpr(self.renew(result, self.one(a))?);
        let over = self.target.label();
        two(self.target.code(), if op == Op2::Add { Two::Add } else { Two::Sub }, bytes, to, by)?;
        if signed {
            // The sign is the wrong one, so the limit on the other side is right.
            self.target.jump_one(Cond::NO, over)?;
            let bits = 8 * u32::from(bytes);
            let c = self.target.code();
            shift(c, Shift::RightSigned, bytes, to, Some(bits as u8 - 1))?;
            with_mask(c, Two::Xor, bytes, to, 1 << (bits - 1))?;
        } else {
            self.target.jump_one(Cond::AE, over)?;
            let limit = if op == Op2::Add { u64::MAX } else { 0 };
            self.target.number(Class::General, to.number(), limit)?;
        }
        self.target.bind(over);
        Ok(())
    }

    /// Both halves of `a * b + c + d`.
    pub fn multiply_wide(&mut self, result: &[u32], [a, b, c, d]: [u32; 4], signed: bool) -> Result {
        self.whole(a)?;
        let &[low, high] = result else { return Err(Skip("a product in more than two registers")) };
        let bytes = self.bytes(a);
        let bits = 8 * bytes;
        let [a, b, more, further] = [a, b, c, d].map(|value| self.one(value));
        if bytes == 8 {
            self.claim_with(RAX, a, [b, more, further].contains(&a))?;
            self.claim(RDX)?;
            let by = gpr(self.need(b)?);
            let c = self.target.code();
            ok(if signed { isa::imul_r64(c, by) } else { isa::mul_r64(c, by) })?;
            for more in [more, further] {
                // The product is safe in its registers, but those of the others may be needed again.
                self.aside(more, 8, false)?;
                self.lock(bit(RAX) | bit(RDX));
                let c = self.target.code();
                two(c, Two::Add, 8, Gpr::RAX, Operand::Register(SPARE))?;
                two(c, Two::AddCarry, 8, Gpr::RDX, Operand::Number(0))?;
                if signed {
                    // One less for a negative number, whose upper half is -1.
                    shift(c, Shift::Right, 8, SPARE, Some(63))?;
                    two(c, Two::Sub, 8, Gpr::RDX, Operand::Register(SPARE))?;
                }
            }
            self.put(low, RAX);
            self.put(high, RDX);
            return Ok(());
        }
        // Everything fits into 64 bits.
        self.aside(b, bytes, signed)?;
        let to = gpr(self.renew(low, a)?);
        let c = self.target.code();
        extend(c, to, to, bytes, signed)?;
        ok(isa::imul_r64_r64(c, to, SPARE))?;
        for more in [more, further] {
            let more = gpr(self.need(more)?);
            let c = self.target.code();
            extend(c, SPARE, more, bytes, signed)?;
            two(c, Two::Add, 8, to, Operand::Register(SPARE))?;
        }
        let high = gpr(self.define(high)?);
        let c = self.target.code();
        ok(isa::mov_r64_r64(c, high, to))?;
        shift(c, Shift::Right, 8, high, Some(bits))
    }

    /// The smaller or the larger one. `cond` says when the first one is not it.
    pub fn choose(&mut self, result: u32, a: u32, b: u32, cond: Cond) -> Result {
        self.whole(a)?;
        let bytes = self.bytes(a);
        let by = gpr(self.need(self.one(b))?);
        let to = gpr(self.renew(result, self.one(a))?);
        let c = self.target.code();
        two(c, Two::Compare, bytes, to, Operand::Register(by))?;
        ok(isa::cmovcc_r64_r64(c, cond, to, by))
    }

    pub fn rotate(&mut self, result: u32, a: u32, b: u32, to_left: bool) -> Result {
        self.whole(a)?;
        let bytes = self.bytes(a);
        let size = bytes.trailing_zeros() as usize;
        let (from, by) = (self.one(a), self.one(b));
        if let How::Number(by) = self.piece(by).how {
            let to = gpr(self.renew(result, from)?);
            let by = by as u32 % (8 * u32::from(bytes));
            let left = [isa::rol_r8_u5, isa::rol_r16_u5, isa::rol_r32_u5, isa::rol_r64_u6];
            let right = [isa::ror_r8_u5, isa::ror_r16_u5, isa::ror_r32_u5, isa::ror_r64_u6];
            return match by {
                0 => Ok(()),
                _ => ok((if to_left { left } else { right })[size](self.target.code(), to, by.into())),
            };
        }
        self.claim_with(RCX, by, by == from)?;
        let to = gpr(self.renew(result, from)?);
        // The processor takes the distance modulo 32 for 8 and 16 bits. That is the same place.
        let left = [isa::rol_r8_cl, isa::rol_r16_cl, isa::rol_r32_cl, isa::rol_r64_cl];
        let right = [isa::ror_r8_cl, isa::ror_r16_cl, isa::ror_r32_cl, isa::ror_r64_cl];
        ok((if to_left { left } else { right })[size](self.target.code(), to))
    }

    /// One half of two integers in a row that are shifted together.
    pub fn funnel(&mut self, result: u32, [a, b, by]: [u32; 3], to_left: bool) -> Result {
        self.whole(a)?;
        let bytes = self.bytes(a);
        let bits = 8 * bytes;
        let [upper, lower, by] = [a, b, by].map(|value| self.one(value));
        self.claim_with(RCX, by, by == upper || by == lower)?;
        if bytes >= 4 {
            // What stays comes from the first one, and what moves in from the second one.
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
        let from = gpr(self.need(lower)?);
        let to = gpr(self.renew(result, upper)?);
        let c = self.target.code();
        extend(c, SPARE, from, bytes, false)?;
        shift(c, Shift::Left, 4, to, Some(bits))?;
        two(c, Two::Or, 4, to, Operand::Register(SPARE))?;
        if to_left {
            shift(c, Shift::Left, 4, to, None)?;
            shift(c, Shift::Right, 4, to, Some(bits))
        } else {
            shift(c, Shift::Right, 4, to, None)
        }
    }

    /// Adds up neighbours: single bits, then pairs, then halves of bytes, and all bytes with one multiplication.
    pub fn count_ones(&mut self, result: u32, a: u32) -> Result {
        self.whole(a)?;
        let bytes = self.bytes(a);
        let to = self.filled(result, self.one(a), bytes, false)?;
        let other = gpr(self.scratch(Class::General)?);
        let c = self.target.code();
        let wide = bytes.max(4);
        let [bytes_of, pairs, ones] = HALVES;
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
        shift(c, Shift::Right, wide, other, Some(bytes_of.1))?;
        two(c, Two::Add, wide, to, Operand::Register(other))?;
        with_mask(c, Two::And, wide, to, bytes_of.0)?;
        // The highest byte becomes the sum of all.
        if wide == 8 {
            ok(isa::movabs_r64_i64(c, SPARE, 0x0101_0101_0101_0101))?;
            ok(isa::imul_r64_r64(c, to, SPARE))?;
        } else {
            ok(isa::imul_r32_r32_i32(c, to, to, 0x0101_0101))?;
        }
        shift(c, Shift::Right, wide, to, Some(8 * wide - 8))
    }

    /// How many zeros stand before the highest one.
    pub fn leading_zeros(&mut self, result: u32, a: u32) -> Result {
        self.whole(a)?;
        let bytes = self.bytes(a);
        let bits = 8 * i32::from(bytes);
        let to = self.filled(result, self.one(a), bytes, false)?;
        let c = self.target.code();
        if bytes == 8 {
            // For a zero, `bsr` finds nothing. 127 becomes 64.
            ok(isa::mov_r32_u32(c, SPARE, 127))?;
            ok(isa::bsr_r64_r64(c, to, to))?;
            ok(isa::cmovcc_r64_r64(c, Cond::E, to, SPARE))?;
            return two(c, Two::Xor, 4, to, Operand::Number(63));
        }
        // With one more bit at the end, there is always something to find.
        ok(isa::lea_r64_mem(c, to, Mem::indexed(to, to, Scale::One, 1)))?;
        ok(isa::bsr_r64_r64(c, SPARE, to))?;
        ok(isa::mov_r32_u32(c, to, bits.into()))?;
        two(c, Two::Sub, 4, to, Operand::Register(SPARE))
    }

    pub fn trailing_zeros(&mut self, result: u32, a: u32) -> Result {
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
        with_mask(c, Two::Or, 8, to, 1 << (8 * bytes))?;
        ok(isa::bsf_r64_r64(c, to, to))
    }

    pub fn swap_bytes(&mut self, result: u32, a: u32) -> Result {
        self.whole(a)?;
        let bytes = self.bytes(a);
        let to = gpr(self.renew(result, self.one(a))?);
        self.turn_bytes(bytes, to)
    }

    fn turn_bytes(&mut self, bytes: u8, to: Gpr) -> Result {
        let c = self.target.code();
        ok(match bytes {
            1 => Ok(()),
            2 => isa::rol_r16_u5(c, to, 8),
            4 => isa::bswap_r32(c, to),
            _ => isa::bswap_r64(c, to),
        })
    }

    /// Turns the bytes around, then the halves of each byte, then pairs, then single bits.
    pub fn reverse_bits(&mut self, result: u32, a: u32) -> Result {
        self.whole(a)?;
        let bytes = self.bytes(a);
        let wide = bytes.max(4);
        let to = gpr(self.renew(result, self.one(a))?);
        let other = gpr(self.scratch(Class::General)?);
        self.turn_bytes(bytes, to)?;
        let c = self.target.code();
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

    /// -1, 0 or 1.
    pub fn order(&mut self, result: u32, a: u32, b: u32, signed: bool) -> Result {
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
