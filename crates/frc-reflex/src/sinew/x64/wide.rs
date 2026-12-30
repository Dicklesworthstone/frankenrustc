//! Integers of 128 bits. Each has two pieces, the lower half first.
//!
//! Division, conversion from and to floats, and whether a product fits are left to routines of `compiler_builtins`, which
//! is part of every program.

use super::calls::Callee;
use super::ints::{add_up_bits, turn_bits, turn_bytes, with_mask};
use super::*;

/// Whether [`Walk64::wide`] writes the code of an instruction.
pub(super) fn computes(body: &Body, inst: &Inst) -> bool {
    let ty = match inst.op {
        Op::FloatToInt => inst.ty,
        Op::Neg
        | Op::Mul
        | Op::MulWide
        | Op::MulOver
        | Op::CheckMul
        | Op::Div
        | Op::Rem
        | Op::AddLimited
        | Op::SubLimited
        | Op::Shl
        | Op::Shr
        | Op::RotateLeft
        | Op::RotateRight
        | Op::FunnelLeft
        | Op::FunnelRight
        | Op::Min
        | Op::Max
        | Op::Eq
        | Op::Ne
        | Op::Lt
        | Op::Le
        | Op::Compare
        | Op::CountOnes
        | Op::LeadingZeros
        | Op::TrailingZeros
        | Op::SwapBytes
        | Op::ReverseBits
        | Op::IntToFloat => body.inst(Value(inst.words[0])).ty,
        _ => return false,
    };
    ty == Type::I128
}

/// Whether that code calls a routine.
pub(super) fn is_call(body: &Body, inst: &Inst) -> bool {
    let calls = matches!(inst.op, Op::MulOver | Op::CheckMul | Op::Div | Op::Rem | Op::IntToFloat | Op::FloatToInt);
    calls && computes(body, inst)
}

/// Shifts a half, and fills it with the bits that come next in the other one.
fn move_in(c: &mut Code, to_left: bool, to: Gpr, from: Gpr, by: Option<u8>) -> Result {
    ok(match (to_left, by) {
        (true, Some(by)) => isa::shld_r64_r64_u6(c, to, from, by.into()),
        (true, None) => isa::shld_r64_r64_cl(c, to, from),
        (false, Some(by)) => isa::shrd_r64_r64_u6(c, to, from, by.into()),
        (false, None) => isa::shrd_r64_r64_cl(c, to, from),
    })
}

impl Walk64<'_, '_> {
    fn pair(&self, value: u32) -> [u32; 2] {
        let pieces = self.plan.of(Value(value));
        [pieces[0], pieces[1]]
    }

    pub(super) fn wide(&mut self, result: &[u32], inst: &Inst) -> Result {
        let [a, b, ..] = inst.words;
        let signed = inst.flags.has(Flags::SIGNED);
        let routine = |names: [&'static str; 2]| Callee::Symbol(Symbol::Runtime(names[usize::from(signed)]));
        let less = if signed { Cond::L } else { Cond::B };
        match inst.op {
            Op::Neg => self.negate_pair(result, a),
            Op::Mul => self.multiply_pair(result, a, b),
            Op::MulWide => self.multiply_pair_wide(result, inst.words, signed),
            Op::MulOver => {
                let over = self.multiply_pair_over(&result[..2], a, b, signed)?;
                self.flags = Some((result[2], over));
                Ok(())
            }
            Op::CheckMul => {
                let over = self.multiply_pair_over(result, a, b, signed)?;
                self.check(inst, over, &[])
            }
            Op::Div => self.routine(routine(["__udivti3", "__divti3"]), &[a, b], result, inst.ty),
            Op::Rem => self.routine(routine(["__umodti3", "__modti3"]), &[a, b], result, inst.ty),
            Op::AddLimited => self.limited_pair(result, a, b, [Two::Add, Two::AddCarry], signed),
            Op::SubLimited => self.limited_pair(result, a, b, [Two::Sub, Two::SubBorrow], signed),
            Op::Shl => self.shift_pair(result, a, b, Shift::Left),
            Op::Shr if signed => self.shift_pair(result, a, b, Shift::RightSigned),
            Op::Shr => self.shift_pair(result, a, b, Shift::Right),
            Op::RotateLeft | Op::RotateRight => self.rotate_pair(result, a, b, inst.op == Op::RotateLeft),
            Op::FunnelLeft | Op::FunnelRight => {
                self.funnel_pair(result, [a, b, inst.words[2]], inst.op == Op::FunnelLeft)
            }
            Op::Min | Op::Max => self.choose_pair(result, a, b, inst.op == Op::Min, less),
            Op::Eq | Op::Ne => {
                self.differ(a, b)?;
                let cond = if inst.op == Op::Eq { Cond::E } else { Cond::NE };
                self.flags = Some((result[0], Test::One(cond)));
                Ok(())
            }
            Op::Lt => {
                self.compare_pair(a, b)?;
                self.flags = Some((result[0], Test::One(less)));
                Ok(())
            }
            Op::Le => {
                self.compare_pair(b, a)?;
                self.flags = Some((result[0], Test::One(less.negated())));
                Ok(())
            }
            Op::Compare => {
                let to = gpr(self.define(result[0])?);
                self.compare_pair(b, a)?;
                ok(isa::setcc_r8(self.target.code(), less, to))?;
                self.compare_pair(a, b)?;
                let c = self.target.code();
                ok(isa::setcc_r8(c, less, SPARE))?;
                two(c, Two::Sub, 1, to, Operand::Register(SPARE))
            }
            Op::CountOnes => self.count_ones_of_pair(result, a),
            Op::LeadingZeros => self.leading_zeros_of_pair(result, a),
            Op::TrailingZeros => self.trailing_zeros_of_pair(result, a),
            Op::SwapBytes | Op::ReverseBits => {
                let [low, high] = self.pair(a);
                for (&piece, from) in result.iter().zip([high, low]) {
                    let to = gpr(self.renew(piece, from)?);
                    if inst.op == Op::SwapBytes {
                        turn_bytes(self.target.code(), 8, to)?;
                    } else {
                        let other = gpr(self.scratch(piece)?);
                        turn_bits(self.target.code(), 8, to, other)?;
                    }
                    self.unlock();
                }
                Ok(())
            }
            Op::IntToFloat => {
                let names = match inst.ty {
                    Type::F32 => ["__floatuntisf", "__floattisf"],
                    _ => ["__floatuntidf", "__floattidf"],
                };
                self.routine(routine(names), &[a], result, inst.ty)
            }
            // The largest and the smallest number for those that do not fit, and 0 for NaN, as Rust demands.
            Op::FloatToInt => {
                let names = match self.body.inst(Value(a)).ty {
                    Type::F32 => ["__fixunssfti", "__fixsfti"],
                    _ => ["__fixunsdfti", "__fixdfti"],
                };
                self.routine(routine(names), &[a], result, inst.ty)
            }
            _ => Err(Skip("an operation on 128 bits")),
        }
    }

    /// Whoever counts bits gets a small number, but of the type of what was counted.
    fn nothing_above(&mut self, result: &[u32]) -> Result {
        for &piece in result.iter().skip(1).filter(|piece| self.plan.pieces[**piece as usize].uses != 0) {
            self.unlock();
            let to = self.define(piece)?;
            self.target.number(Class::General, to, 0)?;
        }
        Ok(())
    }

    fn negate_pair(&mut self, result: &[u32], a: u32) -> Result {
        let [low, high] = self.pair(a);
        let to = gpr(self.renew(result[0], low)?);
        // The carry says whether the lower half is something else than zero.
        ok(isa::neg_r64(self.target.code(), to))?;
        self.unlock();
        let to = gpr(self.renew(result[1], high)?);
        two(self.target.code(), Two::AddCarry, 8, to, Operand::Number(0))?;
        ok(isa::neg_r64(self.target.code(), to))
    }

    fn multiply_pair(&mut self, result: &[u32], a: u32, b: u32) -> Result {
        let ([a, a_high], [b, b_high]) = (self.pair(a), self.pair(b));
        self.bring(b, SPARE.number())?;
        self.claim_with(RAX, a, true)?;
        self.claim(RDX)?;
        let both = bit(RAX) | bit(RDX);
        ok(isa::mul_r64(self.target.code(), SPARE))?;
        // Of a product with an upper half, only the lower half counts.
        for (known, other) in [(None, a_high), (Some(b_high), a)] {
            if let Some(piece) = known {
                self.bring(piece, SPARE.number())?;
            }
            let by = gpr(self.need(other)?);
            let c = self.target.code();
            ok(isa::imul_r64_r64(c, SPARE, by))?;
            two(c, Two::Add, 8, Gpr::RDX, Operand::Register(SPARE))?;
            self.lock_only(both);
        }
        self.put(result[0], RAX);
        self.put(result[1], RDX);
        Ok(())
    }

    /// Places in the frame for a number that grows during this instruction.
    fn places_for_now<const N: usize>(&mut self) -> Result<[Mem; N]> {
        let mut places = [Mem::base(Gpr::RBP, 0); N];
        for place in &mut places {
            *place = Mem::base(Gpr::RBP, self.place_for_now()?);
        }
        Ok(places)
    }

    /// Both halves of `a * b + c + d`, which are two registers each. The sum grows in the frame, so this takes no more
    /// registers than any other product.
    fn multiply_pair_wide(&mut self, result: &[u32], words: [u32; 4], signed: bool) -> Result {
        let [a, b, c, d] = words.map(|value| self.pair(value));
        let sum = self.places_for_now::<4>()?;
        self.claim(RAX)?;
        self.claim(RDX)?;
        for (number, is_first) in [(c, true), (d, false)] {
            self.bring(number[0], RAX)?;
            self.bring(number[1], RDX)?;
            // Above a number is its sign.
            if signed {
                let c = self.target.code();
                ok(isa::mov_r64_r64(c, SPARE, Gpr::RDX))?;
                shift(c, Shift::RightSigned, 8, SPARE, Some(63))?;
            } else {
                self.target.number(Class::General, SPARE.number(), 0)?;
            }
            for (n, from) in [Gpr::RAX, Gpr::RDX, SPARE, SPARE].into_iter().enumerate() {
                let write = match n {
                    _ if is_first => isa::mov_m64_r64,
                    0 => isa::add_m64_r64,
                    _ => isa::adc_m64_r64,
                };
                ok(write(self.target.code(), sum[n], from))?;
            }
        }
        for (n, m) in [(0, 0), (0, 1), (1, 0), (1, 1)] {
            self.bring(a[n], RAX)?;
            self.bring(b[m], SPARE.number())?;
            let c = self.target.code();
            ok(isa::mul_r64(c, SPARE))?;
            ok(isa::add_m64_r64(c, sum[n + m], Gpr::RAX))?;
            ok(isa::adc_m64_r64(c, sum[n + m + 1], Gpr::RDX))?;
            for &above in &sum[n + m + 2..] {
                ok(isa::adc_m64_i8(c, above, 0))?;
            }
        }
        if signed {
            // Without its sign, a number below zero was too large by 2^128, so the product was by that times the other one.
            for (one, other) in [(a, b), (b, a)] {
                self.bring(one[1], SPARE.number())?;
                shift(self.target.code(), Shift::RightSigned, 8, SPARE, Some(63))?;
                self.bring(other[0], RAX)?;
                self.bring(other[1], RDX)?;
                let c = self.target.code();
                two(c, Two::And, 8, Gpr::RAX, Operand::Register(SPARE))?;
                two(c, Two::And, 8, Gpr::RDX, Operand::Register(SPARE))?;
                ok(isa::sub_m64_r64(c, sum[2], Gpr::RAX))?;
                ok(isa::sbb_m64_r64(c, sum[3], Gpr::RDX))?;
            }
        }
        self.put(result[0], RAX);
        self.put(result[1], RDX);
        ok(isa::mov_r64_m64(self.target.code(), Gpr::RAX, sum[0]))?;
        ok(isa::mov_r64_m64(self.target.code(), Gpr::RDX, sum[1]))?;
        for n in [2, 3] {
            self.unlock();
            let to = gpr(self.define(result[n])?);
            ok(isa::mov_r64_m64(self.target.code(), to, sum[n]))?;
        }
        Ok(())
    }

    /// The product as far as it fits, if nothing is carried from one bit to the next: for each bit of `b`, `a` moved up to
    /// it. Not every processor has an instruction for that.
    pub(super) fn multiply_carryless(&mut self, result: &[u32], a: u32, b: u32) -> Result {
        let (a, b) = (self.plan.of(Value(a)), self.plan.of(Value(b)));
        // The upper half of `b` only moves the lower one of `a` to where it counts.
        let (low, by, high) = (a[0], b[0], a.get(1).zip(b.get(1)));
        let steps = [Some((high.map(|(a, _)| *a), by, 0)), high.map(|(_, by)| (None, *by, 1))];
        let sum = self.places_for_now::<2>()?;
        self.claim(RAX)?;
        self.claim(RDX)?;
        self.target.number(Class::General, SPARE.number(), 0)?;
        for place in sum {
            ok(isa::mov_m64_r64(self.target.code(), place, SPARE))?;
        }
        for (high, by, at) in steps.into_iter().flatten() {
            self.bring(low, RAX)?;
            self.bring(by, SPARE.number())?;
            if let Some(high) = high {
                self.bring(high, RDX)?;
            }
            let (again, over) = (self.target.label(), self.target.label());
            self.target.bind(again);
            shift(self.target.code(), Shift::Right, 8, SPARE, Some(1))?;
            self.target.jump_one(Cond::AE, over)?;
            ok(isa::xor_m64_r64(self.target.code(), sum[at], Gpr::RAX))?;
            if high.is_some() {
                ok(isa::xor_m64_r64(self.target.code(), sum[at + 1], Gpr::RDX))?;
            }
            self.target.bind(over);
            let c = self.target.code();
            two(c, Two::Add, 8, Gpr::RAX, Operand::Register(Gpr::RAX))?;
            if high.is_some() {
                two(c, Two::AddCarry, 8, Gpr::RDX, Operand::Register(Gpr::RDX))?;
            }
            // Above a small number there may be anything. It only counts for what is above the result.
            ok(isa::test_r64_r64(c, SPARE, SPARE))?;
            self.target.jump_one(Cond::NE, again)?;
        }
        for (&piece, (to, from)) in result.iter().zip([RAX, RDX].into_iter().zip(sum)) {
            self.put(piece, to);
            ok(isa::mov_r64_m64(self.target.code(), gpr(to), from))?;
        }
        Ok(())
    }

    /// The lower half of the product, and when the whole one does not fit.
    fn multiply_pair_over(&mut self, result: &[u32], a: u32, b: u32, signed: bool) -> Result<Test> {
        let name = if signed { "__muloti4" } else { "__rust_u128_mulo" };
        let over = self.place_for_now()?;
        self.routine(Callee::Filling(Symbol::Runtime(name), over), &[a, b], result, Type::I128)?;
        let c = self.target.code();
        ok(isa::mov_r32_m32(c, SPARE, Mem::base(Gpr::RBP, over)))?;
        ok(isa::test_r64_r64(c, SPARE, SPARE))?;
        Ok(Test::One(Cond::NE))
    }

    /// The sum or the difference, or the nearest number that fits.
    fn limited_pair(&mut self, result: &[u32], a: u32, b: u32, ops: [Two; 2], signed: bool) -> Result {
        let (a, b) = (self.pair(a), self.pair(b));
        let mut to = [0; 2];
        for n in 0..2 {
            let by = self.operand(b[n], 8)?;
            to[n] = self.renew(result[n], a[n])?;
            two(self.target.code(), ops[n], 8, gpr(to[n]), by)?;
            self.lock_only(bit(to[0]) | bit(to[n]));
        }
        let [low, high] = to.map(gpr);
        let fits = self.target.label();
        if signed {
            self.target.jump_one(Cond::NO, fits)?;
            // The sign is the wrong one, so the limit is the one on the other side.
            let c = self.target.code();
            ok(isa::mov_r64_r64(c, low, high))?;
            shift(c, Shift::RightSigned, 8, low, Some(63))?;
            ok(isa::mov_r64_r64(c, high, low))?;
            with_mask(c, Two::Xor, 8, high, 1 << 63)?;
        } else {
            self.target.jump_one(Cond::AE, fits)?;
            for to in to {
                self.target.number(Class::General, to, if ops[0] == Two::Add { u64::MAX } else { 0 })?;
            }
        }
        self.target.bind(fits);
        Ok(())
    }

    // ---------------------------------------------------------------- comparisons

    /// Compares two numbers. The flags then say whether the first one is less, and nothing else.
    fn compare_pair(&mut self, a: u32, b: u32) -> Result {
        let ([a, a_high], [b, b_high]) = (self.pair(a), self.pair(b));
        self.bring(a_high, SPARE.number())?;
        self.briefly(|walk| {
            let by = walk.operand(b, 8)?;
            let of = gpr(walk.need(a)?);
            two(walk.target.code(), Two::Compare, 8, of, by)
        })?;
        // What moves values leaves the flags alone.
        self.briefly(|walk| {
            let by = walk.operand(b_high, 8)?;
            two(walk.target.code(), Two::SubBorrow, 8, SPARE, by)
        })
    }

    /// The flags then say whether two numbers are equal.
    fn differ(&mut self, a: u32, b: u32) -> Result {
        let ([a, a_high], [b, b_high]) = (self.pair(a), self.pair(b));
        self.bring(a, SPARE.number())?;
        let by = self.operand(b, 8)?;
        two(self.target.code(), Two::Xor, 8, SPARE, by)?;
        self.unlock();
        let other = self.scratch(a_high)?;
        self.bring(a_high, other)?;
        let by = self.operand(b_high, 8)?;
        two(self.target.code(), Two::Xor, 8, gpr(other), by)?;
        two(self.target.code(), Two::Or, 8, gpr(other), Operand::Register(SPARE))
    }

    fn choose_pair(&mut self, result: &[u32], a: u32, b: u32, is_least: bool, less: Cond) -> Result {
        if is_least { self.compare_pair(b, a) } else { self.compare_pair(a, b) }?;
        for ((&piece, a), b) in result.iter().zip(self.pair(a)).zip(self.pair(b)) {
            let by = gpr(self.need(b)?);
            let to = gpr(self.renew(piece, a)?);
            ok(isa::cmovcc_r64_r64(self.target.code(), less, to, by))?;
            self.unlock();
        }
        Ok(())
    }

    // ---------------------------------------------------------------- shifts

    pub(super) fn shift_pair(&mut self, result: &[u32], a: u32, b: u32, op: Shift) -> Result {
        let (from, by, to_left) = (self.pair(a), self.one(b), op == Shift::Left);
        // The half that bits move out of, and the one that they move into.
        let [out, into] = if to_left { [0, 1] } else { [1, 0] };
        if let How::Number(by) = self.piece(by).how {
            let by = (by % 128) as u8;
            if by < 64 {
                let next = gpr(self.need(from[out])?);
                let to = gpr(self.renew(result[into], from[into])?);
                move_in(self.target.code(), to_left, to, next, Some(by))?;
                self.unlock();
                let to = gpr(self.renew(result[out], from[out])?);
                return shift(self.target.code(), op, 8, to, Some(by));
            }
            if self.piece(result[out]).uses != 0 {
                let to = self.define(result[out])?;
                if op == Shift::RightSigned {
                    self.bring(from[out], to)?;
                    shift(self.target.code(), op, 8, gpr(to), Some(63))?;
                } else {
                    self.target.number(Class::General, to, 0)?;
                }
                self.unlock();
            }
            let to = gpr(self.renew(result[into], from[out])?);
            return shift(self.target.code(), op, 8, to, Some(by - 64));
        }
        self.claim_with(RCX, by, from.contains(&by))?;
        let near = gpr(self.renew(result[out], from[out])?);
        let far = gpr(self.renew(result[into], from[into])?);
        let c = self.target.code();
        // The processor takes the distance modulo 64. If it is larger, everything moves by one half more.
        move_in(c, to_left, far, near, None)?;
        shift(c, op, 8, near, None)?;
        if op == Shift::RightSigned {
            ok(isa::mov_r64_r64(c, SPARE, near))?;
            shift(c, op, 8, SPARE, Some(63))?;
        } else {
            ok(isa::mov_r32_u32(c, SPARE, 0))?;
        }
        two(c, Two::And, 4, Gpr::RCX, Operand::Number(64))?;
        ok(isa::cmovcc_r64_r64(c, Cond::NE, far, near))?;
        ok(isa::cmovcc_r64_r64(c, Cond::NE, near, SPARE))
    }

    fn rotate_pair(&mut self, result: &[u32], a: u32, b: u32, to_left: bool) -> Result {
        let (mut from, by) = (self.pair(a), self.one(b));
        let known = if let How::Number(by) = self.piece(by).how {
            if by % 128 >= 64 {
                from.swap(0, 1);
            }
            Some((by % 64) as u8)
        } else {
            self.claim_with(RCX, by, from.contains(&by))?;
            None
        };
        let low = gpr(self.renew(result[0], from[0])?);
        let high = gpr(self.renew(result[1], from[1])?);
        let (first, second) = if to_left { (high, low) } else { (low, high) };
        let c = self.target.code();
        if known != Some(0) {
            ok(isa::mov_r64_r64(c, SPARE, first))?;
            move_in(c, to_left, first, second, known)?;
            move_in(c, to_left, second, SPARE, known)?;
        }
        if known.is_none() {
            // If the distance is larger than a half, the halves change places.
            ok(isa::mov_r64_r64(c, SPARE, low))?;
            two(c, Two::And, 4, Gpr::RCX, Operand::Number(64))?;
            ok(isa::cmovcc_r64_r64(c, Cond::NE, low, high))?;
            ok(isa::cmovcc_r64_r64(c, Cond::NE, high, SPARE))?;
        }
        Ok(())
    }

    /// One half of 256 bits, which are `a` and then `b`, after a shift by less than 128.
    fn funnel_pair(&mut self, result: &[u32], [a, b, by]: [u32; 3], to_left: bool) -> Result {
        if a == b {
            return self.rotate_pair(result, a, by, to_left);
        }
        let ([a_low, a_high], [b_low, b_high], by) = (self.pair(a), self.pair(b), self.one(by));
        // In the order in which bits move in, from the end that the result begins with.
        let (mut row, [first, second]) = if to_left {
            ([a_high, a_low, b_high, b_low], [result[1], result[0]])
        } else {
            ([b_low, b_high, a_low, a_high], [result[0], result[1]])
        };
        if let How::Number(by) = self.piece(by).how {
            if by % 128 >= 64 {
                row.rotate_left(1);
            }
            let by = (by % 64) as u8;
            for (piece, [from, next]) in [(first, [row[0], row[1]]), (second, [row[1], row[2]])] {
                let to = gpr(self.renew(piece, from)?);
                if by != 0 {
                    let next = gpr(self.need(next)?);
                    move_in(self.target.code(), to_left, to, next, Some(by))?;
                }
                self.unlock();
            }
            return Ok(());
        }
        self.claim_with(RCX, by, row.contains(&by))?;
        let c = self.target.code();
        ok(isa::mov_r32_r32(c, SPARE, Gpr::RCX))?;
        two(c, Two::And, 4, SPARE, Operand::Number(64))?;
        // If the distance is larger than a half, everything begins one half later. Nothing here changes the flags.
        let to = self.renew(first, row[0])?;
        let next = self.renew(second, row[1])?;
        let [one, other] = [to, next].map(gpr);
        ok(isa::cmovcc_r64_r64(self.target.code(), Cond::NE, one, other))?;
        let kept = bit(RCX) | bit(to) | bit(next);
        let last = gpr(self.need(row[2])?);
        let c = self.target.code();
        ok(isa::cmovcc_r64_r64(c, Cond::NE, other, last))?;
        ok(isa::mov_r64_r64(c, SPARE, last))?;
        self.lock_only(kept);
        let last = gpr(self.need(row[3])?);
        let c = self.target.code();
        ok(isa::cmovcc_r64_r64(c, Cond::NE, SPARE, last))?;
        move_in(c, to_left, one, other, None)?;
        move_in(c, to_left, other, SPARE, None)
    }

    // ---------------------------------------------------------------- single bits

    fn count_ones_of_pair(&mut self, result: &[u32], a: u32) -> Result {
        let halves = self.pair(a);
        let to = self.define(result[0])?;
        let [part, other] = [self.scratch(result[0])?, self.scratch(result[0])?];
        for (half, into) in halves.into_iter().zip([to, part]) {
            self.bring(half, into)?;
            add_up_bits(self.target.code(), 8, gpr(into), gpr(other))?;
        }
        two(self.target.code(), Two::Add, 4, gpr(to), Operand::Register(gpr(part)))?;
        self.nothing_above(result)
    }

    /// `bsr` says where the highest one is, and tells if there is none.
    fn leading_zeros_of_pair(&mut self, result: &[u32], a: u32) -> Result {
        let [low, high] = self.pair(a);
        let to = self.define(result[0])?;
        let from = gpr(self.need(low)?);
        let c = self.target.code();
        ok(isa::bsr_r64_r64(c, gpr(to), from))?;
        ok(isa::mov_r64_i32(c, SPARE, -1))?;
        ok(isa::cmovcc_r64_r64(c, Cond::E, gpr(to), SPARE))?;
        self.lock_only(bit(to));
        let from = gpr(self.need(high)?);
        let c = self.target.code();
        ok(isa::bsr_r64_r64(c, SPARE, from))?;
        ok(isa::lea_r64_mem(c, SPARE, Mem::base(SPARE, 64)))?;
        ok(isa::cmovcc_r64_r64(c, Cond::NE, gpr(to), SPARE))?;
        ok(isa::neg_r64(c, gpr(to)))?;
        two(c, Two::Add, 4, gpr(to), Operand::Number(127))?;
        self.nothing_above(result)
    }

    fn trailing_zeros_of_pair(&mut self, result: &[u32], a: u32) -> Result {
        let [low, high] = self.pair(a);
        let to = self.define(result[0])?;
        let from = gpr(self.need(high)?);
        let c = self.target.code();
        ok(isa::bsf_r64_r64(c, gpr(to), from))?;
        ok(isa::mov_r32_u32(c, SPARE, 64))?;
        ok(isa::cmovcc_r64_r64(c, Cond::E, gpr(to), SPARE))?;
        ok(isa::lea_r64_mem(c, SPARE, Mem::base(gpr(to), 64)))?;
        self.lock_only(bit(to));
        let from = gpr(self.need(low)?);
        let c = self.target.code();
        ok(isa::bsf_r64_r64(c, gpr(to), from))?;
        ok(isa::cmovcc_r64_r64(c, Cond::E, gpr(to), SPARE))?;
        self.nothing_above(result)
    }
}
