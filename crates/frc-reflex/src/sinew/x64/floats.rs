//! Floats of 32 and 64 bits.
//!
//! Every x86-64 has SSE2, but not the instruction that rounds, so rounding goes through an integer. The register for the
//! control of rounding always says "to the nearest, and to the even one of two", as Rust demands.

use super::*;

/// Arithmetic with two floats: for 4 bytes, and for 8.
type Pair = [fn(&mut Code, Xmm, Xmm) -> std::result::Result<(), Refused>; 2];

const ADD: Pair = [isa::addss_x_x, isa::addsd_x_x];
const SUB: Pair = [isa::subss_x_x, isa::subsd_x_x];
const MUL: Pair = [isa::mulss_x_x, isa::mulsd_x_x];
const DIV: Pair = [isa::divss_x_x, isa::divsd_x_x];
const SQRT: Pair = [isa::sqrtss_x_x, isa::sqrtsd_x_x];
const LEAST: Pair = [isa::minss_x_x, isa::minsd_x_x];
const MOST: Pair = [isa::maxss_x_x, isa::maxsd_x_x];
/// Its flags say how the first one stands to the second one. If one of them is NaN, `P`, `E` and `B` hold.
const COMPARE: Pair = [isa::ucomiss_x_x, isa::ucomisd_x_x];
/// To a float with 8 bytes, or to one with 4.
const CONVERT: Pair = [isa::cvtsd2ss_x_x, isa::cvtss2sd_x_x];

/// Which integer near a float is meant.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum To {
    Down,
    Up,
    Zero,
    /// The nearest one, and of two the one further away from zero.
    Near,
    /// The nearest one, and of two the even one.
    Even,
}

/// What a float of this size looks like.
struct Shape {
    bytes: u8,
    sign: u64,
    /// The largest float below a half.
    half: u64,
    /// By how much to shift a float without its sign, so that only the exponent is left.
    exponent: u8,
    /// The exponent from which on every float is an integer. Infinity and NaN have a larger one.
    whole: i32,
}

const F32: Shape = Shape { bytes: 4, sign: 1 << 31, half: 0x3eff_ffff, exponent: 24, whole: 127 + 23 };
const F64: Shape = Shape { bytes: 8, sign: 1 << 63, half: 0x3fdf_ffff_ffff_ffff, exponent: 53, whole: 1023 + 52 };

fn op(c: &mut Code, op: Pair, bytes: u8, to: Xmm, by: Xmm) -> Result {
    ok(op[usize::from(bytes == 8)](c, to, by))
}

/// The bits of a float.
pub(super) fn bits_of(c: &mut Code, bytes: u8, to: Gpr, from: Xmm) -> Result {
    ok(if bytes == 8 { isa::movq_r64_x(c, to, from) } else { isa::movd_r32_x(c, to, from) })
}

/// The integer towards zero, in 64 bits. The one below all others if it does not fit.
fn cut(c: &mut Code, bytes: u8, to: Gpr, from: Xmm) -> Result {
    ok(if bytes == 8 { isa::cvttsd2si_r64_x(c, to, from) } else { isa::cvttss2si_r64_x(c, to, from) })
}

impl Walk64<'_, '_> {
    /// What a float of the type of this value looks like.
    fn float(&self, value: u32) -> Result<Shape> {
        match self.body.inst(Value(value)).ty {
            Type::F32 => Ok(F32),
            Type::F64 => Ok(F64),
            _ => Err(Skip("an operation on lanes")),
        }
    }

    /// Puts bits into the spare register for vectors. The other spare register does not keep what is in it.
    fn spare_bits(&mut self, bits: u64) -> Result<Xmm> {
        self.target.number(Class::Vector, SPARE_VECTOR, bits)?;
        Ok(xmm(SPARE_VECTOR))
    }

    /// A float from an integer with 64 bits and a sign.
    fn float_from(&mut self, bytes: u8, to: Xmm, from: Gpr) -> Result {
        let c = self.target.code();
        // The upper part of the register would stay, so the instruction would wait for whoever wrote that.
        ok(isa::xorps_x_x(c, to, to))?;
        ok(if bytes == 8 { isa::cvtsi2sd_x_r64(c, to, from) } else { isa::cvtsi2ss_x_r64(c, to, from) })
    }

    pub(super) fn float_arithmetic(&mut self, result: u32, what: Op, a: u32, b: u32) -> Result {
        let bytes = self.float(a)?.bytes;
        let (mut a, mut b) = (self.one(a), self.one(b));
        let (pair, turns) = match what {
            Op::FloatAdd => (ADD, true),
            Op::FloatSub => (SUB, false),
            Op::FloatMul => (MUL, true),
            _ => (DIV, false),
        };
        if turns && !self.ends(a) && self.ends(b) {
            (a, b) = (b, a);
        }
        let by = xmm(self.need(b)?);
        let to = xmm(self.renew(result, a)?);
        op(self.target.code(), pair, bytes, to, by)
    }

    /// `a * b + c`, rounded twice.
    pub(super) fn multiply_add(&mut self, result: u32, [a, b, c]: [u32; 3]) -> Result {
        let bytes = self.float(a)?.bytes;
        // The product may take the place of a factor, but not if that is added as well.
        let (a, b) = if a == c { (b, a) } else { (a, b) };
        let by = xmm(self.need(self.one(b))?);
        let to = self.renew(result, self.one(a))?;
        op(self.target.code(), MUL, bytes, xmm(to), by)?;
        // The factors are not needed any more, and there may be only three registers.
        self.lock_only(bit(to));
        let more = xmm(self.need(self.one(c))?);
        op(self.target.code(), ADD, bytes, xmm(to), more)
    }

    pub(super) fn square_root(&mut self, result: u32, a: u32) -> Result {
        let bytes = self.float(a)?.bytes;
        let (to, from) = self.follow(result, self.one(a))?;
        // From itself first, for the same reason as in `float_from`.
        self.target.copy(Class::Vector, to, from)?;
        op(self.target.code(), SQRT, bytes, xmm(to), xmm(to))
    }

    pub(super) fn sign(&mut self, result: u32, what: Op, a: u32) -> Result {
        let sign = self.float(a)?.sign;
        let to = xmm(self.renew(result, self.one(a))?);
        if what == Op::FloatNeg {
            let mask = self.spare_bits(sign)?;
            return ok(isa::xorps_x_x(self.target.code(), to, mask));
        }
        let mask = self.spare_bits(sign - 1)?;
        ok(isa::andps_x_x(self.target.code(), to, mask))
    }

    pub(super) fn copy_sign(&mut self, result: u32, a: u32, b: u32) -> Result {
        let sign = self.float(a)?.sign;
        let from = xmm(self.need(self.one(b))?);
        let to = xmm(self.renew(result, self.one(a))?);
        let mask = self.spare_bits(sign - 1)?;
        let c = self.target.code();
        ok(isa::andps_x_x(c, to, mask))?;
        ok(isa::andnps_x_x(c, mask, from))?;
        ok(isa::orps_x_x(c, to, mask))
    }

    pub(super) fn compare_floats(&mut self, result: u32, what: Op, a: u32, b: u32) -> Result {
        let bytes = self.float(a)?.bytes;
        // `B` also holds if one of them is NaN, so the question is whether the second one is larger.
        let (a, b) = if matches!(what, Op::FloatLt | Op::FloatLe) { (b, a) } else { (a, b) };
        let test = match what {
            Op::FloatEq => Test::Both(Cond::E, Cond::NP),
            Op::FloatNe => Test::Either(Cond::NE, Cond::P),
            Op::FloatLt => Test::One(Cond::A),
            _ => Test::One(Cond::AE),
        };
        let a = xmm(self.need(self.one(a))?);
        let b = xmm(self.need(self.one(b))?);
        op(self.target.code(), COMPARE, bytes, a, b)?;
        self.flags = Some((result, test));
        Ok(())
    }

    /// The smaller or the larger one. If one of them is NaN, the other one.
    pub(super) fn choose_number(&mut self, result: u32, a: u32, b: u32, least: bool) -> Result {
        let bytes = self.float(a)?.bytes;
        let a = xmm(self.need(self.one(a))?);
        let to = self.renew(result, self.one(b))?;
        let over = self.target.label();
        self.target.copy(Class::Vector, SPARE_VECTOR, to)?;
        // If one of them is NaN, the instruction gives its second operand. That is wrong only if that is NaN.
        op(self.target.code(), if least { LEAST } else { MOST }, bytes, xmm(to), a)?;
        op(self.target.code(), COMPARE, bytes, a, a)?;
        self.target.jump_one(Cond::NP, over)?;
        self.target.copy(Class::Vector, to, SPARE_VECTOR)?;
        self.target.bind(over);
        Ok(())
    }

    /// The smaller or the larger one, where -0 is smaller than 0. NaN if one of them is.
    pub(super) fn choose_float(&mut self, result: u32, a: u32, b: u32, least: bool) -> Result {
        let bytes = self.float(a)?.bytes;
        let by = xmm(self.need(self.one(b))?);
        let to = xmm(self.renew(result, self.one(a))?);
        let [nan, equal, done] = [(); 3].map(|()| self.target.label());
        op(self.target.code(), COMPARE, bytes, to, by)?;
        self.target.jump_one(Cond::P, nan)?;
        self.target.jump_one(Cond::E, equal)?;
        op(self.target.code(), if least { LEAST } else { MOST }, bytes, to, by)?;
        self.target.jump(done)?;
        self.target.bind(equal);
        // If they are not both zero, they have the same bits.
        let c = self.target.code();
        ok(if least { isa::orps_x_x(c, to, by) } else { isa::andps_x_x(c, to, by) })?;
        self.target.jump(done)?;
        self.target.bind(nan);
        op(self.target.code(), ADD, bytes, to, by)?;
        self.target.bind(done);
        Ok(())
    }

    /// The integer in this direction, with the sign of the float.
    pub(super) fn integral(&mut self, result: u32, a: u32, way: To) -> Result {
        let Shape { bytes, sign, half, exponent, whole } = self.float(a)?;
        let from = self.need(self.one(a))?;
        let to = self.define(result)?;
        let done = self.target.label();
        self.target.copy(Class::Vector, to, from)?;
        let (to, from) = (xmm(to), xmm(from));
        let c = self.target.code();
        let wide = bytes.max(4);
        bits_of(c, bytes, SPARE, from)?;
        two(c, Two::Add, wide, SPARE, Operand::Register(SPARE))?;
        shift(c, Shift::Right, wide, SPARE, Some(exponent))?;
        two(c, Two::Compare, 4, SPARE, Operand::Number(whole))?;
        self.target.jump_one(Cond::AE, done)?;

        // From here on, it fits into 64 bits. The sign alone comes first, for a result of -0.
        let mask = self.spare_bits(sign)?;
        ok(isa::andps_x_x(self.target.code(), to, mask))?;
        let spare = xmm(SPARE_VECTOR);
        match way {
            To::Near => {
                let half = self.spare_bits(half)?;
                let c = self.target.code();
                ok(isa::orps_x_x(c, half, to))?;
                op(c, ADD, bytes, half, from)?;
                cut(c, bytes, SPARE, half)?;
            }
            To::Even => {
                let c = self.target.code();
                ok(if bytes == 8 { isa::cvtsd2si_r64_x(c, SPARE, from) } else { isa::cvtss2si_r64_x(c, SPARE, from) })?;
            }
            To::Down | To::Up | To::Zero => cut(self.target.code(), bytes, SPARE, from)?,
        }
        self.float_from(bytes, spare, SPARE)?;
        if matches!(way, To::Down | To::Up) {
            // Towards zero may have been the wrong way.
            let is_right = self.target.label();
            op(self.target.code(), COMPARE, bytes, spare, from)?;
            self.target.jump_one(if way == To::Down { Cond::BE } else { Cond::AE }, is_right)?;
            // One less or one more. The integer is still there.
            let c = self.target.code();
            two(c, Two::Add, 8, SPARE, Operand::Number(if way == To::Down { -1 } else { 1 }))?;
            self.float_from(bytes, spare, SPARE)?;
            self.target.bind(is_right);
        }
        ok(isa::orps_x_x(self.target.code(), to, spare))?;
        self.target.bind(done);
        Ok(())
    }

    pub(super) fn resize(&mut self, result: u32, a: u32) -> Result {
        let bytes = self.float(a)?.bytes;
        let (to, from) = self.follow(result, self.one(a))?;
        self.target.copy(Class::Vector, to, from)?;
        op(self.target.code(), CONVERT, 12 - bytes, xmm(to), xmm(to))
    }

    pub(super) fn int_to_float(&mut self, result: u32, ty: Type, a: u32, signed: bool) -> Result {
        self.whole(a)?;
        let bytes = self.bytes(a);
        let float = if ty == Type::F32 { 4 } else { 8 };
        let from = self.one(a);
        self.bring(from, SPARE.number())?;
        let to = xmm(self.define(result)?);
        if bytes < 8 {
            extend(self.target.code(), SPARE, SPARE, bytes, signed)?;
        }
        if signed || bytes < 8 {
            return self.float_from(float, to, SPARE);
        }
        // The upper half of the numbers looks as if they were below zero. Half of such a number fits, and if a one is lost
        // by that, the last bit says so, since it decides how to round.
        let half = gpr(self.scratch(from)?);
        let [large, done] = [(); 2].map(|()| self.target.label());
        ok(isa::test_r64_r64(self.target.code(), SPARE, SPARE))?;
        self.target.jump_one(Cond::S, large)?;
        self.float_from(float, to, SPARE)?;
        self.target.jump(done)?;
        self.target.bind(large);
        let c = self.target.code();
        ok(isa::mov_r64_r64(c, half, SPARE))?;
        shift(c, Shift::Right, 8, half, Some(1))?;
        two(c, Two::And, 4, SPARE, Operand::Number(1))?;
        two(c, Two::Or, 8, half, Operand::Register(SPARE))?;
        self.float_from(float, to, half)?;
        op(self.target.code(), ADD, float, to, to)?;
        self.target.bind(done);
        Ok(())
    }

    /// The integer towards zero, or the nearest one that there is. 0 for NaN. If `fits`, there is nothing to look after.
    pub(super) fn float_to_int(&mut self, result: u32, ty: Type, a: u32, signed: bool, fits: bool) -> Result {
        let float = self.float(a)?.bytes;
        let Some(bytes @ 1..=8) = ty.bytes().map(|bytes| bytes as u8) else {
            return Err(Skip("an operation on 128 bits"));
        };
        let from = xmm(self.need(self.one(a))?);
        let to = gpr(self.define(result)?);
        if fits && (signed || bytes < 8) {
            return cut(self.target.code(), float, to, from);
        }
        if bytes < 8 {
            // All limits are floats with 8 bytes, so the float moves between them first.
            let bits = 8 * u32::from(bytes) - u32::from(signed);
            let (least, most) = (if signed { -((1_u64 << bits) as f64) } else { 0.0 }, ((1_u64 << bits) - 1) as f64);
            let limited = self.scratch(self.one(a))?;
            self.target.number(Class::Vector, limited, most.to_bits())?;
            let (limited, spare) = (xmm(limited), xmm(SPARE_VECTOR));
            let c = self.target.code();
            ok(if float == 8 { isa::movaps_x_x(c, spare, from) } else { isa::cvtss2sd_x_x(c, spare, from) })?;
            // Both give their second operand if one of them is NaN, so that arrives here.
            ok(isa::minsd_x_x(c, limited, spare))?;
            let spare = self.spare_bits(least.to_bits())?;
            let c = self.target.code();
            ok(isa::maxsd_x_x(c, spare, limited))?;
            // For NaN, only the highest of 64 bits is set, and all that belong to the result are 0.
            return cut(c, 8, to, spare);
        }
        let number = |walk: &mut Self, number: u64| walk.target.number(Class::General, to.number(), number);
        let done = self.target.label();
        if signed {
            cut(self.target.code(), float, to, from)?;
            // Only one number less than 1 is too large then.
            two(self.target.code(), Two::Compare, 8, to, Operand::Number(1))?;
            self.target.jump_one(Cond::NO, done)?;
            let zero = self.spare_bits(0)?;
            op(self.target.code(), COMPARE, float, from, zero)?;
            // Below zero, the smallest number is right.
            let is_nan = self.target.label();
            self.target.jump_one(Cond::P, is_nan)?;
            self.target.jump_one(Cond::B, done)?;
            number(self, i64::MAX as u64)?;
            self.target.jump(done)?;
            self.target.bind(is_nan);
            number(self, 0)?;
            self.target.bind(done);
            return Ok(());
        }
        let [large, most] = [(); 2].map(|()| self.target.label());
        let limit = self.spare_bits(if float == 8 { (1023 + 63) << 52 } else { (127 + 63) << 23 })?;
        op(self.target.code(), COMPARE, float, from, limit)?;
        self.target.jump_one(Cond::AE, large)?;
        cut(self.target.code(), float, to, from)?;
        ok(isa::test_r64_r64(self.target.code(), to, to))?;
        self.target.jump_one(Cond::NS, done)?;
        number(self, 0)?;
        self.target.jump(done)?;
        self.target.bind(large);
        // How far it is above the limit, but below zero, because only the limit may change. Without an overflow, that is
        // everything but the highest bit.
        op(self.target.code(), SUB, float, limit, from)?;
        cut(self.target.code(), float, to, limit)?;
        ok(isa::neg_r64(self.target.code(), to))?;
        self.target.jump_one(Cond::O, most)?;
        let c = self.target.code();
        ok(isa::movabs_r64_i64(c, SPARE, i64::MIN))?;
        two(c, Two::Or, 8, to, Operand::Register(SPARE))?;
        self.target.jump(done)?;
        self.target.bind(most);
        number(self, u64::MAX)?;
        self.target.bind(done);
        Ok(())
    }
}
