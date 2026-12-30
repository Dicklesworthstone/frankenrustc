//! Floats of 16 to 128 bits, computed with integers. So results are the same on every machine, and there is something to
//! compare the processor's own floats with.
//!
//! Every result is the exact one, rounded once to the nearest float, and to the even one of two (IEEE 754). Every NaN that
//! is computed has the same bits. What only moves a float or changes its sign keeps the bits of a NaN.

use std::cmp::Ordering;

use super::ints::product;
use crate::types::Scalar;

/// A float type.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Float {
    bits: u32,
    /// How many of them are behind the point.
    fraction: u32,
}

/// What a float says.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Number {
    Nan,
    Infinite { minus: bool },
    Finite(Finite),
}

/// `size` times two to the power of `power`. Zero has a sign as well.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Finite {
    minus: bool,
    size: Wide,
    power: i32,
}

/// How to get rid of what is behind the point.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum To {
    Zero,
    Down,
    Up,
    /// The nearest integer. Halves go away from zero.
    Near,
    /// The nearest integer. Halves go to the even one.
    Even,
}

impl Float {
    /// Nothing for a scalar that is no float.
    pub fn of(scalar: Scalar) -> Option<Float> {
        let (bits, fraction) = match scalar {
            Scalar::F16 => (16, 10),
            Scalar::F32 => (32, 23),
            Scalar::F64 => (64, 52),
            Scalar::F128 => (128, 112),
            _ => return None,
        };
        Some(Float { bits, fraction })
    }

    fn sign(self) -> u128 {
        1 << (self.bits - 1)
    }

    /// The exponent of infinity and NaN, as it stands in the bits.
    fn most(self) -> u32 {
        (1 << (self.bits - 1 - self.fraction)) - 1
    }

    fn infinity(self) -> u128 {
        u128::from(self.most()) << self.fraction
    }

    fn nan(self) -> u128 {
        self.infinity() | 1 << (self.fraction - 1)
    }

    /// The power of the last bit in the smallest floats.
    fn least_power(self) -> i32 {
        1 - (self.most() / 2) as i32 - self.fraction as i32
    }

    pub fn is_nan(self, a: u128) -> bool {
        a & !self.sign() > self.infinity()
    }

    /// Neither infinite nor NaN.
    pub fn is_finite(self, a: u128) -> bool {
        a & !self.sign() < self.infinity()
    }

    fn open(self, bits: u128) -> Number {
        let minus = bits & self.sign() != 0;
        let (exponent, fraction) = ((bits & !self.sign()) >> self.fraction, bits & ((1 << self.fraction) - 1));
        if exponent == u128::from(self.most()) {
            return if fraction == 0 { Number::Infinite { minus } } else { Number::Nan };
        }
        // The first bit of all but the smallest floats is not written down.
        let first = if exponent == 0 { 0 } else { 1 << self.fraction };
        let power = self.least_power() + exponent.max(1) as i32 - 1;
        Number::Finite(Finite { minus, size: Wide::from(first | fraction), power })
    }

    fn close(self, number: Number) -> u128 {
        let signed = |minus, bits| if minus { self.sign() | bits } else { bits };
        match number {
            Number::Nan => self.nan(),
            Number::Infinite { minus } => signed(minus, self.infinity()),
            Number::Finite(finite) => signed(finite.minus, self.round(finite)),
        }
    }

    /// The bits of the nearest float, without the sign.
    fn round(self, Finite { size, power, .. }: Finite) -> u128 {
        if size == Wide::ZERO {
            return 0;
        }
        // The power that the last bit gets, so that there are as many bits as fit.
        let last = (power + size.count() as i32 - self.fraction as i32 - 1).max(self.least_power());
        let kept = match u32::try_from(last - power) {
            Ok(dropped) => {
                let (kept, rest) = size.split(dropped);
                kept + u128::from(match rest {
                    Rest::Less => false,
                    Rest::Half => kept & 1 == 1,
                    Rest::More => true,
                })
            }
            Err(_) => size.low << (power - last),
        };
        // Without a first bit, it is one of the smallest floats. If rounding gave one bit more, that counts up the exponent.
        let exponent = (last - self.least_power()) as u128;
        let bits = (exponent << self.fraction) + kept;
        bits.min(self.infinity())
    }

    fn two(self, a: u128, b: u128, f: impl Fn(Number, Number) -> Number) -> u128 {
        self.close(f(self.open(a), self.open(b)))
    }

    pub fn add(self, a: u128, b: u128) -> u128 {
        self.two(a, b, Number::add)
    }

    pub fn sub(self, a: u128, b: u128) -> u128 {
        self.add(a, self.neg(b))
    }

    pub fn mul(self, a: u128, b: u128) -> u128 {
        self.two(a, b, Number::mul)
    }

    pub fn mul_add(self, a: u128, b: u128, c: u128) -> u128 {
        self.close(self.open(a).mul(self.open(b)).add(self.open(c)))
    }

    pub fn div(self, a: u128, b: u128) -> u128 {
        self.two(a, b, |a, b| {
            let minus = a.is_minus() != b.is_minus();
            match (a, b) {
                (Number::Nan, _) | (_, Number::Nan) | (Number::Infinite { .. }, Number::Infinite { .. }) => Number::Nan,
                (Number::Infinite { .. }, _) => Number::Infinite { minus },
                (_, Number::Infinite { .. }) => Number::Finite(Finite { minus, size: Wide::ZERO, power: 0 }),
                (Number::Finite(a), Number::Finite(b)) if b.size == Wide::ZERO => match a.size {
                    Wide::ZERO => Number::Nan,
                    _ => Number::Infinite { minus },
                },
                (Number::Finite(a), Number::Finite(b)) if a.size != Wide::ZERO => {
                    // Two bits more than a float has. The last one says whether there is a remainder.
                    let shift = (b.size.count() + self.fraction + 4).saturating_sub(a.size.count());
                    let size = a.size.shl(shift).divide(b.size.low);
                    Number::Finite(Finite { minus, size, power: a.power - b.power - shift as i32 })
                }
                (Number::Finite(a), _) => Number::Finite(Finite { minus, ..a }),
            }
        })
    }

    /// What is left of `a` after taking away `b` as often as possible. It has the sign of `a`.
    pub fn rem(self, a: u128, b: u128) -> u128 {
        self.two(a, b, |a, b| {
            let (x, y) = match (a, b) {
                (Number::Finite(x), Number::Finite(y)) if y.size != Wide::ZERO => (x, y),
                (Number::Finite(_), Number::Infinite { .. }) => return a,
                _ => return Number::Nan,
            };
            let mut by = y.size.low;
            let mut rest = x.size.low;
            let mut power = x.power;
            if x.power < y.power {
                let shift = (y.power - x.power) as u32;
                if shift + y.size.count() > x.size.count() {
                    return a;
                }
                by <<= shift;
                rest %= by;
            } else {
                rest %= by;
                while power > y.power {
                    // A float has at most 113 bits, so there is room for 15 more.
                    let shift = (power - y.power).min(15);
                    rest = (rest << shift) % by;
                    power -= shift;
                }
            }
            Number::Finite(Finite { size: Wide::from(rest), power, ..x })
        })
    }

    pub fn sqrt(self, a: u128) -> u128 {
        self.close(match self.open(a) {
            Number::Finite(a) if a.size == Wide::ZERO => Number::Finite(a),
            Number::Finite(a) if !a.minus => {
                // The root has half as many bits. The power has to be even.
                let shift = (2 * self.fraction + 6).saturating_sub(a.size.count());
                let shift = shift + (shift as i32 - a.power).rem_euclid(2) as u32;
                let size = a.size.shl(shift).root();
                Number::Finite(Finite { minus: false, size, power: (a.power - shift as i32) / 2 })
            }
            Number::Infinite { minus: false } => Number::Infinite { minus: false },
            _ => Number::Nan,
        })
    }

    pub fn neg(self, a: u128) -> u128 {
        a ^ self.sign()
    }

    pub fn abs(self, a: u128) -> u128 {
        a & !self.sign()
    }

    pub fn copy_sign(self, a: u128, b: u128) -> u128 {
        self.abs(a) | b & self.sign()
    }

    /// Nothing if one of them is NaN.
    pub fn order(self, a: u128, b: u128) -> Option<Ordering> {
        // Without the sign, larger bits are larger floats.
        let place = |a: u128| if a & self.sign() == 0 { a as i128 } else { -(self.abs(a) as i128) };
        (!self.is_nan(a) && !self.is_nan(b)).then(|| place(a).cmp(&place(b)))
    }

    /// The smaller one. -0 counts as smaller than 0, which a processor need not do. The number, if the other one is NaN.
    pub fn min(self, a: u128, b: u128) -> u128 {
        match self.order(a, b) {
            Some(Ordering::Less) => a,
            Some(Ordering::Greater) => b,
            Some(Ordering::Equal) => a | b & self.sign(),
            None if !self.is_nan(a) => a,
            None if !self.is_nan(b) => b,
            None => self.nan(),
        }
    }

    pub fn max(self, a: u128, b: u128) -> u128 {
        match (self.is_nan(a), self.is_nan(b)) {
            (false, false) => self.neg(self.min(self.neg(a), self.neg(b))),
            _ => self.min(a, b),
        }
    }

    /// The same, but NaN if one of them is NaN.
    pub fn minimum(self, a: u128, b: u128) -> u128 {
        if self.is_nan(a) || self.is_nan(b) { self.nan() } else { self.min(a, b) }
    }

    pub fn maximum(self, a: u128, b: u128) -> u128 {
        if self.is_nan(a) || self.is_nan(b) { self.nan() } else { self.max(a, b) }
    }

    /// The integer in this direction, as a float. It keeps the sign, also of zero.
    pub fn integral(self, a: u128, to: To) -> u128 {
        self.close(match self.open(a) {
            Number::Finite(finite) => Number::Finite(finite.integral(to)),
            other => other,
        })
    }

    pub fn from_int(self, minus: bool, size: u128) -> u128 {
        self.close(Number::Finite(Finite { minus: minus && size != 0, size: Wide::from(size), power: 0 }))
    }

    /// The integer towards zero: whether it is below zero, and its size. Nothing for NaN, and [`u128::MAX`] for everything
    /// larger, since no float is that number itself.
    pub fn to_int(self, a: u128) -> Option<(bool, u128)> {
        match self.open(a) {
            Number::Nan => None,
            Number::Infinite { minus } => Some((minus, u128::MAX)),
            Number::Finite(finite) => {
                let Finite { minus, size, power } = finite.integral(To::Zero);
                let fits = size == Wide::ZERO || power + size.count() as i32 <= 128;
                Some((minus, if fits { size.shl(power as u32).low } else { u128::MAX }))
            }
        }
    }

    /// The nearest float of another type.
    pub fn convert(self, a: u128, to: Float) -> u128 {
        to.close(self.open(a))
    }
}

impl Number {
    fn is_minus(self) -> bool {
        match self {
            Number::Nan => false,
            Number::Infinite { minus } | Number::Finite(Finite { minus, .. }) => minus,
        }
    }

    fn mul(self, other: Number) -> Number {
        let minus = self.is_minus() != other.is_minus();
        match (self, other) {
            (Number::Finite(a), Number::Finite(b)) => {
                let (low, high) = product(a.size.low, b.size.low);
                Number::Finite(Finite { minus, size: Wide { high, low }, power: a.power + b.power })
            }
            (Number::Nan, _) | (_, Number::Nan) => Number::Nan,
            (Number::Finite(Finite { size: Wide::ZERO, .. }), _)
            | (_, Number::Finite(Finite { size: Wide::ZERO, .. })) => Number::Nan,
            _ => Number::Infinite { minus },
        }
    }

    fn add(self, other: Number) -> Number {
        match (self, other) {
            (Number::Finite(a), Number::Finite(b)) => Number::Finite(a.add(b)),
            (Number::Nan, _) | (_, Number::Nan) => Number::Nan,
            (Number::Infinite { minus: a }, Number::Infinite { minus: b }) if a != b => Number::Nan,
            (Number::Infinite { .. }, _) => self,
            (_, _) => other,
        }
    }
}

impl Finite {
    /// The sum, or something that is rounded to the same float.
    fn add(self, other: Finite) -> Finite {
        if self.size == Wide::ZERO || other.size == Wide::ZERO {
            let both = self.size == other.size;
            return match self.size {
                Wide::ZERO if both => Finite { minus: self.minus && other.minus, ..self },
                Wide::ZERO => other,
                _ => self,
            };
        }
        // Both get as many bits as there is room for, with one left for the sum. The one with the smaller power then loses
        // its last bits. It has at least 28 zeros there, as no product has more than 226 bits. So something is lost only
        // if it is that much smaller, and then the sum has far more bits than a float keeps.
        let wide = |a: Finite| {
            let shift = Wide::BITS - 2 - a.size.count();
            Finite { size: a.size.shl(shift), power: a.power - shift as i32, ..a }
        };
        let (mut a, mut b) = (wide(self), wide(other));
        if a.power < b.power {
            std::mem::swap(&mut a, &mut b);
        }
        let b_size = b.size.shr((a.power - b.power) as u32);
        if a.minus == b.minus {
            return Finite { size: a.size.add(b_size), ..a };
        }
        match a.size.cmp(&b_size) {
            Ordering::Equal => Finite { minus: false, size: Wide::ZERO, power: 0 },
            Ordering::Greater => Finite { size: a.size.sub(b_size), ..a },
            Ordering::Less => Finite { minus: b.minus, size: b_size.sub(a.size), power: a.power },
        }
    }

    fn integral(self, to: To) -> Finite {
        if self.power >= 0 {
            return self;
        }
        let (whole, rest) = self.size.split(self.power.unsigned_abs());
        let is_up = match to {
            To::Zero => false,
            To::Down => self.minus && !self.is_integral(),
            To::Up => !self.minus && !self.is_integral(),
            To::Near => rest != Rest::Less,
            To::Even => rest == Rest::More || rest == Rest::Half && whole & 1 == 1,
        };
        Finite { size: Wide::from(whole + u128::from(is_up)), power: 0, ..self }
    }

    fn is_integral(self) -> bool {
        self.size == Wide::ZERO || self.power >= 0 || self.size.zeros() >= self.power.unsigned_abs()
    }
}

/// What was cut off, compared with half of what the last bit is worth.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Rest {
    /// Or nothing at all.
    Less,
    Half,
    More,
}

/// An integer of 256 bits.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
struct Wide {
    high: u128,
    low: u128,
}

impl From<u128> for Wide {
    fn from(low: u128) -> Wide {
        Wide { high: 0, low }
    }
}

impl Wide {
    const BITS: u32 = 256;
    const ZERO: Wide = Wide { high: 0, low: 0 };

    /// How many bits the number has, up to the highest one that is set.
    fn count(self) -> u32 {
        match self.high {
            0 => 128 - self.low.leading_zeros(),
            high => Wide::BITS - high.leading_zeros(),
        }
    }

    /// How many zeros stand at the end.
    fn zeros(self) -> u32 {
        match self.low {
            0 => 128 + self.high.trailing_zeros(),
            low => low.trailing_zeros(),
        }
    }

    fn shl(self, by: u32) -> Wide {
        match by {
            0 => self,
            1..128 => Wide { high: self.high << by | self.low >> (128 - by), low: self.low << by },
            _ => Wide { high: self.low.checked_shl(by - 128).unwrap_or(0), low: 0 },
        }
    }

    fn shr_exact(self, by: u32) -> Wide {
        match by {
            0 => self,
            1..128 => Wide { high: self.high >> by, low: self.low >> by | self.high << (128 - by) },
            _ => Wide::from(self.high.checked_shr(by - 128).unwrap_or(0)),
        }
    }

    /// Whatever is lost sets the last bit, so that rounding still sees it.
    fn shr(self, by: u32) -> Wide {
        let mut shifted = self.shr_exact(by);
        shifted.low |= u128::from(self != Wide::ZERO && self.zeros() < by);
        shifted
    }

    /// The number without its last bits, which have to leave no more than 128, and what these are.
    fn split(self, last: u32) -> (u128, Rest) {
        let kept = self.shr_exact(last);
        debug_assert_eq!(kept.high, 0, "more bits than a float has");
        let rest = match last.cmp(&self.count()) {
            // All of it is less than half.
            Ordering::Greater => Rest::Less,
            _ if last == 0 || self.shr_exact(last - 1).low & 1 == 0 => Rest::Less,
            _ if self.zeros() == last - 1 => Rest::Half,
            _ => Rest::More,
        };
        (kept.low, rest)
    }

    fn add(self, other: Wide) -> Wide {
        let (low, carry) = self.low.overflowing_add(other.low);
        Wide { high: self.high + other.high + u128::from(carry), low }
    }

    /// `other` is not larger.
    fn sub(self, other: Wide) -> Wide {
        let (low, borrow) = self.low.overflowing_sub(other.low);
        Wide { high: self.high - other.high - u128::from(borrow), low }
    }

    /// The quotient. A remainder sets its last bit. `by` has less than 128 bits.
    fn divide(self, by: u128) -> Wide {
        let (mut quotient, mut rest) = (Wide::ZERO, 0);
        for bit in (0..self.count()).rev() {
            rest = rest << 1 | self.shr_exact(bit).low & 1;
            quotient = quotient.shl(1);
            if rest >= by {
                rest -= by;
                quotient.low |= 1;
            }
        }
        quotient.low |= u128::from(rest != 0);
        quotient
    }

    /// The square root. A remainder sets its last bit. The number has at most 240 bits.
    fn root(self) -> Wide {
        let (mut root, mut rest) = (0, 0);
        for pair in (0..self.count().div_ceil(2)).rev() {
            rest = rest << 2 | self.shr_exact(2 * pair).low & 3;
            let next = root << 2 | 1;
            root <<= 1;
            if rest >= next {
                rest -= next;
                root |= 1;
            }
        }
        Wide::from(root | u128::from(rest != 0))
    }
}
