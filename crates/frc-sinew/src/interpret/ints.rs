//! Integers of 8 to 128 bits, as numbers of 128 bits whose upper bits are zero.

use std::cmp::Ordering;

use super::{Result, Stop};
use crate::ops::Flags;

/// An integer type, and what an instruction says about its numbers.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Int {
    bits: u32,
    signed: bool,
    no_wrap: bool,
    exact: bool,
}

const TOO_LARGE: Stop = Stop::Undefined("a number that does not fit, although it was said to");
const LOST: Stop = Stop::Undefined("a remainder or lost bits, although it was said that there are none");
const TOO_FAR: Stop = Stop::Undefined("a shift by more bits than there are");

impl Int {
    pub fn new(bytes: u64, signed: bool) -> Int {
        Int { bits: 8 * bytes as u32, signed, no_wrap: false, exact: false }
    }

    /// For the operations that take these flags.
    pub fn with(bytes: u64, flags: Flags) -> Int {
        let (no_wrap, exact) = (flags.has(Flags::NO_WRAP), flags.has(Flags::EXACT));
        Int { no_wrap, exact, ..Int::new(bytes, flags.has(Flags::SIGNED)) }
    }

    /// The number without the bits that do not fit.
    pub fn cut(self, number: u128) -> u128 {
        number & u128::MAX >> (128 - self.bits)
    }

    /// The number with its sign.
    pub fn signed(self, number: u128) -> i128 {
        let unused = 128 - self.bits;
        (number << unused) as i128 >> unused
    }

    pub fn is_minus(self, number: u128) -> bool {
        self.signed && self.signed(number) < 0
    }

    /// The smallest and the largest number.
    fn limits(self) -> (u128, u128) {
        let top = 1 << (self.bits - 1);
        if self.signed { (top, top - 1) } else { (0, self.cut(u128::MAX)) }
    }

    /// The result of an operation as far as it fits, and whether something was lost.
    fn over(
        self,
        a: u128,
        b: u128,
        plain: fn(u128, u128) -> (u128, bool),
        signed: fn(i128, i128) -> (i128, bool),
    ) -> (u128, bool) {
        if self.signed {
            let (result, lost) = signed(self.signed(a), self.signed(b));
            let cut = self.cut(result as u128);
            (cut, lost || self.signed(cut) != result)
        } else {
            let (result, lost) = plain(a, b);
            let cut = self.cut(result);
            (cut, lost || cut != result)
        }
    }

    fn fitting(self, (result, lost): (u128, bool)) -> Result<u128> {
        if lost && self.no_wrap { Err(TOO_LARGE) } else { Ok(result) }
    }

    pub fn add_over(self, a: u128, b: u128) -> (u128, bool) {
        self.over(a, b, u128::overflowing_add, i128::overflowing_add)
    }

    pub fn sub_over(self, a: u128, b: u128) -> (u128, bool) {
        self.over(a, b, u128::overflowing_sub, i128::overflowing_sub)
    }

    pub fn mul_over(self, a: u128, b: u128) -> (u128, bool) {
        self.over(a, b, u128::overflowing_mul, i128::overflowing_mul)
    }

    pub fn add(self, a: u128, b: u128) -> Result<u128> {
        self.fitting(self.add_over(a, b))
    }

    pub fn sub(self, a: u128, b: u128) -> Result<u128> {
        self.fitting(self.sub_over(a, b))
    }

    pub fn mul(self, a: u128, b: u128) -> Result<u128> {
        self.fitting(self.mul_over(a, b))
    }

    /// Quotient and remainder.
    fn divide(self, a: u128, b: u128) -> Result<(u128, u128)> {
        if b == 0 {
            return Err(Stop::Undefined("a division by zero"));
        }
        if !self.signed {
            return Ok((a / b, a % b));
        }
        if a == self.limits().0 && self.signed(b) == -1 {
            return Err(Stop::Undefined("a division whose result does not fit"));
        }
        let (a, b) = (self.signed(a), self.signed(b));
        Ok((self.cut((a / b) as u128), self.cut((a % b) as u128)))
    }

    pub fn div(self, a: u128, b: u128) -> Result<u128> {
        let (quotient, rest) = self.divide(a, b)?;
        if self.exact && rest != 0 { Err(LOST) } else { Ok(quotient) }
    }

    pub fn rem(self, a: u128, b: u128) -> Result<u128> {
        Ok(self.divide(a, b)?.1)
    }

    /// By how many bits to shift. The number has another type, whose upper bits are zero as well.
    fn distance(self, by: u128) -> Result<u32> {
        if self.no_wrap && by >= self.bits.into() {
            return Err(TOO_FAR);
        }
        Ok((by % u128::from(self.bits)) as u32)
    }

    pub fn shl(self, a: u128, by: u128) -> Result<u128> {
        Ok(self.cut(a << self.distance(by)?))
    }

    pub fn shr(self, a: u128, by: u128) -> Result<u128> {
        let by = self.distance(by)?;
        if self.exact && a.trailing_zeros() < by && a != 0 {
            return Err(LOST);
        }
        Ok(if self.signed { self.cut((self.signed(a) >> by) as u128) } else { a >> by })
    }

    pub fn neg(self, a: u128) -> u128 {
        self.cut(a.wrapping_neg())
    }

    /// The nearest number that fits, if the result does not. It is on the side where the exact result lies.
    pub fn add_limited(self, a: u128, b: u128) -> u128 {
        let (least, most) = self.limits();
        match self.add_over(a, b) {
            (result, false) => result,
            _ if self.is_minus(b) => least,
            _ => most,
        }
    }

    pub fn sub_limited(self, a: u128, b: u128) -> u128 {
        let (least, most) = self.limits();
        match self.sub_over(a, b) {
            (result, false) => result,
            _ if self.is_minus(b) => most,
            _ => least,
        }
    }

    /// The lower and the upper half of `a * b + c + d`, which always fits.
    pub fn mul_wide(self, [a, b, c, d]: [u128; 4]) -> (u128, u128) {
        let (mut low, mut high) = product(a, b);
        // In a register twice as wide, a number below zero has ones in the upper half.
        let above = |number| if self.is_minus(number) { u128::MAX } else { 0 };
        if self.bits < 128 {
            // Everything fits into 128 bits, so signs only need to reach that far.
            let wide = |number| if self.signed { self.signed(number) as u128 } else { number };
            let sum = wide(a).wrapping_mul(wide(b)).wrapping_add(wide(c)).wrapping_add(wide(d));
            return (self.cut(sum), self.cut(sum >> self.bits));
        }
        high = high.wrapping_add(above(a).wrapping_mul(b)).wrapping_add(above(b).wrapping_mul(a));
        for other in [c, d] {
            let (sum, carry) = low.overflowing_add(other);
            low = sum;
            high = high.wrapping_add(above(other)).wrapping_add(carry.into());
        }
        (low, high)
    }

    /// Multiplies without carrying from one bit to the next.
    pub fn mul_carryless(self, a: u128, b: u128) -> u128 {
        let ones = (0..self.bits).filter(|bit| b >> bit & 1 == 1);
        self.cut(ones.fold(0, |sum, bit| sum ^ a << bit))
    }

    pub fn order(self, a: u128, b: u128) -> Ordering {
        if self.signed { self.signed(a).cmp(&self.signed(b)) } else { a.cmp(&b) }
    }

    pub fn min(self, a: u128, b: u128) -> u128 {
        if self.order(a, b).is_le() { a } else { b }
    }

    pub fn max(self, a: u128, b: u128) -> u128 {
        if self.order(a, b).is_ge() { a } else { b }
    }

    pub fn rotate_left(self, a: u128, by: u128) -> u128 {
        let by = (by % u128::from(self.bits)) as u32;
        if by == 0 { a } else { self.cut(a << by) | a >> (self.bits - by) }
    }

    pub fn rotate_right(self, a: u128, by: u128) -> u128 {
        let bits = u128::from(self.bits);
        self.rotate_left(a, bits - by % bits)
    }

    /// The upper half of `a` and `b` in a row, after a shift to the left.
    pub fn funnel_left(self, a: u128, b: u128, by: u128) -> Result<u128> {
        match by {
            0 => Ok(a),
            _ if by >= self.bits.into() => Err(TOO_FAR),
            _ => Ok(self.cut(a << by) | b >> (self.bits - by as u32)),
        }
    }

    /// The lower half, after a shift to the right.
    pub fn funnel_right(self, a: u128, b: u128, by: u128) -> Result<u128> {
        match by {
            0 => Ok(b),
            _ if by >= self.bits.into() => Err(TOO_FAR),
            _ => Ok(self.cut(a << (self.bits - by as u32)) | b >> by),
        }
    }

    pub fn leading_zeros(self, a: u128) -> Result<u128> {
        self.zeros(a, a.leading_zeros() - (128 - self.bits))
    }

    pub fn trailing_zeros(self, a: u128) -> Result<u128> {
        self.zeros(a, a.trailing_zeros().min(self.bits))
    }

    fn zeros(self, a: u128, count: u32) -> Result<u128> {
        if a == 0 && self.no_wrap {
            return Err(Stop::Undefined("the zeros of a zero, although it was said that there is none"));
        }
        Ok(count.into())
    }

    pub fn swap_bytes(self, a: u128) -> u128 {
        a.swap_bytes() >> (128 - self.bits)
    }

    pub fn reverse_bits(self, a: u128) -> u128 {
        a.reverse_bits() >> (128 - self.bits)
    }

    /// The nearest number that fits, for one that is given by its sign and its size, and zero for none at all.
    /// [`u128::MAX`] stands for everything from there on, which fits nowhere.
    pub fn nearest(self, number: Option<(bool, u128)>) -> Result<u128> {
        let (least, most) = self.limits();
        let (nearest, fits) = match number {
            None => (0, false),
            Some((false, size)) => (size.min(most), size <= most && size != u128::MAX),
            // The size of the least number is the same as its bits.
            Some((true, size)) => (self.cut(size.min(least).wrapping_neg()), size <= least),
        };
        if !fits && self.no_wrap { Err(TOO_LARGE) } else { Ok(nearest) }
    }

    /// The number in a larger type.
    pub fn extend(self, a: u128, to: Int) -> u128 {
        if self.signed { to.cut(self.signed(a) as u128) } else { a }
    }
}

/// The lower and the upper half of a product.
pub fn product(a: u128, b: u128) -> (u128, u128) {
    const HALF: u128 = u64::MAX as u128;
    let (a0, a1, b0, b1) = (a & HALF, a >> 64, b & HALF, b >> 64);
    let low = a0 * b0;
    let middle = a1 * b0 + (low >> 64);
    let other = a0 * b1 + (middle & HALF);
    (other << 64 | low & HALF, a1 * b1 + (middle >> 64) + (other >> 64))
}
