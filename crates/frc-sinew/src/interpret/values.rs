//! One instruction and the values that it can see, for everything that neither calls nor jumps.

use std::cmp::Ordering;

use super::floats::Float;
use super::ints::Int;
use super::memory::{Address, Datum, Memory, Piece};
use super::{Code, Result, Stop};
use crate::body::{Body, Inst, List, Value, mask};
use crate::ops::Flags;
use crate::types::{Kind, Scalar, Type};

/// How many pieces a value has: lanes or parts, or one.
pub(super) fn count(ty: Type) -> usize {
    match ty.kind() {
        Kind::Nothing => 0,
        Kind::Scalar(_) | Kind::Generic(_) => 1,
        Kind::Vector { lanes, .. } => lanes as usize,
        Kind::Tuple { parts } => parts as usize,
    }
}

pub(super) struct View<'m> {
    pub memory: &'m mut Memory,
    /// Those of the frame.
    pub pieces: &'m mut [Piece],
    pub code: &'m Code,
    pub at: Value,
}

impl<'m> View<'m> {
    pub fn body(&self) -> &'m Body {
        &self.code.body
    }

    pub fn inst(&self) -> &'m Inst {
        self.body().inst(self.at)
    }

    /// The type of an operand.
    pub fn ty(&self, of: u32) -> Type {
        self.body().inst(Value(of)).ty
    }

    /// All pieces of an operand.
    pub fn all(&self, of: u32) -> &[Piece] {
        let first = self.code.first[of as usize] as usize;
        &self.pieces[first..first + count(self.ty(of))]
    }

    /// The pieces of some operands in a row.
    pub fn list(&self, of: List) -> Vec<Piece> {
        self.body().list(of).flat_map(|value| self.all(value.0)).cloned().collect()
    }

    pub fn put(&mut self, n: usize, piece: impl Into<Piece>) {
        self.pieces[self.code.first[self.at.index()] as usize + n] = piece.into();
    }

    pub fn put_number(&mut self, n: usize, bits: u128) {
        self.put(n, Piece::number(bits));
    }

    /// Computes the pieces of the result one by one.
    pub fn each(&mut self, mut f: impl FnMut(&mut Self, usize) -> Result<Piece>) -> Result {
        for n in 0..count(self.inst().ty) {
            let piece = f(self, n)?;
            self.put(n, piece);
        }
        Ok(())
    }

    fn scalar(&self, of: u32, n: usize) -> Scalar {
        let ty = self.ty(of);
        ty.part(n as u32).unwrap_or(ty).lane().expect("a value consists of scalars")
    }

    /// Lane `n` of an operand, whose bytes all have to have a value.
    pub fn datum(&self, of: u32, n: usize) -> Result<Datum> {
        self.all(of)[n].datum(self.scalar(of, n).bytes()).ok_or(Stop::NoValue)
    }

    pub fn address(&self, of: u32, n: usize) -> Result<Address> {
        Ok(self.datum(of, n)?.address())
    }

    /// The same as a number.
    pub fn number(&self, of: u32, n: usize) -> Result<u128> {
        let datum = self.datum(of, n)?;
        match datum.object {
            None => Ok(datum.bits),
            Some(_) => Ok(self.memory.number(datum.address())?.into()),
        }
    }

    pub fn is_true(&self, of: u32) -> Result<bool> {
        Ok(self.number(of, 0)? != 0)
    }

    /// The scalar that lane-wise operations work on, by the type of an operand.
    pub fn lane(&self, of: u32) -> Scalar {
        self.ty(of).lane().expect("a scalar or a vector")
    }

    /// The integers of an operand, with all that the flags say.
    pub fn int(&self, of: u32) -> Int {
        Int::with(self.lane(of).bytes(), self.inst().flags)
    }

    /// The integers of an operand, of which the instruction only says whether they have a sign.
    pub fn plain_int(&self, of: u32) -> Int {
        Int::new(self.lane(of).bytes(), self.inst().flags.has(Flags::SIGNED))
    }

    pub fn float(&self, of: u32) -> Float {
        Float::of(self.lane(of)).expect("a float")
    }

    pub fn one_int(&mut self, f: fn(Int, u128) -> Result<u128>) -> Result {
        let [a, ..] = self.inst().words;
        let int = self.int(a);
        self.each(|v, n| Ok(Piece::number(f(int, v.number(a, n)?)?)))
    }

    pub fn two_ints(&mut self, f: fn(Int, u128, u128) -> Result<u128>) -> Result {
        let [a, b, ..] = self.inst().words;
        let int = self.int(a);
        self.each(|v, n| Ok(Piece::number(f(int, v.number(a, n)?, v.number(b, n)?)?)))
    }

    pub fn three_ints(&mut self, f: fn(Int, u128, u128, u128) -> Result<u128>) -> Result {
        let [a, b, c, _] = self.inst().words;
        let int = self.int(a);
        self.each(|v, n| Ok(Piece::number(f(int, v.number(a, n)?, v.number(b, n)?, v.number(c, n)?)?)))
    }

    /// The bits of integers and bools.
    pub fn bits(&mut self, f: fn(u128, u128) -> u128) -> Result {
        let [a, b, ..] = self.inst().words;
        self.each(|v, n| Ok(Piece::number(f(v.number(a, n)?, v.number(b, n)?))))
    }

    /// A result and whether it did not fit.
    pub fn over(&mut self, f: fn(Int, u128, u128) -> (u128, bool)) -> Result {
        let [a, b, ..] = self.inst().words;
        let (result, lost) = f(self.int(a), self.number(a, 0)?, self.number(b, 0)?);
        self.put_number(0, result);
        self.put_number(1, lost.into());
        Ok(())
    }

    /// Whether something holds for each lane: a bool, or in vectors all bits or none.
    pub fn holds(&mut self, f: impl Fn(&Self, usize) -> Result<bool>) -> Result {
        let yes = self.inst().ty.lane().map_or(0, mask);
        self.each(|v, n| Ok(Piece::number(if f(v, n)? { yes } else { 0 })))
    }

    pub fn equal(&self, n: usize) -> Result<bool> {
        let [a, b, ..] = self.inst().words;
        if self.lane(a) == Scalar::Address {
            return Ok(self.memory.equal(self.address(a, n)?, self.address(b, n)?)?);
        }
        Ok(self.number(a, n)? == self.number(b, n)?)
    }

    pub fn order(&self, n: usize) -> Result<Ordering> {
        let [a, b, ..] = self.inst().words;
        if self.lane(a) == Scalar::Address {
            return Ok(self.memory.order(self.address(a, n)?, self.address(b, n)?)?);
        }
        Ok(self.plain_int(a).order(self.number(a, n)?, self.number(b, n)?))
    }

    pub fn float_order(&self, n: usize) -> Result<Option<Ordering>> {
        let [a, b, ..] = self.inst().words;
        Ok(self.float(a).order(self.number(a, n)?, self.number(b, n)?))
    }

    pub fn one_float(&mut self, f: fn(Float, u128) -> u128) -> Result {
        let [a, ..] = self.inst().words;
        self.floats([a], move |float, [a]| f(float, a))
    }

    pub fn two_floats(&mut self, f: fn(Float, u128, u128) -> u128) -> Result {
        let [a, b, ..] = self.inst().words;
        self.floats([a, b], move |float, [a, b]| f(float, a, b))
    }

    pub fn floats<const N: usize>(&mut self, of: [u32; N], f: impl Fn(Float, [u128; N]) -> u128) -> Result {
        let float = self.float(of[0]);
        self.each(|v, n| {
            let mut numbers = [0; N];
            for (number, of) in numbers.iter_mut().zip(of) {
                *number = v.number(of, n)?;
            }
            let result = f(float, numbers);
            v.only_finite(float, &numbers)?;
            v.only_finite(float, &[result])?;
            Ok(Piece::number(result))
        })
    }

    /// Operations that say [`Flags::FAST`] get and give neither infinity nor NaN.
    fn only_finite(&self, float: Float, numbers: &[u128]) -> Result {
        let is_fast = self.inst().op.row().flags == crate::ops::FlagSet::Float && self.inst().flags.has(Flags::FAST);
        if is_fast && !numbers.iter().all(|number| float.is_finite(*number)) {
            return Err(Stop::Undefined("infinity or NaN, although it was said that there is none"));
        }
        Ok(())
    }

    /// All lanes of a vector of integers put together.
    pub fn reduce(&mut self, f: fn(Int, u128, u128) -> u128) -> Result {
        let [a, ..] = self.inst().words;
        let int = self.plain_int(a);
        let mut result = self.number(a, 0)?;
        for n in 1..count(self.ty(a)) {
            result = f(int, result, self.number(a, n)?);
        }
        self.put_number(0, result);
        Ok(())
    }

    /// The same for floats. The first one can be a value of its own.
    pub fn reduce_floats(&mut self, first: Option<u32>, of: u32, f: fn(Float, u128, u128) -> u128) -> Result {
        let float = self.float(of);
        let (mut result, from) = match first {
            Some(first) => (self.number(first, 0)?, 0),
            None => (self.number(of, 0)?, 1),
        };
        self.only_finite(float, &[result])?;
        for n in from..count(self.ty(of)) {
            let next = self.number(of, n)?;
            result = f(float, result, next);
            self.only_finite(float, &[next, result])?;
        }
        self.put_number(0, result);
        Ok(())
    }

    /// The same bits as values of another type.
    pub fn same_bits(&mut self) -> Result {
        let [a, ..] = self.inst().words;
        let to = self.inst().ty.lane().expect("a scalar or a vector");
        let from = self.lane(a);
        let pieces = if (from == Scalar::Address) == (to == Scalar::Address) {
            self.all(a).to_vec()
        } else {
            let numbers = self.all(a).iter().map(|piece| self.memory.number_piece(piece, from.bytes()));
            numbers.collect::<super::memory::Result<_>>()?
        };
        for (n, piece) in Piece::regroup(&pieces, from.bytes(), to.bytes()).into_iter().enumerate() {
            is_bool(to, &piece)?;
            self.put(n, piece);
        }
        Ok(())
    }

    /// The number of a lane that only the program knows.
    pub fn chosen_lane(&self, of: u32, lanes: u32) -> Result<usize> {
        match self.number(of, 0)? {
            n if n < lanes.into() => Ok(n as usize),
            _ => Err(Stop::Undefined("a lane that the vector does not have")),
        }
    }

    /// Whether a lane of a mask is set.
    pub fn selects(&self, mask_: u32, n: usize) -> Result<bool> {
        match self.number(mask_, n)? {
            0 => Ok(false),
            all if all == mask(self.lane(mask_)) => Ok(true),
            _ => Err(Stop::Undefined("a mask with a lane that has some bits set and others not")),
        }
    }

    // -------------------------------------------------------------------------------- memory

    /// The alignment that an access to a type has to have.
    fn alignment(&self, ty: Type) -> u64 {
        self.inst().flags.aligned().unwrap_or(ty.bytes().unwrap_or(1).next_power_of_two())
    }

    /// Whether the address may be used for an access to a type.
    pub fn aligned(&self, at: Address, ty: Type) -> Result {
        Ok(self.memory.aligned(at, self.alignment(ty))?)
    }

    pub fn further(&self, at: Address, by: i64) -> Result<Address> {
        Ok(self.memory.offset(at, by, false)?)
    }

    /// Lane `n` of a vector or scalar that begins at an address.
    pub fn read(&self, at: Address, of: Scalar, n: usize) -> Result<Piece> {
        let at = self.further(at, (n as u64 * of.bytes()) as i64)?;
        if self.inst().flags.has(Flags::PARTIAL) {
            return Ok(self.memory.read_piece(at, of.bytes())?);
        }
        let piece = match of {
            Scalar::Address => self.memory.read_address(at)?.into(),
            _ => self.memory.read(at, of.bytes())?.into(),
        };
        is_bool(of, &piece)?;
        Ok(piece)
    }

    pub fn write(&mut self, at: Address, value: u32, n: usize) -> Result {
        let size = self.lane(value).bytes();
        let at = self.further(at, (n as u64 * size) as i64)?;
        let piece = self.all(value)[n].clone();
        Ok(self.memory.write_piece(at, size, &piece)?)
    }

    /// Both addresses and the size of an operation on two pieces of memory.
    pub fn two_places(&self) -> Result<(Address, Address, u64)> {
        let [a, b, c, _] = self.inst().words;
        let (one, other) = (self.address(a, 0)?, self.address(b, 0)?);
        self.aligned(one, Type::NOTHING)?;
        self.aligned(other, Type::NOTHING)?;
        Ok((one, other, self.number(c, 0)? as u64))
    }

    /// Replaces what is at the address `a`, and gives what was there. The address keeps its object if a number is added.
    pub fn exchange(&mut self, f: impl FnOnce(&Self, Datum) -> Result<Datum>) -> Result<Datum> {
        let [a, ..] = self.inst().words;
        let of = self.inst().ty.part(0).unwrap_or(self.inst().ty).as_scalar().expect("a scalar");
        let at = self.address(a, 0)?;
        let old = self.atomic_read(at, of)?;
        let new = f(self, old)?;
        self.memory.write(at, of.bytes(), new)?;
        Ok(old)
    }

    pub fn atomic_read(&self, at: Address, of: Scalar) -> Result<Datum> {
        self.memory.aligned(at, of.bytes())?;
        Ok(match of {
            Scalar::Address => self.memory.read_address(at)?.into(),
            _ => self.memory.read(at, of.bytes())?,
        })
    }

    /// An atomic operation that computes with what is there.
    pub fn update(&mut self, f: fn(Int, u128, u128) -> u128) -> Result {
        let [_, b, ..] = self.inst().words;
        let old = self.exchange(|v, old| {
            let bits = match old.object {
                None => old.bits,
                Some(_) => v.memory.number(old.address())?.into(),
            };
            Ok(Datum { bits: f(v.plain_int(b), bits, v.number(b, 0)?), object: old.object })
        })?;
        self.put(0, old);
        Ok(())
    }
}

/// A `bool` is 0 or 1. Everything else is undefined behaviour.
fn is_bool(of: Scalar, piece: &Piece) -> Result {
    match piece.datum(of.bytes()) {
        Some(datum) if of == Scalar::Bool && datum.bits > 1 => {
            Err(Stop::Undefined("a `bool` that is neither true nor false"))
        }
        _ => Ok(()),
    }
}
