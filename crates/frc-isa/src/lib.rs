//! Machine instructions for x86-64 and AArch64.
//!
//! Each target has one table, `tables/*.isa`. The build turns every row into an encoder function and into a `RowInfo`
//! that tells the rest of the compiler what the instruction reads, writes and needs. Nothing about an instruction is
//! written down a second time.

#![no_std]

extern crate alloc;

pub mod a64;
pub mod x64;

use alloc::vec::Vec;
use core::marker::PhantomData;

/// How an instruction uses an operand.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Access {
    /// Immediates, conditions and addresses that are only computed.
    None,
    Read,
    Write,
    ReadWrite,
}

/// A set of condition flags. The bits follow the order of the target's flag letters: `oszapc` or `nzcv`.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct Flags(pub u8);

impl Flags {
    pub const NONE: Flags = Flags(0);

    pub const fn intersects(self, other: Flags) -> bool {
        self.0 & other.0 != 0
    }

    pub const fn contains(self, other: Flags) -> bool {
        self.0 & other.0 == other.0
    }
}

/// Why an operand was refused. An encoder never shortens a value to make it fit.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Why {
    /// The value is outside the range of its field.
    OutOfRange { value: i64, min: i64, max: i64 },
    /// The field stores the value divided by `multiple`, and there is a remainder.
    NotAMultiple { value: i64, multiple: i64 },
    /// The value is not a rotated run of ones, repeated across the register.
    NotALogicalImmediate { value: i64 },
    /// The stack pointer has no number in this field.
    StackPointer,
    /// The zero register has no number in this field.
    ZeroRegister,
    /// The operand is of another kind than the row takes.
    WrongKind,
    /// The row takes another number of operands.
    WrongCount { given: usize, wanted: usize },
    /// The row needs a CPU feature that is off for this target.
    FeatureOff(&'static str),
}

/// An instruction that was not encoded. Nothing was appended for it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Refused<Row> {
    pub row: Row,
    /// The position of the operand at fault, if one is.
    pub operand: Option<u8>,
    pub why: Why,
}

impl<Row> Refused<Row> {
    #[cold]
    fn new(row: Row, operand: u8, why: Why) -> Self {
        Refused { row, operand: Some(operand), why }
    }
}

/// A CPU feature of one target. The generated `Feature` enumerations implement it.
pub trait CpuFeature: Copy {
    /// The feature's position in a set, below 32.
    fn position(self) -> u32;
    /// The name that rustc uses in `-C target-feature`.
    fn name(self) -> &'static str;
}

/// Machine code under construction, for one set of CPU features.
#[derive(Debug)]
pub struct Code<Feature> {
    bytes: Vec<u8>,
    features: u32,
    target: PhantomData<Feature>,
}

impl<Feature: CpuFeature> Code<Feature> {
    pub fn new(features: &[Feature]) -> Self {
        Code::with_capacity(features, 0)
    }

    pub fn with_capacity(features: &[Feature], bytes: usize) -> Self {
        let features = features.iter().fold(0, |set, f| set | 1 << f.position());
        Code { bytes: Vec::with_capacity(bytes), features, target: PhantomData }
    }

    #[inline]
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    /// For patching branches and relocations.
    #[inline]
    pub fn bytes_mut(&mut self) -> &mut [u8] {
        &mut self.bytes
    }

    /// Keeps the memory for the next function.
    pub fn clear(&mut self) {
        self.bytes.clear();
    }

    pub fn into_bytes(self) -> Vec<u8> {
        self.bytes
    }

    /// Writes instructions that the program asks for by name. Whoever does that answers for it that the processor has them,
    /// whatever the target promises.
    pub fn asked_for<R>(&mut self, write: impl FnOnce(&mut Self) -> R) -> R {
        let before = core::mem::replace(&mut self.features, u32::MAX);
        let done = write(self);
        self.features = before;
        done
    }

    #[inline]
    fn append(&mut self, bytes: &[u8]) {
        self.bytes.extend_from_slice(bytes);
    }

    /// Appends the lowest `len` bytes of `bytes`.
    ///
    /// All 16 are written, and the rest is cut off again: a copy whose length is known here is one store, and any other
    /// is a call of `memcpy`.
    #[inline]
    fn append_low(&mut self, bytes: u128, len: usize) {
        let end = self.bytes.len() + len;
        self.bytes.extend_from_slice(&bytes.to_le_bytes());
        self.bytes.truncate(end);
    }

    #[inline]
    fn need<Row>(&self, row: Row, feature: Feature) -> Result<(), Refused<Row>> {
        if self.features & 1 << feature.position() != 0 {
            Ok(())
        } else {
            Err(Refused { row, operand: None, why: Why::FeatureOff(feature.name()) })
        }
    }
}
