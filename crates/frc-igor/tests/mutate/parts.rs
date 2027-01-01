//! What the other test programs do not contain, for the faults that need it. Nothing runs this.

#![feature(core_intrinsics, repr_simd)]
#![allow(internal_features)]

use std::intrinsics::simd::{simd_extract, simd_insert, simd_shuffle};

#[derive(Clone, Copy)]
#[repr(simd)]
pub struct Four([u32; 4]);

/// Which lanes this is about are constants, and those of the last one lie in memory.
#[inline(never)]
pub fn lanes(a: &Four, out: &mut [Four; 2]) -> u32 {
    const BACK: Four = Four([3, 2, 1, 0]);
    // SAFETY: a vector of four lanes has those with these numbers.
    unsafe {
        out[0] = simd_shuffle(*a, *a, BACK);
        out[1] = simd_insert(*a, 1, 7u32);
        simd_extract(*a, 2)
    }
}

/// Two variants without fields lie in the values that the field of the third one never has.
pub enum Answer {
    Unknown,
    Refused,
    Given(bool),
}

#[inline(never)]
pub fn answer(number: u8) -> Answer {
    match number {
        0 => Answer::Unknown,
        1 => Answer::Refused,
        _ => Answer::Given(number == 2),
    }
}

pub trait Count {
    fn count(&self) -> usize;
}

impl Count for Vec<u16> {
    fn count(&self) -> usize {
        self.len()
    }
}

/// The list of functions for this object begins with one that drops.
pub static OBJECT: &(dyn Count + Sync) = &Vec::new();

#[inline(always)]
fn small(number: u32) -> u32 {
    number.wrapping_mul(3)
}

/// With debug information, the code of `small` in here still has its name.
#[inline(never)]
pub fn inlined(number: u32) -> u32 {
    small(number) ^ small(number + 1)
}
