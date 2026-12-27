//! rustc rejects this crate: for a type, for a borrow and for a lint.
#![no_std]

pub fn wrong_type(value: u32) -> bool {
    value
}

pub fn moved_while_borrowed(value: Owned) -> u32 {
    let held = &value;
    // The error is at the argument.
    drop(value);
    held.0
}

pub struct Owned(u32);

#[deny(unused_variables)]
pub fn unused() {
    let nobody_reads_this = 1;
}
