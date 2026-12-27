//! rustc rejects this crate, once for a type and once for a borrow.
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
