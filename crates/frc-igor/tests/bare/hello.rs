//! Two functions that only differ in what they write, so it shows if their calls are swapped.
#![no_std]
#![no_main]

mod support;

use core::ffi::{CStr, c_char};

unsafe extern "C" {
    fn puts(text: *const c_char) -> i32;
    fn printf(format: *const c_char, ...) -> i32;
    fn fflush(file: *const u8) -> i32;
}

fn put(text: &CStr) {
    // SAFETY: The text ends with a zero.
    unsafe { puts(text.as_ptr()) };
}

fn first() {
    put(c"Hello");
}

fn second() {
    put(c"from no std");
}

#[unsafe(no_mangle)]
extern "C" fn main() -> i32 {
    first();
    second();
    // SAFETY: The arguments are what the format says.
    unsafe { printf(c"%s %d %.3f %c %lld\n".as_ptr(), c"printf".as_ptr(), -5, 2.5, 33, i64::MIN) };
    // SAFETY: Null means all files.
    unsafe { fflush(core::ptr::null()) }
}
