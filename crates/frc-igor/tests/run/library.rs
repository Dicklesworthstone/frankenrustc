//! A library that becomes part of a shared one. Whoever loads that can replace what has a plain name here, and what comes
//! from the C library may lie anywhere. So the code has to ask the linker's table for all of these addresses.

use std::ffi::{c_char, c_int};

unsafe extern "C" {
    static environ: *const *const c_char;
    fn abs(number: c_int) -> c_int;
}

#[unsafe(no_mangle)]
pub static mut COUNT: c_int = 40;

/// The program that loads this has another one with the same name.
#[unsafe(no_mangle)]
pub static FACTOR: c_int = 3;

#[unsafe(no_mangle)]
pub extern "C" fn twice(number: c_int) -> c_int {
    2 * number
}

/// The same here.
#[unsafe(no_mangle)]
pub extern "C" fn who(_: c_int) -> c_int {
    1000
}

/// Uses each of them directly and by its address.
#[unsafe(no_mangle)]
pub extern "C" fn total(number: c_int) -> c_int {
    let functions: [unsafe extern "C" fn(c_int) -> c_int; 3] = [twice, who, abs];
    let mut sum = twice(number) + who(number);
    // SAFETY: There is one thread, and the numbers are small.
    unsafe {
        for function in functions {
            sum = 3 * sum + function(number);
        }
        COUNT += 1;
        let count = &raw mut COUNT;
        *count += abs(number);
        sum + COUNT * FACTOR + *&raw const FACTOR + c_int::from(environ.is_null())
    }
}
