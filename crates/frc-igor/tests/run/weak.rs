//! Asks for functions of other libraries that may be missing. rustc makes a variable for each of them, which holds the
//! address of the function, or nothing.
#![feature(linkage)]

use std::ffi::c_int;

unsafe extern "C" {
    #[linkage = "extern_weak"]
    static abs: Option<unsafe extern "C" fn(c_int) -> c_int>;
    #[linkage = "extern_weak"]
    static no_library_has_this_function: Option<unsafe extern "C" fn(c_int) -> c_int>;
}

fn main() {
    // SAFETY: Nobody changes these variables.
    let (there, missing) = unsafe { (abs, no_library_has_this_function) };
    // SAFETY: The C library has a function with this name and this type.
    println!("{:?}, {}", there.map(|function| unsafe { function(-7) }), missing.is_none());
}
