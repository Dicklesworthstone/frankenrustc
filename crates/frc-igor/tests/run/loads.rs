//! Loads the shared library that its argument names, and prints what comes from there.

use std::ffi::{CString, c_char, c_int, c_void};

unsafe extern "C" {
    fn dlopen(file: *const c_char, how: c_int) -> *mut c_void;
    fn dlsym(library: *mut c_void, name: *const c_char) -> *mut c_void;
}

const RTLD_NOW: c_int = 2;

/// The library has these as well. The dynamic linker takes those of the program for both.
#[unsafe(no_mangle)]
pub static FACTOR: c_int = 7;

#[unsafe(no_mangle)]
pub extern "C" fn who(_: c_int) -> c_int {
    5000
}

fn main() {
    let file = CString::new(std::env::args().nth(1).expect("a file")).unwrap();
    // SAFETY: The library does nothing when it is loaded, and `total` has this type there.
    let total = unsafe {
        let library = dlopen(file.as_ptr(), RTLD_NOW);
        assert!(!library.is_null(), "{file:?} cannot be loaded");
        let total = dlsym(library, c"total".as_ptr());
        assert!(!total.is_null());
        std::mem::transmute::<*mut c_void, extern "C" fn(c_int) -> c_int>(total)
    };
    for number in -3..4 {
        println!("{}", total(number));
    }
    // It counts the calls of each thread.
    println!("{}", std::thread::spawn(move || total(4)).join().unwrap());
}
