//! One function. Nothing leads to the panic handler.
#![no_std]
#![no_main]

mod support;

#[unsafe(no_mangle)]
extern "C" fn main() -> i32 {
    7
}
