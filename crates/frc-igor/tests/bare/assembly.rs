//! Reflex has no code for this.
#![no_std]
#![no_main]

mod support;

fn spin() {
    // SAFETY: These instructions wait a little and reset the old floating-point unit, which nothing here uses.
    unsafe { core::arch::asm!("pause", "fninit") };
}

#[unsafe(no_mangle)]
extern "C" fn main() -> i32 {
    spin();
    0
}
