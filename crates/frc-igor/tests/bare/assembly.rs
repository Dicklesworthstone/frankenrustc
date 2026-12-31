//! Reflex has no code for this.
#![no_std]
#![no_main]

mod support;

fn spin() {
    // SAFETY: This instruction only waits a little.
    unsafe { core::arch::asm!("pause") };
}

#[unsafe(no_mangle)]
extern "C" fn main() -> i32 {
    spin();
    0
}
