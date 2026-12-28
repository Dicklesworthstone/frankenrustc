//! What runs before and after `main`. With an argument, it writes to memory that only the loader may write.

use std::hint::black_box;

struct Loud;

impl Drop for Loud {
    fn drop(&mut self) {
        println!("local");
    }
}

thread_local!(static LOCAL: Loud = const { Loud });

extern "C" fn early() {
    println!("early");
}

extern "C" fn before() {
    println!("before");
}

extern "C" fn after() {
    println!("after");
}

// The one with a number runs first, although it comes last here.
#[used]
#[unsafe(link_section = ".init_array")]
static BEFORE: extern "C" fn() = before;
#[used]
#[unsafe(link_section = ".fini_array")]
static AFTER: extern "C" fn() = after;
#[used]
#[unsafe(link_section = ".init_array.00101")]
static EARLY: extern "C" fn() = early;

static FUNCTIONS: [extern "C" fn(); 2] = [early, after];

fn main() {
    LOCAL.with(|_| println!("main"));
    if std::env::args().len() > 1 {
        let place = black_box(&raw const FUNCTIONS).cast_mut().cast::<usize>();
        // SAFETY: this is not sound. The test wants to see that the system stops it.
        unsafe { place.write_volatile(0) };
        println!("still here");
    }
}
