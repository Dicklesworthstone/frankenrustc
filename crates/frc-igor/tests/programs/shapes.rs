//! A program without the standard library: enums, traits, closures, slices and generic code.
#![no_std]
#![no_main]

use core::panic::PanicInfo;

#[panic_handler]
fn panic(_: &PanicInfo) -> ! {
    loop {}
}

trait Area {
    fn area(&self) -> u32;
    fn twice(&self) -> u32 {
        self.area() * 2
    }
}

struct Square(u32);
struct Oblong {
    wide: u32,
    high: u32,
}

impl Area for Square {
    fn area(&self) -> u32 {
        self.0 * self.0
    }
}

impl Area for Oblong {
    fn area(&self) -> u32 {
        self.wide * self.high
    }
}

enum Step {
    Add(u32),
    Halve,
    Stop,
}

struct Noisy<'a>(&'a mut u32);

impl Drop for Noisy<'_> {
    fn drop(&mut self) {
        *self.0 += 1;
    }
}

static STEPS: [Step; 3] = [Step::Add(5), Step::Halve, Step::Stop];

fn largest<T: Copy + PartialOrd>(all: &[T]) -> Option<T> {
    let mut best = *all.first()?;
    for &one in all {
        if one > best {
            best = one;
        }
    }
    Some(best)
}

fn run(mut value: u32, steps: &[Step]) -> u32 {
    for step in steps {
        match step {
            Step::Add(by) => value += by,
            Step::Halve => value /= 2,
            Step::Stop => break,
        }
    }
    value
}

fn apply(f: fn(u32) -> u32, x: u32) -> u32 {
    f(x)
}

#[unsafe(no_mangle)]
pub extern "C" fn answer(seed: u32) -> u32 {
    let shapes: [&dyn Area; 2] = [&Square(seed), &Oblong { wide: seed, high: 3 }];
    let mut total = 0;
    for shape in shapes {
        total += shape.twice();
    }
    let mut drops = 0;
    {
        let _first = Noisy(&mut drops);
    }
    let best = largest(&[total, seed, 7]).unwrap_or(0);
    let small = largest(&[1u8, 9, 4]).map_or(0, u32::from);
    run(apply(|x| x + 1, best), &STEPS) + drops + small
}
