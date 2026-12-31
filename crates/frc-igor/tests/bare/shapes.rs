//! Calls through tables, and what is dropped when.
#![no_std]
#![no_main]

mod support;

use core::any::Any;
use core::fmt::{Debug, Display, Formatter, Result};

use support::say;

trait Named {
    fn name(&self) -> &str {
        "nameless"
    }
}

trait Shape: Named + Debug {
    fn area(&self) -> f64;
    fn grow(&mut self, by: f64);
    fn twice(&self) -> f64 {
        2.0 * self.area()
    }
}

#[derive(Debug)]
struct Circle(f64);
#[derive(Debug)]
struct Square {
    side: f64,
    label: &'static str,
}

impl Named for Circle {}
impl Named for Square {
    fn name(&self) -> &str {
        self.label
    }
}
impl Shape for Circle {
    fn area(&self) -> f64 {
        core::f64::consts::PI * self.0 * self.0
    }
    fn grow(&mut self, by: f64) {
        self.0 *= by;
    }
}
impl Shape for Square {
    fn area(&self) -> f64 {
        self.side * self.side
    }
    fn grow(&mut self, by: f64) {
        self.side *= by;
    }
    fn twice(&self) -> f64 {
        -1.0
    }
}
impl Display for dyn Shape + '_ {
    fn fmt(&self, f: &mut Formatter<'_>) -> Result {
        write!(f, "{} with {:.3}, twice {:.3}", self.name(), self.area(), self.twice())
    }
}
impl Drop for Square {
    fn drop(&mut self) {
        say!("drop {}", self.label);
    }
}

/// No code names the table of this one. Only constant memory leads there.
#[derive(Debug)]
struct Line(f64);

impl Named for Line {}
impl Shape for Line {
    fn area(&self) -> f64 {
        0.0
    }
    fn grow(&mut self, by: f64) {
        self.0 *= by;
    }
    fn twice(&self) -> f64 {
        self.0
    }
}

static FIXED: [&(dyn Shape + Sync); 3] = [&Circle(0.5), &Line(7.25), &Circle(2.0)];

fn kind(value: &dyn Any) -> &'static str {
    if value.is::<Circle>() {
        "circle"
    } else if value.downcast_ref::<i32>().is_some_and(|n| *n == 5) {
        "five"
    } else {
        "something"
    }
}

#[unsafe(no_mangle)]
extern "C" fn main() -> i32 {
    let mut circle = Circle(1.5);
    let mut square = Square { side: 2.0, label: "a square" };
    let shapes: [&mut dyn Shape; 2] = [&mut circle, &mut square];
    for (n, shape) in shapes.into_iter().enumerate() {
        say!("{shape}");
        shape.grow(n as f64 + 1.5);
        let named: &dyn Named = shape;
        say!("{} {}", named.name(), size_of_val(named));
    }
    say!("{circle:?} {square:?} {} {} {}", kind(&circle), kind(&5), kind(&5u8));
    let moved = Some(Square { side: 1.0, label: "moved" });
    let list = [Square { side: 0.0, label: "first" }, Square { side: 0.0, label: "second" }];
    if let Some(inner) = moved {
        say!("inside {}", inner.label);
    }
    let [_, second] = list;
    say!("only {}", second.label);
    core::mem::forget(second);
    for shape in FIXED {
        say!("{shape:?} {} {:.3}", shape.name(), shape.twice());
    }
    0
}
