//! `core::fmt` with numbers of all kinds.
#![no_std]
#![no_main]

mod support;

use support::say;

#[derive(Debug, Clone, Copy, PartialEq)]
struct Point<T> {
    x: T,
    y: Option<T>,
}

#[unsafe(no_mangle)]
extern "C" fn main() -> i32 {
    for n in [0, 1, -1, 42, i64::MAX, i64::MIN] {
        say!("{n} {n:+} {n:25}| {n:<25}| {n:^25}| {n:025} {n:#x} {n:#b} {n:o} {n:e}");
    }
    for f in [0.0, -0.0, 0.1, 1.0 / 3.0, 1e21, 1e-7, f64::MAX, f64::MIN_POSITIVE, f64::INFINITY, f64::NAN] {
        say!("{f} {f:?} {f:.3} {f:12.2}| {f:e} {}", f as f32);
    }
    say!("{} {} {}", u128::MAX, i128::MIN, u8::MAX);
    say!("{:?} {:#?}", Point { x: 1u8, y: None }, Point { x: 2.5f32, y: Some(-1.0) });
    say!("{:?} {:?} {:?}", 'ß', "tab\tquote\"\u{1F980}\u{7f}", [(1, 'a'), (2, '\n')]);
    let (width, precision) = (10, 4);
    say!("{:>width$.precision$}|{:*^1$}|{:?}", 3.14159265, 9, "ab" == "ab");
    0
}
