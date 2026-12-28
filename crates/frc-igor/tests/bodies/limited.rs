//! Deciding whether patterns fit every value can take very long, so a crate may allow only so many steps.
#![feature(rustc_attrs)]
#![pattern_complexity_limit = "60"]
#![allow(dead_code, internal_features)]

pub fn short(a: bool, b: bool) -> u8 {
    match (a, b) {
        (true, _) => 0,
        (_, true) => 1,
        _ => 2,
    }
}

pub fn long(all: [bool; 8]) -> u8 {
    match all {
        [true, ..] => 0,
        [_, true, ..] => 1,
        [_, _, true, ..] => 2,
        [_, _, _, true, ..] => 3,
        [.., true, _, _, _] => 4,
        [.., true, _, _] => 5,
        [.., true, _] => 6,
        [.., true] => 7,
        [true, .., false] => 8,
        [_, false, .., false, _] => 9,
        _ => 10,
    }
}
