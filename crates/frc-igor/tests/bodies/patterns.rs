//! Patterns that fit every value, patterns that leave some over, and patterns that no value reaches.
#![feature(never_patterns, never_type)]
#![allow(dead_code, unused, incomplete_features)]

use std::io::ErrorKind;
use std::net::IpAddr;

pub enum Void {}

pub enum Shape {
    Point,
    Circle(u8),
    Box { width: Option<u8>, height: bool },
}

#[derive(PartialEq, Eq)]
pub struct Version(u8, u8);

const FIRST: Version = Version(1, 0);
const SMALL: u8 = 9;

mod hidden {
    pub struct Secret {
        pub number: u8,
        never: super::Void,
    }

    pub fn here(value: Option<Secret>) -> u8 {
        match value {
            None => 0,
        }
    }
}

// Every value fits.

pub fn numbers(a: u8, b: i8, c: char, d: usize, e: i128) -> u32 {
    let one = match a {
        0 => 0,
        1..=9 => 1,
        10..200 => 2,
        200.. => 3,
    };
    let two = match b {
        i8::MIN..0 => 0,
        0 => 1,
        1..=i8::MAX => 2,
    };
    let three = match c {
        '\0'..='\u{D7FF}' => 0,
        '\u{E000}'..='\u{10FFFF}' => 1,
    };
    let four = match d {
        0..5 => 0,
        5.. => 1,
    };
    let five = match e {
        ..0 => 0,
        0.. => 1,
    };
    one + two + three + four + five
}

pub fn nested(shape: Shape, pair: (bool, Option<&Shape>), more: &&Option<bool>) -> u8 {
    let one = match shape {
        Shape::Point | Shape::Circle(0) => 0,
        Shape::Box { width: None, .. } => 1,
        Shape::Box { width: Some(n), height: true } => n,
        Shape::Box { height: false, .. } | Shape::Circle(1..) => 2,
    };
    let two = match pair {
        (true, None) | (false, None | Some(Shape::Point)) => 0,
        (_, Some(Shape::Circle(n))) => *n,
        (true, Some(Shape::Point)) => 1,
        (_, Some(Shape::Box { .. })) => 2,
    };
    let three = match more {
        Some(true | false) => 0,
        None => 1,
    };
    one + two + three
}

pub fn lists(all: &[u8], two: [bool; 2], none: [Void; 0], text: &str) -> usize {
    let one = match all {
        [] => 0,
        [0, .., 0] => 1,
        [_] => 2,
        [first, middle @ .., 1..] => middle.len(),
        [1.., rest @ .., 0] => rest.len(),
    };
    let two = match two {
        [true, _] => 0,
        [.., true] => 1,
        [false, false] => 2,
    };
    let [] = none;
    let four = match text {
        "a" | "b" => 0,
        _ => 1,
    };
    one + two + four
}

pub fn without_values(a: Result<u8, Void>, b: Result<(u8, !), Shape>, c: Void, d: Option<hidden::Secret>) -> u8 {
    let Ok(one) = a;
    let Err(two) = b;
    if let Some(hidden::Secret { number, .. }) = d {
        return number;
    }
    match c {}
}

pub fn loops(all: Vec<(u8, Shape)>) -> u32 {
    let mut sum = 0;
    for (n, _) in all {
        sum += u32::from(n);
    }
    let (a, b): (u32, u32);
    (a, b) = (sum, 1);
    a + b
}

pub fn alternatives_with_a_guard(a: Option<u8>, b: Option<u8>) -> u8 {
    match (a, b) {
        (Some(n), _) | (_, Some(n)) if n > 3 => n,
        (Some(n), None) | (None, Some(n)) => n,
        (None, None) => 0,
        (Some(_), Some(_)) => 1,
    }
}

// A value is left over.

pub fn missing_numbers(a: u8, b: i8, c: char, d: usize) -> u32 {
    let one = match a {
        0..=9 => 1,
        11..=255 => 2,
    };
    let two = match b {
        ..0 => 1,
        1.. => 2,
    };
    let three = match c {
        '\0'..='\u{D7FF}' => 1,
        '\u{E001}'.. => 2,
    };
    let four = match d {
        0..=0xffff_ffff_ffff_ffff => 1,
    };
    one + two + three + four
}

pub fn missing_shape(shape: &Shape) -> u8 {
    match shape {
        Shape::Point => 0,
        Shape::Circle(1..) => 1,
        Shape::Box { width: Some(_), .. } => 2,
        Shape::Box { height: true, .. } => 3,
    }
}

pub fn missing_because_of_a_guard(value: Option<u8>) -> u8 {
    match value {
        None => 0,
        Some(n) if n > 0 => n,
        Some(n @ 1..) => n,
    }
}

pub fn missing_lists(all: &[u8], two: [Option<u8>; 2], text: &str, version: Version) -> u8 {
    let one = match all {
        [] | [_] => 0,
        [_, _, _, ..] => 1,
    };
    let two = match two {
        [None, ..] | [.., None] => 0,
    };
    let three = match text {
        "a" => 0,
        "b" => 1,
    };
    let four = match version {
        FIRST => 0,
    };
    one + two + three + four
}

pub fn missing_from_another_crate(kind: ErrorKind, address: IpAddr) -> u8 {
    let one = match address {
        IpAddr::V4(_) => 0,
        IpAddr::V6(_) => 1,
    };
    match kind {
        ErrorKind::NotFound => 0,
        ErrorKind::TimedOut => 1,
    }
}

pub fn hidden_from_here(value: Option<hidden::Secret>) -> u8 {
    match value {
        None => 0,
    }
}

pub fn behind_a_pointer(value: *const Result<u8, Void>, other: &Void) -> u8 {
    match other {}
}

pub fn missing_in_let(value: Option<u8>, all: &[u8], Some(n): Option<u8>) -> u8 {
    let Some(one) = value;
    let [two, ..] = all;
    let (three, Shape::Point) = (1, Shape::Point);
    let mut four = 0;
    (four, Some(_)) = (1, value);
    one + two + three
}

pub fn missing_in_a_loop(all: Vec<Option<u8>>) -> u32 {
    let mut sum = 0;
    for Some(n) in all {
        sum += u32::from(n);
    }
    sum
}

pub fn missing_in_a_closure(all: Vec<Option<u8>>) -> Vec<u8> {
    all.into_iter().map(|Some(n)| n).collect()
}

pub fn wrong_nevers(value: Option<u8>, void: Result<u8, Void>) -> u8 {
    let one = match value {
        Some(!),
        None => 0,
    };
    let two = match void {
        Ok(n) => n,
        Err(!),
    };
    one + two
}

pub fn conflicts(mut a: Option<String>, mut b: (String, String), c: Option<u8>) {
    let ref mut one @ (ref two, _) = b;
    let three @ Some(ref four) = a else { return };
    let ref mut five @ Some(ref mut six) = c else { return };
    let seven @ Some(eight) = c else { return };
    let ref nine @ Some(ref ten) = c else { return };
}

// No value gets there, or the pattern always fits.

pub fn not_reached(a: u8, shape: Shape, all: &[bool], text: &str) -> u8 {
    let one = match a {
        0..=100 => 0,
        50 => 1,
        20 | 150 | 30..=40 => 2,
        _ => 3,
        255 => 4,
    };
    let two = match shape {
        Shape::Circle(1 | 1) => 0,
        Shape::Circle(_) | Shape::Point => 1,
        Shape::Point => 2,
        Shape::Box { width: None | Some(0..=255), height: true | false | true } => 3,
    };
    let three = match all {
        [] => 0,
        [_, ..] => 1,
        [.., true] => 2,
    };
    let four = match text {
        "a" => 0,
        "a" => 1,
        SMALL_TEXT => 2,
        _ => 3,
    };
    one + two + three + four
}

const SMALL_TEXT: &str = "a";

pub fn not_reached_without_values(a: Result<u8, Void>, b: &Result<u8, Void>, c: Option<Void>) -> u8 {
    let one = match a {
        Ok(n) => n,
        Err(_) => 0,
    };
    let two = match b {
        Ok(n) => *n,
        Err(_) => 0,
    };
    let three = match c {
        None => 0,
        Some(_) => 1,
    };
    one + two + three
}

pub fn always(a: u8, pair: (u8, u8), version: Version) -> u8 {
    if let n = a {
        return n;
    }
    if let (0.., _) = pair {
        return 1;
    }
    while let Version(..) = version {
        break;
    }
    let (first, _) = pair else { return 2 };
    let (
        second,
        _,
    ) = pair
    else {
        return 3;
    };
    if let n = a && n > 3 {
        return 4;
    }
    match a {
        n if let m = n => m,
        n => n,
    }
}

pub fn named_like_a_variant(shape: &Shape) -> u8 {
    match shape {
        Point => 0,
        Circle => 1,
    }
}

pub fn ends(a: u8, b: i32, c: (u8, bool)) -> u8 {
    let one = match a {
        0..=100 => 0,
        100..=200 => 1,
        200 | 201..=255 => 2,
    };
    let two = match b {
        i32::MIN..0 => 0,
        1..5 => 1,
        6.. => 2,
        _ => 3,
    };
    let three = match c {
        (0..=5, true) => 0,
        (5..=255, false) => 1,
        (5..=9, true) => 2,
        (1..5, _) => 3,
        _ => 4,
    };
    one + two + three
}

// Large tables, for which the rows are sorted.

pub fn many_texts(text: &str) -> u8 {
    match text {
        "a" | "b" | "c" | "d" | "e" | "f" | "g" | "h" | "i" | "j" | "k" | "l" | "m" | "n" | "o" | "p" | "q" | "r" => 0,
        "s" | "t" | "u" | "v" | "w" | "x" | "y" | "z" | "0" | "1" | "2" | "3" | "4" | "5" | "6" | "7" | "8" | "9" => 1,
        "k" | "ab" => 2,
        "9" => 3,
        "cd" => 4,
        _ => 5,
        "ef" => 6,
    }
}

pub fn many_numbers(n: u8, flag: bool) -> u8 {
    match (n, flag) {
        (0 | 2 | 4 | 6 | 8 | 10 | 12 | 14 | 16 | 18 | 20 | 22 | 24 | 26 | 28 | 30 | 32 | 34 | 36 | 38, true) => 0,
        (1 | 3 | 5 | 7 | 9 | 11 | 13 | 15 | 17 | 19 | 21 | 23 | 25 | 27 | 29 | 31 | 33 | 35 | 37 | 39, _) => 1,
        (0..=38, false) => 2,
        (30..=60, _) => 3,
        (60..=99 | 101..250, true) => 4,
        (6, true) => 5,
        (61..=249, false) => 6,
        (251.., _) => 7,
    }
}

#[rustfmt::skip]
#[derive(Clone, Copy)]
pub enum Letter {
    A, B, C, D, E, F, G, H, I, J, K, L, M, N, O, P, Q, R, S, T, U, V, W, X, Y, Z,
    Aa, Bb, Cc, Dd, Ee, Ff, Gg(Option<bool>), Hh, Ii,
}

#[rustfmt::skip]
pub fn many_letters(letter: Letter) -> u8 {
    use Letter::*;
    let one = match letter {
        A => 0, B => 1, C => 2, D => 3, E => 4, F => 5, G => 6, H => 7, I => 8, J => 9, K => 10, L => 11, M => 12,
        N => 13, O => 14, P => 15, Q => 16, R => 17, S => 18, T => 19, U => 20, V => 21, W => 22, X => 23, Y => 24,
        Z => 25, Aa => 26, Bb => 27, Cc => 28, Dd => 29, Ee => 30, Ff => 31, Gg(None) => 32, Gg(Some(true)) => 33,
        Hh => 34, C => 35, Ii => 36, Gg(None | Some(false)) => 37,
    };
    let two = match letter {
        A => 0, B => 1, C => 2, D => 3, E => 4, F => 5, G => 6, H => 7, I => 8, J => 9, K => 10, L => 11, M => 12,
        N => 13, O => 14, P => 15, Q => 16, R => 17, S => 18, T => 19, U => 20, V => 21, W => 22, X => 23, Y => 24,
        Z => 25, Aa => 26, Bb => 27, Cc => 28, Dd => 29, Ee => 30, Ff => 31, Gg(None) => 32, Gg(Some(true)) => 33,
        Hh => 34, Ii => 35,
    };
    one + two
}

pub fn floats(f: f64) -> u8 {
    match f {
        0.0..=1.0 => 0,
        0.5 => 1,
        1.0..2.0 => 2,
        1.0..=1.5 => 3,
        f64::NEG_INFINITY..0.0 => 4,
        _ => 5,
    }
}

/// The test asks for all messages, whatever the program allows.
pub fn allowed(a: u8) -> u8 {
    #[allow(unreachable_patterns)]
    match a {
        _ => 0,
        1 => 1,
    }
}
