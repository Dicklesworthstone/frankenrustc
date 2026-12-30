//! Every integer type with every operation, on values near the limits. The argument is the name of a type, `others` for
//! what comes after them, or 0 for everything.
#![feature(signed_bigint_helpers, uint_carryless_mul)]

use std::fmt::Debug;
use std::hint::black_box;

fn show<T: Debug>(what: &str, value: T) {
    println!("{what} = {value:?}");
}

macro_rules! binary {
    ($t:ty, $a:expr, $b:expr) => {{
        let (a, b): ($t, $t) = (black_box($a), black_box($b));
        println!("{} {a} {b}", stringify!($t));
        println!("  {:?} {:?} {:?}", a.wrapping_add(b), a.wrapping_sub(b), a.wrapping_mul(b));
        println!("  {:?} {:?} {:?}", a.checked_add(b), a.checked_sub(b), a.checked_mul(b));
        println!("  {:?} {:?}", a.checked_div(b), a.checked_rem(b));
        println!("  {:?} {:?} {:?}", a.overflowing_add(b), a.overflowing_sub(b), a.overflowing_mul(b));
        println!("  {:?} {:?} {:?}", a.saturating_add(b), a.saturating_sub(b), a.saturating_mul(b));
        println!("  {:?} {:?} {:?} {:?}", a & b, a | b, a ^ b, !a);
        println!("  {} {} {} {} {} {}", a == b, a != b, a < b, a <= b, a > b, a >= b);
        println!("  {:?} {:?} {:?}", a.cmp(&b), a.max(b), a.min(b));
    }};
}

macro_rules! unary {
    ($t:ty, $a:expr) => {{
        let a: $t = black_box($a);
        println!("{} {a}", stringify!($t));
        println!("  {} {} {}", a.count_ones(), a.leading_zeros(), a.trailing_zeros());
        println!("  {} {} {}", a.swap_bytes(), a.reverse_bits(), a.wrapping_neg());
        for s in [0u32, 1, 3, 7, 8, 15, 31, 63, 64, 100, 127] {
            let s = black_box(s);
            println!("  by {s}: {:?} {:?}", a.wrapping_shl(s), a.wrapping_shr(s));
            println!("  by {s}: {:?} {:?}", a.checked_shl(s), a.checked_shr(s));
            println!("  by {s}: {:?} {:?}", a.rotate_left(s), a.rotate_right(s));
        }
        println!("  {} {} {} {} {}", a as u8, a as i8, a as u16, a as i16, a as u32);
        println!("  {} {} {} {} {}", a as i32, a as u64, a as i64, a as u128, a as i128);
        println!("  {} {}", a as f32, a as f64);
    }};
}

fn is_wanted(part: &str) -> bool {
    std::env::args().nth(1).is_none_or(|only| only == "0" || only == part)
}

macro_rules! all {
    ($($t:ty)*) => { $(
        let near: [$t; 10] =
            [0, 1, 2, 7, 100, <$t>::MAX, <$t>::MAX - 1, <$t>::MIN, <$t>::MIN + 1, <$t>::MAX / 3];
        for a in near.into_iter().filter(|_| is_wanted(stringify!($t))) {
            unary!($t, a);
            for b in near {
                binary!($t, a, b);
            }
        }
    )* };
}

macro_rules! constants {
    ($($t:ty)*) => { $(
        let a: $t = black_box(<$t>::MAX / 5);
        show(stringify!($t), (a.wrapping_add(3), a.wrapping_sub(100), a.wrapping_mul(7), a / 3, a % 10));
        show("bits", (a & 0x55, a | 0x2a, a ^ 0x7f, a << 1, a >> 2));
        show("compare", (a == 25, a < 100, a > 5, a >= <$t>::MAX / 5, a <= 0, a != <$t>::MAX));
        show("large", (a.wrapping_add(<$t>::MAX / 2), a & (<$t>::MAX / 7), a ^ <$t>::MIN, a < <$t>::MAX / 2));
    )* };
}

#[expect(clippy::too_many_arguments)]
fn many(a: u8, b: i16, c: u32, d: i64, e: u128, f: i8, g: u64, h: bool, i: char, j: i32) -> String {
    format!("{a} {b} {c} {d} {e} {f} {g} {h} {i} {j}")
}

/// Some of these differ only in their upper 64 bits, or only in their lower ones.
fn which(number: u128) -> &'static str {
    match number {
        0 => "nothing",
        1 => "one",
        0x1_0000_0000_0000_0000 => "one in the upper half",
        0x1_0000_0000_0000_0001 => "one in both",
        0xffff_ffff_8000_0000 => "half of one half",
        u128::MAX => "all",
        _ => "another one",
    }
}

fn which_signed(number: i128) -> i128 {
    match number {
        -1 => 1,
        i128::MIN => 2,
        -0x1_0000_0000_0000_0000 => 3,
        7..=9 => 4,
        _ => number / 3,
    }
}

/// Products with both halves, and those where nothing is carried from one bit to the next.
macro_rules! products {
    ($($signed:ident $unsigned:ident)*) => {$(
        let third = $signed::MAX / 3 * 2 - 1;
        let some = [0, 1, -1, 3, third, !third, $signed::MAX, $signed::MIN, $signed::MIN + 1].map(black_box);
        for a in some {
            for b in some {
                let (u, v) = (a as $unsigned, b as $unsigned);
                println!("{} {a} {b}", stringify!($signed));
                println!("  {:?} {:?}", a.carrying_mul_add(b, b, a), a.carrying_mul(a, b));
                println!("  {:?} {:?}", u.carrying_mul_add(v, v, u), u.carrying_mul(u, v));
                println!("  {} {}", u.carryless_mul(v), v.carryless_mul(v));
            }
        }
    )*};
}

#[repr(u8)]
#[derive(Debug)]
#[allow(dead_code)]
enum Level {
    Low = 3,
    Middle = 4,
    High = 200,
}

#[repr(i128)]
#[derive(Debug, Clone, Copy)]
enum Far {
    Below = -0x1_0000_0000_0000_0000,
    Here = 0,
    Above = 0x1_0000_0000_0000_0000,
}

/// With debug assertions, rustc looks whether there is such a variant, for enums of each size with 128 bits.
fn variants() {
    for number in [3_u8, 4, 200].map(black_box) {
        // SAFETY: There is a variant for each of them.
        println!("{:?}", unsafe { std::mem::transmute::<u8, Level>(number) });
    }
    for far in [Far::Below, Far::Here, Far::Above].map(black_box) {
        // SAFETY: It comes from such a variant.
        let again = unsafe { std::mem::transmute::<i128, Far>(black_box(far as i128)) };
        println!("{again:?} {}", far as i128);
    }
}

fn main() {
    all!(u8 i8 u16 i16 u32 i32 u64 i64 usize isize u128 i128);
    if !is_wanted("others") {
        return;
    }
    constants!(u8 u16 i16 u32 i32 u64 i64 usize isize u128 i128);
    println!("{}", many(1, -2, 3, -4, 5 << 90, -6, 7, true, 'ß', -9));
    for number in
        [0, 1, 2, 1 << 64, (1 << 64) + 1, (1 << 64) + 2, 1 << 65, 0xffff_ffff_8000_0000, u128::MAX, u128::MAX - 1]
    {
        println!("{number:x} is {}, and signed {}", which(black_box(number)), which_signed(black_box(number as i128)));
    }
    for number in [i128::MIN, i128::MIN + 1, -(1 << 64), -(1 << 64) - 1, 7, 8, 9, 10] {
        println!("{number} is {}", which_signed(black_box(number)));
    }
    variants();
    products!(i8 u8 i16 u16 i32 u32 i64 u64 i128 u128);
    let c = black_box('é');
    show("char", (c as u32, c as u8, char::from_u32(black_box(0x1F600)), char::from_u32(black_box(0xD800))));
    let (yes, no) = (black_box(true), black_box(false));
    show("bool", (yes as i32, !no, yes & no, yes ^ yes, yes > no));
}
