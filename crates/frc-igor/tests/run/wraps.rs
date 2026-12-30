//! Arithmetic that a build with `-Coverflow-checks=no` lets wrap, and errors that no option turns off. The argument says
//! which error ends the program, or 0 for none.

use std::hint::black_box;
use std::ops::{Add, Mul, Neg, Shl, Shr, Sub};

macro_rules! all {
    ($($t:ty)*) => {$(
        let (least, most, one) = black_box((<$t>::MIN, <$t>::MAX, 1 as $t));
        println!("{} {} {} {}", stringify!($t), most + one, least - one, most * (one + one));
        println!("  {} {}", most << (<$t>::BITS + black_box(1)), most >> (<$t>::BITS + black_box(2)));
        // These functions come from another crate, where the checks were on or off when it was compiled.
        println!("  {} {} {}", Add::add(most, one), Sub::sub(least, one), Mul::mul(most, one + one));
        println!("  {} {}", Shl::shl(most, <$t>::BITS + black_box(3)), Shr::shr(most, <$t>::BITS + black_box(4)));
        println!("  {} {}", [most, one].iter().sum::<$t>(), [most, most].iter().product::<$t>());
    )*};
}

macro_rules! signed {
    ($($t:ty)*) => {$(
        let least = black_box(<$t>::MIN);
        println!("{} {} {}", stringify!($t), -least, Neg::neg(least));
    )*};
}

fn main() {
    all!(i8 i16 i32 i64 i128 isize u8 u16 u32 u64 u128 usize);
    signed!(i8 i16 i32 i64 i128 isize);
    let (zero, least, list) = black_box((0, i32::MIN, [1, 2, 3]));
    match std::env::args().nth(1).as_deref() {
        Some("1") => println!("{}", 7 / zero),
        Some("2") => println!("{}", 7 % zero),
        Some("3") => println!("{}", least / (zero - 1)),
        Some("4") => println!("{}", least % (zero - 1)),
        Some("5") => println!("{}", list[3 + zero as usize]),
        _ => {}
    }
}
