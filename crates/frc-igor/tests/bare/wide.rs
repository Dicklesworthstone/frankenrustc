//! Integers of 128 bits, single bits, hashing, and numbers that change their type.
#![no_std]
#![no_main]

mod support;

use core::hash::{Hash, Hasher};
use core::hint::black_box;
use core::num::{NonZeroU16, Wrapping};

use support::say;

/// FNV-1a.
struct Fnv(u64);

impl Hasher for Fnv {
    fn finish(&self) -> u64 {
        self.0
    }
    fn write(&mut self, bytes: &[u8]) {
        for byte in bytes {
            self.0 = (self.0 ^ u64::from(*byte)).wrapping_mul(0x100_0000_01B3);
        }
    }
}

fn hash(value: &impl Hash) -> u64 {
    let mut hasher = Fnv(0xCBF2_9CE4_8422_2325);
    value.hash(&mut hasher);
    hasher.finish()
}

#[derive(Hash)]
enum Message {
    Empty,
    Text(&'static str),
    Both { a: u128, b: Option<char> },
}

#[unsafe(no_mangle)]
extern "C" fn main() -> i32 {
    let mut factorial = 1u128;
    for n in 1..=34 {
        factorial *= black_box(n);
    }
    say!("{factorial} {:?} {:?}", factorial.checked_mul(35), factorial.overflowing_mul(35));
    say!("{} {}", factorial / 0x1_0000_0000_0000_0001, factorial % 1_000_000_007);
    let negative = -(factorial as i128 >> 3);
    say!("{} {} {}", negative / 12345, negative % 12345, negative.rem_euclid(12345));
    say!("{} {} {}", factorial as f64, negative as f32, 1e30f64 as u128);
    say!("{:?} {:?}", u128::from_str_radix("zz123", 36), i128::MIN.checked_abs());
    for n in [0u32, 1, 0x00F0_0100, u32::MAX] {
        let n = black_box(n);
        say!("{} {} {} {}", n.leading_zeros(), n.trailing_zeros(), n.count_ones(), n.rotate_left(9));
        say!("{} {} {:?} {:?}", n.swap_bytes(), n.reverse_bits(), n.checked_ilog2(), n.checked_next_power_of_two());
    }
    for f in [-1.5, 0.99, 255.5, 1e10, f64::NAN] {
        let f = black_box(f);
        say!("{} {} {} {} {}", f as i8, f as u8, f as i64, f as u64 as f32, (f as f32).to_bits());
    }
    say!("{:?} {:?} {}", u8::try_from(300), i8::try_from(-128i64), NonZeroU16::new(7).map_or(0, NonZeroU16::get));
    say!("{} {} {}", 200u8.saturating_add(100), (-100i8).saturating_sub(100), Wrapping(5u8) - Wrapping(6));
    say!("{:?} {}", 7i32.checked_div_euclid(-2), isqrt(1 << 40));
    say!("{:x} {:x}", hash(&Message::Empty), hash(&Message::Text("text")));
    say!("{:x} {:x}", hash(&Message::Both { a: factorial, b: Some('b') }), hash(&[(1u8, -1i16); 3]));
    0
}

fn isqrt(n: u64) -> u64 {
    n.isqrt()
}
