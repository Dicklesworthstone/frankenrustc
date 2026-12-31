//! Slices: sorting, searching, chunks and iterators over them.
#![no_std]
#![no_main]

mod support;

use support::say;

/// Numbers that look random and are the same every time.
struct Random(u64);

impl Iterator for Random {
    type Item = u64;

    fn next(&mut self) -> Option<u64> {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        Some(self.0)
    }
}

#[unsafe(no_mangle)]
extern "C" fn main() -> i32 {
    let mut random = Random(0x1234_5678_9ABC_DEF1);
    let mut numbers = [0u32; 700];
    numbers.iter_mut().zip(&mut random).for_each(|(place, n)| *place = (n >> 40) as u32 % 5000);
    let sum: u64 = numbers.iter().map(|n| u64::from(*n)).sum();
    numbers.sort_unstable();
    say!("{} {} {:?} {:?}", numbers.is_sorted(), sum, &numbers[..5], &numbers[695..]);
    say!("{:?} {:?}", numbers.binary_search(&numbers[350]).is_ok(), numbers.binary_search(&5000));
    say!("{}", numbers.partition_point(|n| *n < 2500));

    let mut pairs: [(i8, char); 26] = core::array::from_fn(|n| ((n as i8 * 7) % 13 - 6, (b'a' + n as u8) as char));
    pairs.sort_unstable_by(|a, b| b.0.cmp(&a.0).then(a.1.cmp(&b.1)));
    say!("{pairs:?}");
    pairs.rotate_left(5);
    pairs[..10].reverse();
    let (small, large) = pairs.split_at(13);
    say!("{:?} {:?}", small.iter().map(|pair| pair.1).max(), large.iter().rev().step_by(3).last());
    for (n, window) in numbers.windows(3).enumerate().filter(|(_, w)| w[0] == w[1] && w[1] == w[2]).take(4) {
        say!("{n}: {window:?}");
    }
    say!("{:?}", numbers.chunks_exact(100).map(|chunk| chunk.iter().fold(0u32, |a, n| a ^ n)).max_by_key(|n| n % 97));
    let mut floats = [2.5, -1.0, f32::NAN, 0.0, -0.0, f32::INFINITY];
    floats.sort_unstable_by(f32::total_cmp);
    say!("{floats:?}");
    0
}
