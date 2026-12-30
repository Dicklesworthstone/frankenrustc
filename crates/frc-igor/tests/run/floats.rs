//! Both float types: arithmetic, comparisons with NaN, conversions beyond the limits, and arguments in float registers.

use std::hint::black_box;

macro_rules! all {
    ($($t:ident)*) => { $(
        let values: [$t; 19] = [
            0.0, -0.0, 1.0, -1.5, 0.1, 1e10, -1e10, 3.9e9, 1.8e19, 9.3e18, <$t>::MAX, <$t>::MIN_POSITIVE,
            <$t>::INFINITY, <$t>::NEG_INFINITY, <$t>::NAN, 255.5, 1.7e38, -1.7e38, 3.3e38,
        ];
        for a in values {
            let a = black_box(a);
            println!("{} {a:?}: {:?} {:?} {:?}", stringify!($t), -a, a.abs(), a.sqrt());
            println!("  {:?} {:?} {:?}", a.floor(), a.trunc(), a.to_bits());
            println!("  {} {} {} {} {}", a as u8, a as i8, a as u16, a as i16, a as u32);
            println!("  {} {} {} {} {}", a as i32, a as u64, a as i64, a as usize, a as isize);
            println!("  {} {}", a as u128, a as i128);
            println!("  {:?} {:?}", a as f32, a as f64);
            for b in values {
                let b = black_box(b);
                println!("  {b:?}: {:?} {:?} {:?} {:?} {:?}", a + b, a - b, a * b, a / b, a % b);
                println!("    {} {} {} {} {} {}", a == b, a != b, a < b, a <= b, a > b, a >= b);
                println!("    {:?} {:?}", a.partial_cmp(&b), a.total_cmp(&b));
                if a < b {
                    println!("    less");
                } else if a == b {
                    println!("    same");
                } else {
                    println!("    neither");
                }
            }
        }
    )* };
}

#[expect(clippy::too_many_arguments)]
fn mixed(a: f64, b: i32, c: f32, d: u64, e: f64, f: f32, g: f64, h: f64, i: f64, j: f64, k: f64, l: f32) -> (f64, u64) {
    (a + b as f64 + c as f64 * e - f as f64 + g * h + i / j + k * l as f64, d + 1)
}

#[derive(Debug, Clone, Copy)]
struct Vector {
    x: f32,
    y: f32,
}

#[derive(Debug, Clone, Copy)]
struct Mixed {
    x: f64,
    n: u32,
}

fn double(v: Vector) -> Vector {
    Vector { x: v.x * 2.0, y: v.y * 2.0 }
}

fn grow(v: Mixed) -> Mixed {
    Mixed { x: v.x + 0.5, n: v.n + 1 }
}

fn main() {
    all!(f32 f64);
    println!("{:?}", mixed(1.0, 2, 3.0, 4, 5.0, 6.0, 7.0, 8.0, 9.0, 10.0, 11.0, 12.0));
    println!("{:?}", double(black_box(Vector { x: 1.0, y: -2.0 })));
    println!("{:?}", grow(black_box(Mixed { x: 1.0, n: 7 })));
    println!("{:?}", "3.25e2 -7.5 inf x".split(' ').map(|s| s.parse::<f64>()).collect::<Vec<_>>());
    for n in [0u64, 1, 1 << 53, (1 << 53) + 1, u64::MAX, u64::MAX / 2, 1 << 63, (1 << 63) + 1025] {
        println!("{} {}", black_box(n) as f64, black_box(n) as f32);
    }
}
