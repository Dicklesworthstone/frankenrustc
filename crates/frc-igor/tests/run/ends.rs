//! The argument chooses how the program ends. Every panic names its place.

use std::cell::RefCell;
use std::hint::black_box;

#[track_caller]
fn outer(n: usize) -> u8 {
    inner(n)
}

#[track_caller]
fn inner(n: usize) -> u8 {
    [1u8, 2, 3][black_box(n)]
}

#[track_caller]
fn tracked(n: Option<i32>) -> i32 {
    n.unwrap()
}

/// 512 bytes of frame and more, a thousand times.
fn deep(n: u64) -> u64 {
    let a = black_box([n; 64]);
    if n == 0 { a[0] } else { deep(n - 1) + a[3] }
}

/// Runs into the guard page, which only a frame that touches every page finds.
#[expect(unconditional_recursion)]
fn endless(n: u64) -> u64 {
    let a = black_box([n; 2000]);
    endless(n + 1) + a[3]
}

fn main() {
    let which: u32 = std::env::args().nth(1).map_or(0, |a| a.parse().unwrap());
    let (zero, one, max) = (black_box(0), black_box(1), black_box(i32::MAX));
    println!("start {which} {}", std::panic::Location::caller());
    match which {
        1 => println!("{}", max + one),
        2 => println!("{}", one / zero),
        3 => println!("{}", one % zero),
        4 => println!("{}", [1, 2][black_box(2usize)]),
        5 => println!("{}", outer(5)),
        6 => println!("{}", tracked(None)),
        7 => println!("{:?}", &"héllo"[0..black_box(2)]),
        8 => println!("{:?}", &[1, 2, 3][black_box(3)..black_box(2)]),
        9 => panic!("with {} words", 2),
        10 => println!("{}", -black_box(i32::MIN)),
        11 => println!("{}", 1u8 << black_box(9)),
        12 => println!("{}", black_box(i32::MIN) / black_box(-1)),
        13 => assert_eq!(one, 2, "numbers"),
        14 => println!("{}", black_box(Vec::<i32>::new())[0]),
        15 => unreachable!(),
        16 => {
            let cell = RefCell::new(1);
            let _a = cell.borrow_mut();
            let _b = cell.borrow_mut();
        }
        17 => std::process::exit(3),
        18 => println!("{}", deep(1000)),
        19 => println!("{}", endless(0)),
        20 => println!("{:?}", "x".parse::<i32>().expect("a number")),
        21 => println!("{}", usize::MAX - black_box(usize::MAX - 1) - black_box(2)),
        _ => println!("nothing"),
    }
}
