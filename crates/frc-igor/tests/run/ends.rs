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
        22 => println!("nothing"),
        _ => bytes(which),
    }
}

/// Makes values out of bytes that nobody chose. `rustc` knows which types do not allow that, and these end the program with
/// a message that names the type, with the path of its definition.
#[allow(deprecated, invalid_value, unreachable_code)]
fn bytes(which: u32) {
    use std::convert::Infallible as Never;
    use std::mem::{MaybeUninit, uninitialized, zeroed};
    // SAFETY: for the types in the first case all of these are values. The others never come back.
    unsafe {
        match which {
            23 => {
                let none: (u8, Option<&str>, u64) = zeroed();
                let ones: (bool, i32) = uninitialized();
                println!("{none:?} {:?} {ones:?}", zeroed::<Option<Box<i32>>>());
                println!("{:?} {:?}", zeroed::<char>(), zeroed::<[&str; 0]>());
                MaybeUninit::<()>::uninit().assume_init();
            }
            24 => println!("{:p}", zeroed::<&u8>()),
            // This one is no scalar, and only a field of a field does not allow zeros.
            25 => println!("{:?}", zeroed::<(u64, (u8, &str), u64)>().0),
            26 => match zeroed::<Never>() {},
            27 => println!("{:?}", uninitialized::<char>()),
            28 => match MaybeUninit::<Never>::uninit().assume_init() {},
            // The bytes are no zeros, so this is about the alignment of what the reference leads to.
            29 => println!("{:?}", uninitialized::<(u64, (u8, &u64), u64)>().0),
            _ => println!("nothing either"),
        }
    }
}
