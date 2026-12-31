//! Mistakes that a program notices itself. The first argument says which one.
#![no_std]
#![no_main]

mod support;

use core::cell::RefCell;
use core::ffi::{CStr, c_char};
use core::hint::black_box;

use support::say;

/// # Safety
///
/// `words` has to point to `count` texts that end with a zero.
unsafe fn argument(count: i32, words: *const *const c_char) -> Option<&'static str> {
    if count < 2 {
        return None;
    }
    // SAFETY: See above.
    unsafe { CStr::from_ptr(*words.add(1)) }.to_str().ok()
}

#[unsafe(no_mangle)]
extern "C" fn main(count: i32, words: *const *const c_char) -> i32 {
    // SAFETY: The system calls this and promises it.
    let word = unsafe { argument(count, words) };
    let which: u32 = word.and_then(|word| word.parse().ok()).unwrap_or(0);
    let numbers = black_box([1, 2, 3]);
    let n = black_box(which as usize);
    say!("{which}");
    match which {
        0 => return 3,
        1 => say!("{}", numbers[n + 2]),
        2 => say!("{:?}", &numbers[n..n - 1]),
        3 => say!("{}", black_box(i32::MAX) + which as i32),
        4 => say!("{}", black_box(250u8) * which as u8),
        5 => say!("{}", -black_box(i64::MIN)),
        6 => say!("{}", 1u16 << black_box(which + 10)),
        7 => say!("{}", 100 / black_box(which - 7)),
        8 => say!("{}", black_box(i32::MIN) % black_box(-1)),
        9 => say!("{:?}", numbers.iter().find(|n| **n > 3).unwrap()),
        10 => say!("{:?}", "ten".parse::<u8>().expect("a number")),
        11 => {
            let cell = RefCell::new(1);
            let _first = cell.borrow_mut();
            say!("{}", cell.borrow());
        }
        12 => assert_eq!(numbers.len(), n, "with {} words", count),
        13 => unreachable!("this is {n}"),
        14 => say!("{}", &"Straße"[..black_box(5)]),
        15 => say!("{:?}", char::from_digit(1, black_box(99))),
        16 => numbers.clone().copy_from_slice(&numbers[1..]),
        _ => {}
    }
    0
}
