//! Prints backtraces from many kinds of code. The argument chooses where the last one comes from, a panic.

use std::backtrace::Backtrace;
use std::fmt;
use std::hint::black_box;

mod inner {
    /// Its name has two parts.
    pub fn called(depth: u32) {
        if depth == 0 {
            super::here("called");
        } else {
            called(depth - 1);
        }
    }

    pub struct Pair<T>(pub T, pub T);

    impl<T: Copy + std::ops::Add<Output = T>> Pair<T> {
        #[inline]
        pub fn sum(&self) -> T {
            super::here("a generic method");
            self.0 + self.1
        }

        #[inline(always)]
        pub fn always(&self) -> T {
            super::here("a function that is always inlined");
            self.sum()
        }
    }
}

fn here(what: &str) {
    println!("{what}\n{}", Backtrace::force_capture());
}

/// Its code counts as code of this file, because the attribute is absent.
macro_rules! twice {
    ($what:expr) => {
        $what;
        here("a macro");
        $what
    };
}

/// Its code counts as code of the line that uses it.
#[collapse_debuginfo(yes)]
macro_rules! collapsed {
    ($what:expr) => {{
        here("a collapsed macro");

        $what
    }};
}

struct Dropped(&'static str);

impl Drop for Dropped {
    fn drop(&mut self) {
        here(self.0);
    }
}

struct Shown;

impl fmt::Display for Shown {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        here("a function behind a pointer");
        f.write_str("shown")
    }
}

/// The calls in one expression are on several lines, and each has its own row.
fn chain(numbers: &[i32]) -> i32 {
    numbers
        .iter()
        .map(|n| {
            if *n == 2 {
                here("a closure in an iterator");
            }
            n * 2
        })
        .filter(|n| n % 4 == 0)
        .fold(0, |sum, n| {
            here("the end of a chain");
            sum
                + n
        })
}

fn fails(which: u32) -> i32 {
    let (zero, max) = (black_box(0), black_box(i32::MAX));
    match which {
        1 => {
            max
                + 1
        }
        2 => [1, 2, 3][black_box(3_usize)],
        3 => None.expect("a number"),
        4 => {
            let _first = Dropped("dropped by a panic");
            Some(1).map(|n| n / zero).unwrap()
        }
        5 => {
            assert_eq!(
                zero, 1,
                "over several lines"
            );
            0
        }
        6 => Result::<i32, String>::Err("text".into()).unwrap(),
        7 => {
            let mut all: Vec<i32> = vec![3, 1, 2];
            all.sort_by(|a, b| if *a == 2 { panic!("while sorting") } else { a.cmp(b) });
            all[0]
        }
        _ => 0,
    }
}

fn main() {
    let which = std::env::args().nth(1).map_or(0, |a| a.parse().unwrap());
    inner::called(2);
    println!("{}", inner::Pair(1, 2).always());
    twice!(inner::Pair(1.5, 2.5).sum());
    collapsed!(here("in a collapsed macro"));
    {
        let _a = Dropped("the end of a scope");
        let _b = Box::new(Dropped("a box")) as Box<dyn Send>;
    }
    println!("{Shown}");
    println!("{}", chain(&[1, 2, 3]));
    std::thread::spawn(|| here("another thread")).join().unwrap();
    println!("{}", fails(which));
}
