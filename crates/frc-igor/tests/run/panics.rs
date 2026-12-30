//! Panics at every call of a few functions in turn, and says what is dropped on the way out. The argument chooses an ending
//! that no panic may pass.

use std::cell::{Cell, RefCell};
use std::hint::black_box;
use std::panic::{AssertUnwindSafe, catch_unwind, panic_any, resume_unwind};
use std::rc::Rc;

thread_local! {
    /// How many calls are left until one panics.
    static LEFT: Cell<u32> = const { Cell::new(u32::MAX) };
    static LOG: RefCell<String> = RefCell::new(String::new());
}

#[inline(never)]
fn step(what: &str) {
    LOG.with_borrow_mut(|log| log.push_str(what));
    let left = LEFT.get();
    LEFT.set(left.wrapping_sub(1));
    if left == 0 {
        panic_any(what.len());
    }
}

struct Noisy(&'static str);

impl Noisy {
    fn new(name: &'static str) -> Self {
        step(name);
        Noisy(name)
    }
}

impl Drop for Noisy {
    fn drop(&mut self) {
        LOG.with_borrow_mut(|log| {
            log.push('~');
            log.push_str(self.0);
        });
    }
}

trait Speak {
    fn speak(&self, _: [u64; 9], last: Noisy) -> Result<Noisy, Noisy>;
}

impl Speak for Noisy {
    fn speak(&self, many: [u64; 9], last: Noisy) -> Result<Noisy, Noisy> {
        step("speak");
        if many[8] == 8 { Err(last) } else { Ok(Noisy::new("answer")) }
    }
}

struct Pair {
    first: Noisy,
    second: Option<Box<dyn Speak>>,
    third: Noisy,
}

fn pair() -> Pair {
    Pair { first: Noisy::new("a"), second: Some(Box::new(Noisy::new("b"))), third: Noisy::new("c") }
}

fn asks(pair: &Pair, n: u64) -> Result<Noisy, Noisy> {
    let kept = Noisy::new("kept");
    let answer = pair.second.as_ref().unwrap().speak([n, 1, 2, 3, 4, 5, 6, 7, n], Noisy::new("last"))?;
    step("asked");
    drop(kept);
    Ok(answer)
}

/// Moves one field out, so that the rest is dropped piece by piece.
fn takes_apart(pair: Pair) -> Noisy {
    let first = pair.first;
    step("apart");
    drop(pair.third);
    step("further");
    first
}

/// More than a page of frame, and a loop that owns something.
fn large(n: usize) -> u64 {
    let much = black_box([n as u64; 1500]);
    let mut all = Vec::new();
    for name in ["x", "y", "z"] {
        all.push(Noisy::new(name));
        if all.len() == n {
            step("break");
            break;
        }
    }
    much[n] + all.iter().map(|one| one.0.len() as u64).sum::<u64>()
}

/// The calls come from the standard library here.
fn through_library() -> Vec<i32> {
    let guard = Rc::new(Noisy::new("guard"));
    let mut all = vec![3, 1, 2, 5, 4];
    let copy = Rc::clone(&guard);
    all.sort_by(move |a, b| {
        step(copy.0);
        a.cmp(b)
    });
    all.iter().map(|n| (n, Noisy::new("mapped"))).filter(|(n, _)| **n > 3).map(|(n, _)| *n).collect()
}

/// Catches in the middle and goes on.
fn catches() -> u32 {
    let outside = Noisy::new("outside");
    let caught = catch_unwind(AssertUnwindSafe(|| {
        let _inside = Noisy::new("inside");
        step("in");
        7
    }));
    match caught {
        Ok(n) => n,
        Err(what) if what.is::<usize>() && outside.0.len() == 7 => {
            step("again");
            resume_unwind(what)
        }
        Err(_) => 1,
    }
}

fn everything() -> String {
    let pair = pair();
    let mut out = String::new();
    for n in [7, 8] {
        match asks(&pair, n) {
            Ok(yes) => out += yes.0,
            Err(no) => out += no.0,
        }
    }
    let first = takes_apart(pair);
    let n = large(2);
    format!("{out} {} {n} {:?} {}", first.0, through_library(), catches())
}

extern "C" fn foreign(n: u32) -> u32 {
    let _noisy = Noisy::new("foreign");
    if n == 1 { panic!("in a C function") } else { n } // ubs:ignore - this program is about panics
}

/// Owns something while it calls a function that no panic leaves. That one drops what it owns before the program ends, but
/// only if the search for somebody who catches the panic gets through here. In `main` no call would show a mistake: they
/// all lead to the same place, so the table names them together.
#[inline(never)]
fn around_foreign(n: u32) -> u32 {
    let around = Noisy::new("around");
    let given_back = foreign(n);
    step("behind");
    given_back + around.0.len() as u32
}

struct Panics;

impl Drop for Panics {
    fn drop(&mut self) {
        panic!("while dropping"); // ubs:ignore - this program is about panics
    }
}

fn main() {
    let which: u32 = std::env::args().nth(1).map_or(0, |a| a.parse().unwrap());
    match which {
        0 => {
            std::panic::set_hook(Box::new(|_| {}));
            let mut calls = 0;
            loop {
                LEFT.set(calls);
                let result = catch_unwind(everything);
                let log = LOG.take();
                match result {
                    Ok(text) => {
                        println!("{calls}: {log} = {text}");
                        break;
                    }
                    Err(what) => println!("{calls}: {log} ! {:?}", what.downcast_ref::<usize>()),
                }
                calls += 1;
            }
        }
        1 => {
            let _first = Noisy::new("first");
            panic!("out of main"); // ubs:ignore - this program is about panics
        }
        2 => println!("{}", foreign(black_box(1))),
        3 => {
            let _second = Panics;
            panic!("the first"); // ubs:ignore - this program is about panics
        }
        4 => {
            let thread = std::thread::Builder::new().name("other".into()).spawn(|| {
                let _noisy = Noisy::new("noisy");
                panic!("in a thread") // ubs:ignore - this program is about panics
            });
            println!("{:?}", thread.unwrap().join().unwrap_err().downcast_ref::<&str>());
        }
        5 => {
            let result = catch_unwind(|| drop(Panics));
            println!("{:?}", result.unwrap_err().downcast_ref::<&str>());
        }
        6 => println!("{}", [1, 2, 3][black_box(3)]),
        7 => println!("{}", around_foreign(black_box(1))),
        8 => println!("{}", around_foreign(black_box(2))),
        _ => println!("{}", foreign(black_box(2))),
    }
}
