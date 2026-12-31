//! Statics that point to others and to functions, and everything that changes behind a shared reference.
#![no_std]
#![no_main]

mod support;

use core::cell::{Cell, OnceCell, RefCell};
use core::sync::atomic::{AtomicPtr, AtomicU32, Ordering::SeqCst};

use support::say;

struct Node {
    name: &'static str,
    next: Option<&'static Node>,
    call: fn(u32) -> u32,
}

static FIRST: Node = Node { name: "first", next: Some(&SECOND), call: add_one };
static SECOND: Node = Node { name: "second", next: Some(&THIRD), call: |n| n * 2 };
static THIRD: Node = Node { name: "third", next: None, call: u32::reverse_bits };
static CALLS: AtomicU32 = AtomicU32::new(0);
static LAST: AtomicPtr<Node> = AtomicPtr::new((&raw const FIRST).cast_mut());
static TABLE: [&[u16]; 3] = [&[1, 2, 3], &[], &[500]];
static mut COUNTER: [u64; 4] = [0; 4];

/// Nothing refers to this, but the system calls every function in this section before `main`.
#[used]
#[unsafe(link_section = ".init_array")]
static EARLY: extern "C" fn() = {
    extern "C" fn early() {
        CALLS.store(100, SeqCst);
    }
    early
};

fn add_one(n: u32) -> u32 {
    CALLS.fetch_add(1, SeqCst);
    n + 1
}

#[unsafe(no_mangle)]
extern "C" fn main() -> i32 {
    let mut node = Some(&FIRST);
    let mut number = 20;
    while let Some(Node { name, next, call }) = node {
        number = call(number);
        say!("{name} {number}");
        if let Some(next) = next {
            LAST.store((&raw const **next).cast_mut(), SeqCst);
        }
        node = *next;
    }
    // SAFETY: Only addresses of nodes were stored.
    let last = unsafe { &*LAST.load(SeqCst) };
    say!("{} {} {}", last.name, core::ptr::eq(last, &THIRD), CALLS.swap(9, SeqCst));
    say!("{:?} {:?}", CALLS.compare_exchange(9, 10, SeqCst, SeqCst), CALLS.compare_exchange(9, 11, SeqCst, SeqCst));
    say!("{:?} {}", TABLE, TABLE.iter().flat_map(|row| row.iter()).sum::<u16>());
    for n in 0..10 {
        // SAFETY: There is one thread, and no reference to this stays.
        unsafe { COUNTER[n % 4] += n as u64 };
    }
    // SAFETY: As above.
    say!("{:?}", unsafe { COUNTER });

    let (cell, shared, once) = (Cell::new('a'), RefCell::new([1, 2]), OnceCell::new());
    let change = |to| (cell.replace(to), shared.borrow_mut().swap(0, 1));
    change('b');
    change('c');
    change('d');
    say!("{} {:?} {:?}", cell.get(), shared, shared.try_borrow_mut().map(|mut list| list[0] = 7).is_ok());
    say!("{} {} {:?}", once.get_or_init(|| 5), once.get_or_init(|| 6), once.set(7));
    0
}
