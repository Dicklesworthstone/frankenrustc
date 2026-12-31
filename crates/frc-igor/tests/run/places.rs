//! Where things are: parts of arrays, enums without a tag of their own, addresses in the middle of constants, wide
//! pointers, and addresses that a program can look at. A mistake here still makes a well-formed body. It also looks at
//! what has happened before `main` on Linux.
#![feature(fn_align, rustc_attrs)]

use std::hint::black_box;
use std::mem::{discriminant, transmute};

#[derive(Debug)]
struct Loud(&'static str);

impl Drop for Loud {
    fn drop(&mut self) {
        println!("drop {}", self.0);
    }
}

/// A part of an array that moves or is copied is shorter than the array.
fn parts() {
    let [first, rest @ ..] = [Loud("one"), Loud("two"), Loud("three")];
    println!("{first:?} {rest:?}");
    drop(rest);
    let [few @ .., _, _] = black_box([1u8, 2, 3, 4, 5]);
    let [_, middle @ .., _] = black_box([10u16, 20, 30, 40]);
    println!("{few:?} {middle:?}");
    if let [_, inner @ .., last] = black_box(&[7u32, 8, 9, 10][..]) {
        println!("{inner:?} {last}");
    }
}

#[repr(C)]
struct Table {
    head: u64,
    rows: [(u8, u32); 3],
}

fn cell(table: &Table, row: usize) -> u32 {
    table.rows[row].1
}

#[repr(u16)]
#[derive(Debug)]
enum Mix {
    A,
    B(u16),
}

/// `D` and `E` take values that the tag of `Mix` never has.
#[derive(Debug)]
enum Nested {
    C(Mix),
    D,
    E,
}

/// The variant with a value stands between the others, and no number that they take is a small one.
#[derive(Clone, Copy, Debug, PartialEq, PartialOrd)]
enum Mark {
    Low,
    Text(char),
    High,
    Other,
}

#[derive(Clone, Copy, Debug)]
#[repr(i16)]
enum Sign {
    Minus = -300,
    Zero = 0,
    Plus = 300,
}

fn which(mark: Mark) -> u32 {
    match mark {
        Mark::Low => 1,
        Mark::Text(text) => text as u32,
        Mark::High => 2,
        Mark::Other => 3,
    }
}

fn enums() {
    for bits in [0, 1 | 77 << 16, 2, 3] {
        // SAFETY: the tag is one of the four values, and the other half may be anything.
        println!("{:?}", unsafe { transmute::<u32, Nested>(black_box(bits)) });
    }
    let marks = black_box([Mark::Low, Mark::Text('x'), Mark::High, Mark::Other]);
    for mark in marks {
        let same = marks.map(|other| discriminant(&mark) == discriminant(&other));
        println!("{mark:?} {} {same:?} {:?}", which(mark), marks.map(|other| mark < other));
    }
    for sign in black_box([Sign::Minus, Sign::Zero, Sign::Plus]) {
        println!("{sign:?} {} {}", sign as i64, sign as u16);
    }
    println!("{:?}", black_box([Some(Some(None)), Some(None), None, Some(Some(Some(true)))]));
}

const SECOND: &u32 = &(7u64, 9u32).1;
const LATER: &str = "from here".split_at(5).1;
static WORDS: [&u16; 2] = [&NUMBERS[3], &NUMBERS[1]];
static NUMBERS: [u16; 5] = [11, 22, 33, 44, 55];

#[repr(align(64))]
struct Nothing;

static EMPTY: [&[u64]; 2] = [&[], &[]];

/// The compiler chooses these addresses, and programs can see them.
fn addresses() {
    println!("{} {LATER} {:?}", black_box(SECOND), black_box(WORDS));
    println!("{:?} {:?}", &() as *const (), &Nothing as *const Nothing);
    println!("{:?} {:?}", <&[u32]>::default().as_ptr(), black_box(&EMPTY).map(<[u64]>::as_ptr));
}

fn wide() {
    let bytes = [0u8; 4];
    let all: [*const [u8]; 4] = black_box([&bytes[..1], &bytes[..3], &bytes[1..2], &bytes[1..]]);
    for a in all {
        for b in all {
            #[allow(ambiguous_wide_pointer_comparisons)]
            let results = [a < b, a <= b, a > b, a >= b, a == b, a != b];
            println!("{results:?}");
        }
    }
}

#[rustc_align(1024)]
fn aligned() {}

trait Aligned {
    #[rustc_align(2048)]
    fn method(&self);
}

fn functions() {
    println!("{}", aligned as fn() as usize % 1024);
    println!("{}", <dyn Aligned>::method as fn(_) as usize % 2048);
}

/// The C library calls the functions in these sections before `main`, first those with a number, and hands over the
/// arguments of the program to all of them.
#[used]
#[unsafe(link_section = ".init_array.00100")]
static FIRST: extern "C" fn(i32, *const *const u8, *const *const u8) = first;

#[used]
#[unsafe(link_section = ".init_array")]
static NEXT: [extern "C" fn(); 2] = [next, last];

extern "C" fn first(count: i32, args: *const *const u8, environment: *const *const u8) {
    // SAFETY: the C library says so.
    println!("first {count} {} {}", unsafe { !(*args).is_null() }, unsafe { (*environment).is_null() });
}

/// The crate `ctor` puts such functions into this section.
#[unsafe(link_section = ".text.startup")]
extern "C" fn next() {
    println!("next");
}

extern "C" fn last() {
    println!("last");
}

type Action = [usize; 19];

unsafe extern "C" {
    fn signal(number: i32, handler: usize) -> usize;
    fn sigaction(number: i32, new: *const Action, old: *mut Action) -> i32;
    fn getcwd(to: *mut u8, size: usize) -> *mut u8;
    fn __cxa_thread_atexit_impl(run: extern "C" fn(usize), with: usize, library: *const u8) -> i32;
}

extern "C" fn over(number: usize) {
    println!("over {number}");
}

/// Before `main`, `std` says that a closed pipe is no reason to end. The system remembers what it is told.
fn signals() {
    const PIPE: i32 = 13;
    let mut now: Action = [7; 19];
    // SAFETY: 0 and 1 are not addresses, but mean the default and nothing, and `Action` has the size of the real one.
    unsafe {
        let before = signal(PIPE, 0);
        sigaction(PIPE, std::ptr::null(), &mut now);
        let default = now[0];
        now = [0; 19];
        now[0] = 1;
        let place = &raw mut now;
        sigaction(PIPE, place, place);
        println!("{before} {default} {} {}", now[0], signal(PIPE, 1));
    }
}

/// The interpreter is another processor than the one of this machine, so only what is true for all can be shown.
fn processor() {
    let has_more = black_box(is_x86_feature_detected!("avx2"));
    println!("{}", is_x86_feature_detected!("sse2") >= has_more);
}

/// Where the program was started, and what happens if there is no room for the answer.
fn folder() {
    println!("{}", std::env::current_dir().unwrap().display());
    let mut small = [1_u8; 2];
    // SAFETY: the buffer has the size that the function hears.
    let is_there = unsafe { !getcwd(small.as_mut_ptr(), small.len()).is_null() };
    println!("{is_there} {:?}", std::io::Error::last_os_error().raw_os_error());
}

fn panics() {
    panic!("no way out"); // ubs:ignore - the test wants to see this panic
}

/// Nothing may unwind out of this, so the program ends here. If there were something to drop, it would depend on the
/// machine code of the caller whether that still happens: the unwinder may find out before that there is no way.
extern "C" fn closed() {
    panics();
}

fn main() {
    let _loud = Loud("at the end of main");
    match std::env::args().nth(1).as_deref() {
        None => {}
        Some("file") => println!("{}", std::fs::File::open("/").is_ok()),
        Some(_) => closed(),
    }
    parts();
    let table = Table { head: 5, rows: [(1, 100), (2, 200), (3, 300)] };
    println!("{} {}", table.head, cell(&table, black_box(1)) + cell(&table, black_box(2)));
    enums();
    addresses();
    wide();
    functions();
    signals();
    processor();
    folder();
    for number in [1, 2] {
        // When the thread ends, after `main`, the last one is called first.
        // SAFETY: a number goes in place of an address, and `over` knows that. `FIRST` is something of this program.
        unsafe { __cxa_thread_atexit_impl(over, number, (&raw const FIRST).cast()) };
    }
}
