//! Enums in all encodings, slices, trait objects, closures, drops, threads and collections.

#![feature(layout_for_ptr)]

use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BinaryHeap, VecDeque};
use std::convert::Infallible;
use std::fmt::{self, Debug, Display};
use std::hint::black_box;
use std::mem::size_of_val_raw;
use std::rc::Rc;
use std::sync::atomic::{AtomicU8, AtomicU32, AtomicU64, Ordering};
use std::sync::{Arc, Mutex, mpsc};
use std::task::{Wake, Waker};

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum Shape {
    Dot,
    Line(u8),
    Box { w: u16, h: u32 },
    Text(String),
    Nested(Box<Shape>),
    Many(Vec<Shape>),
    Pair(bool, char),
}

#[derive(Debug, Clone, Copy, PartialEq)]
enum Small {
    A,
    B = 5,
    C = -3,
}

#[derive(Debug, Clone, Copy, PartialEq)]
#[repr(u64)]
enum Large {
    A = 1 << 40,
    B = u64::MAX,
}

fn name(s: &Shape) -> String {
    match s {
        Shape::Dot => "dot".into(),
        Shape::Line(n @ 0..=9) => format!("short {n}"),
        Shape::Line(n) => format!("line {n}"),
        Shape::Box { w: 1, h } => format!("column {h}"),
        Shape::Box { w, h } if u32::from(*w) == *h => format!("square {w}"),
        Shape::Box { w, .. } => format!("box {w}"),
        Shape::Text(t) => match t.as_str() {
            "" => "empty".into(),
            "a" => "letter".into(),
            other => other.to_uppercase(),
        },
        Shape::Nested(inner) => format!("({})", name(inner)),
        Shape::Many(all) => all.iter().map(name).collect::<Vec<_>>().join("+"),
        Shape::Pair(true, c) => c.to_string(),
        Shape::Pair(false, _) => "no".into(),
    }
}

fn enums() {
    let shapes = vec![
        Shape::Dot,
        Shape::Line(3),
        Shape::Line(30),
        Shape::Box { w: 1, h: 9 },
        Shape::Box { w: 8, h: 8 },
        Shape::Box { w: 5, h: 70000 },
        Shape::Text("".into()),
        Shape::Text("a".into()),
        Shape::Text("words".into()),
        Shape::Nested(Box::new(Shape::Pair(true, 'é'))),
        Shape::Many(vec![Shape::Dot, Shape::Pair(false, 'x')]),
    ];
    for s in &shapes {
        println!("{s:?} {}", name(s));
    }
    let mut sorted = shapes.clone();
    sorted.sort();
    sorted.reverse();
    println!("{sorted:?} {}", sorted == shapes);
    println!("{:?} {} {}", black_box(Small::A), black_box(Small::B) as i32, black_box(Small::C) as i8 as i64);
    println!("{} {:?} {}", black_box(Large::A) as u64, black_box(Large::B), black_box(Large::B) == Large::A);
}

fn options(
    a: Option<&u8>,
    b: Option<Option<bool>>,
    c: Option<Box<i32>>,
    d: Option<char>,
    e: Result<u32, ()>,
) -> String {
    format!("{a:?} {b:?} {c:?} {d:?} {e:?}")
}

fn slices(s: &[i32]) -> String {
    match s {
        [] => "none".into(),
        [one] => format!("one {one}"),
        [first, .., last] if first == last => format!("ends {first}"),
        [first, middle @ .., last] => format!("{first} {middle:?} {last}"),
    }
}

fn arrays(a: [u16; 5]) -> (u16, [u16; 3], u16) {
    let [a, b @ .., c] = a;
    (a, b, c)
}

struct Loud<'a>(&'a str, &'a RefCell<Vec<String>>);

impl Drop for Loud<'_> {
    fn drop(&mut self) {
        self.1.borrow_mut().push(format!("drop {}", self.0));
    }
}

fn drops() {
    let log = RefCell::new(vec![]);
    {
        let _a = Loud("a", &log);
        let b = Loud("b", &log);
        let _c = [Loud("c0", &log), Loud("c1", &log)];
        if black_box(true) {
            drop(b);
        }
        let _d: Box<dyn std::any::Any>;
        let _e = Some(Loud("e", &log));
        let _ = Loud("now", &log);
    }
    println!("{:?}", log.borrow());
}

trait Animal {
    fn name(&self) -> String;
    fn legs(&self) -> u32 {
        4
    }
    fn grow(self: Box<Self>) -> Box<dyn Animal>;
}

struct Dog(u8);

struct Bird {
    wings: [u64; 5],
}

impl Animal for Dog {
    fn name(&self) -> String {
        format!("dog {}", self.0)
    }
    fn grow(self: Box<Self>) -> Box<dyn Animal> {
        Box::new(Bird { wings: [self.0.into(); 5] })
    }
}

impl Animal for Bird {
    fn name(&self) -> String {
        format!("bird {:?}", self.wings)
    }
    fn legs(&self) -> u32 {
        2
    }
    fn grow(self: Box<Self>) -> Box<dyn Animal> {
        self
    }
}

trait Base {
    fn base(&self) -> i32;
}

trait Derived: Base + Debug {
    fn derived(&self) -> i32;
}

impl Base for i32 {
    fn base(&self) -> i32 {
        *self
    }
}

impl Derived for i32 {
    fn derived(&self) -> i32 {
        -*self
    }
}

fn up(d: &dyn Derived) -> &dyn Base {
    d
}

#[repr(align(16))]
#[derive(Debug, Clone, Copy)]
struct Wide(u8);

struct Tail<T: ?Sized> {
    head: u8,
    tail: T,
}

struct Around<T: ?Sized> {
    first: u16,
    rest: Tail<T>,
}

fn objects() {
    let animals: Vec<Box<dyn Animal>> = vec![Box::new(Dog(3)), Box::new(Bird { wings: [9; 5] })];
    for a in animals {
        println!("{} {}", a.name(), a.legs());
        let a = a.grow();
        println!("{} {}", a.name(), a.legs());
    }
    println!("{} {}", up(&black_box(12)).base(), (&12 as &dyn Derived).derived());
    let wide = [Wide(1), Wide(2)];
    println!("{:?} {}", wide, (&wide[1] as *const _ as usize) % 16);
    let tail: &Tail<dyn Debug> = &Tail { head: 1, tail: Wide(77) };
    println!("{} {:?} {} {}", tail.head, &tail.tail, size_of_val(tail), align_of_val(tail));
    let tail: &Tail<[u16]> = &Tail { head: 2, tail: [5u16, 6, 7] };
    println!("{} {:?} {} {}", tail.head, &tail.tail, size_of_val(tail), align_of_val(tail));
    let around: &Around<dyn Debug> = &Around { first: 3, rest: Tail { head: 4, tail: Wide(5) } };
    println!("{} {} {:?}", around.first, around.rest.head, &around.rest.tail);
    println!("{} {}", size_of_val(around), align_of_val(around));
    let arc: Arc<Mutex<dyn Display + Send>> = Arc::new(Mutex::new(3.5));
    println!("{} {}", arc.lock().unwrap(), Arc::strong_count(&arc));
}

fn apply<F: Fn(i32) -> i32>(f: F, n: i32) -> i32 {
    f(n)
}

fn once(f: Box<dyn FnOnce(String, i32) -> String>) -> String {
    f("x".into(), 3)
}

fn pointers(f: fn(i32) -> i32, g: fn(&str) -> String) -> String {
    format!("{} {}", f(4), g("q"))
}

fn twice(n: i32) -> i32 {
    n * 2
}

fn closures() {
    let k = black_box(10);
    println!("{} {}", apply(|n| n + k, 5), apply(twice, 5));
    let s = String::from("cap");
    println!("{}", once(Box::new(move |a, b| format!("{s}{a}{b}"))));
    println!("{}", pointers(twice, |s| s.repeat(3)));
}

struct Matrix {
    rows: [[f64; 4]; 4],
}

impl std::ops::Mul for &Matrix {
    type Output = Matrix;
    fn mul(self, other: &Matrix) -> Matrix {
        let mut rows = [[0.0; 4]; 4];
        for (i, row) in rows.iter_mut().enumerate() {
            for (j, sum) in row.iter_mut().enumerate() {
                for k in 0..4 {
                    *sum += self.rows[i][k] * other.rows[k][j];
                }
            }
        }
        Matrix { rows }
    }
}

impl Display for Matrix {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        for r in &self.rows {
            writeln!(f, "{r:.2?}")?;
        }
        Ok(())
    }
}

thread_local! {
    static COUNT: Cell<u32> = const { Cell::new(7) };
    static LAZY: RefCell<Vec<u32>> = RefCell::new(vec![1, 2]);
}

static TOTAL: AtomicU64 = AtomicU64::new(5);
static TABLE: [&str; 3] = ["x", "yy", "zzz"];
static mut RAW: i32 = 11;
const LONG: &[(u8, &str)] = &[(1, "one"), (2, "two")];

fn statics() {
    COUNT.with(|c| c.set(c.get() + 1));
    LAZY.with_borrow_mut(|v| v.push(COUNT.get()));
    LAZY.with_borrow(|v| println!("{v:?}"));
    println!("{} {}", TOTAL.fetch_add(3, Ordering::SeqCst), TOTAL.load(Ordering::Relaxed));
    println!("{} {LONG:?}", TABLE[black_box(2)]);
    unsafe {
        RAW += 1;
        println!("{}", *&raw const RAW);
    }
}

struct Table {
    name: &'static str,
    call: fn(i32) -> i32,
    more: &'static [&'static [u16]],
}

static SEVEN: u64 = 7_000_000_007;
static OTHER_SEVEN: u64 = 7_000_000_007;
static NONE_YET: AtomicU32 = AtomicU32::new(0);
static NONE_EITHER: AtomicU32 = AtomicU32::new(0);
static mut FIRST: &mut [u32] = &mut [5, 6];
static mut SECOND: &mut [u32] = &mut [5, 6];

#[repr(align(64))]
struct Aligned;

static NOWHERE: [(&Aligned, &[u64]); 1] = [(&Aligned, &[])];

struct Quiet;

impl Wake for Quiet {
    fn wake(self: Arc<Self>) {}
}

/// Equal constants have one address if rustc makes the code, and equal statics never do.
fn addresses() {
    fn same<T: ?Sized>(a: &T, b: &T) -> bool {
        std::ptr::eq(black_box(a), black_box(b))
    }
    let one: &'static Table = &Table { name: "equal", call: twice, more: &[&[1, 2], &[3]] };
    let two: &'static Table = &Table { name: "equal", call: twice, more: &[&[1, 2], &[3]] };
    let other: &'static Table = &Table { name: "equal", call: twice, more: &[&[1, 2], &[4]] };
    println!("{} {} {}", same(one, two), same(one, other), same(one.more, two.more));
    println!("{} {} {}", other.name, (other.call)(4), other.more[1][0] + one.more[1][0]);
    println!("{} {}", same(&SEVEN, &OTHER_SEVEN), same(&SEVEN, &7_000_000_007));
    println!("{} {}", same(&NONE_YET, &NONE_EITHER), same::<u64>(&7_000_000_007, &7_000_000_007));
    // What can change is never shared, also where only a pointer leads to it.
    let (first, second) = unsafe {
        FIRST[black_box(0)] += 1;
        (FIRST[black_box(0)], SECOND[black_box(0)])
    };
    println!("{first} {second}");
    // What has no bytes is at an address that only its type decides about.
    println!("{:?}", black_box(&NOWHERE).map(|(none, empty)| (none as *const Aligned, empty.as_ptr())));
    // It compares the addresses of two lists of functions, which are constants.
    let waker = Waker::from(Arc::new(Quiet));
    println!("{}", waker.will_wake(&waker.clone()));
}

/// No value has the type of these arrays. Only the pointers' types say how large they are.
fn sizes() {
    let mut numbers = vec![7_u16; 1000];
    unsafe {
        numbers.as_mut_ptr().cast::<[u16; 123]>().add(1).write_bytes(1, 2);
        numbers.as_mut_ptr().cast::<[u16; 77]>().copy_from(numbers.as_ptr().add(200).cast(), 1);
    }
    let sums = [&numbers[..100], &numbers[100..200], &numbers[200..400]].map(|part| {
        let all: u32 = part.iter().map(|n| u32::from(*n)).sum();
        all
    });
    println!("{sums:?}");
    let row = std::ptr::slice_from_raw_parts(std::ptr::null::<(u32, u8)>(), black_box(5));
    let shown: *const dyn Debug = std::ptr::null::<[u64; 9]>();
    // Nothing is read there.
    println!("{} {}", unsafe { size_of_val_raw(row) }, unsafe { size_of_val_raw(shown) });
}

/// Functions that nobody can call. Nothing at all is left of the second one, and `rustc` leaves out its last passes then.
fn never() {
    let fine: Result<u32, Infallible> = Ok(black_box(3));
    let nothing: Option<Infallible> = black_box(None);
    println!("{}", fine.unwrap_or_else(|never| match never {}));
    println!("{}", nothing.map(|never| -> ! { match never {} }).is_none());
}

fn collections() {
    let mut tree = BTreeMap::new();
    for w in "the quick brown fox jumps over the lazy dog the end".split(' ') {
        *tree.entry(w).or_insert(0) += 1;
    }
    println!("{tree:?} {:?}", tree.range("f".."p").collect::<Vec<_>>());
    let mut queue: VecDeque<_> = (0..10).collect();
    queue.rotate_left(3);
    queue.push_front(99);
    println!("{queue:?}");
    let mut heap: BinaryHeap<_> = queue.into_iter().collect();
    println!("{:?} {:?}", heap.pop(), heap.into_sorted_vec());
    let rc = Rc::new(RefCell::new(vec![1u8]));
    let weak = Rc::downgrade(&rc);
    rc.borrow_mut().extend([2, 3]);
    println!("{:?} {:?}", weak.upgrade(), rc.try_borrow_mut().is_ok());
    drop(rc);
    println!("{:?}", weak.upgrade());
    let big = vec![[7u32; 100]; 3];
    let copy = big.clone();
    println!("{} {}", copy[2][99], big == copy);
    let mut huge = [0u8; 20000];
    huge[19999] = black_box(3);
    println!("{}", huge.iter().map(|b| *b as u32).sum::<u32>());
    let odd = (1..=10).filter(|n| n % 2 == 1).map(|n| n * n);
    println!("{:?}", odd.zip("abcde".chars()).skip(1).step_by(2).collect::<Vec<_>>());
    println!("{:?}", [3, 1, 2].iter().copied().fold(String::new(), |s, n: i32| s + &n.to_string()));
}

fn threads() {
    let (tx, rx) = mpsc::channel();
    let shared = Arc::new(AtomicU32::new(0));
    let threads: Vec<_> = (0..4)
        .map(|i| {
            let (tx, shared) = (tx.clone(), shared.clone());
            std::thread::spawn(move || {
                for n in 0..100 {
                    shared.fetch_add(n, Ordering::Relaxed);
                }
                COUNT.set(i);
                tx.send((i, COUNT.get())).unwrap();
                i * 2
            })
        })
        .collect();
    drop(tx);
    let sum: u32 = threads.into_iter().map(|t| t.join().unwrap()).sum();
    let mut got: Vec<_> = rx.iter().collect();
    got.sort();
    println!("{sum} {got:?} {} {}", shared.load(Ordering::SeqCst), COUNT.get());
    let order = Ordering::SeqCst;
    let a = AtomicU8::new(0b1100);
    println!("{} {} {}", a.fetch_and(0b0110, order), a.fetch_or(1, order), a.fetch_xor(0xff, order));
    println!("{} {:?}", a.swap(9, order), a.compare_exchange(9, 10, order, order));
    println!("{:?} {} {}", a.compare_exchange(9, 11, order, order), a.fetch_sub(20, order), a.load(order));
}

fn fib(n: u32) -> u64 {
    if n < 2 { n.into() } else { fib(n - 1) + fib(n - 2) }
}

fn result(n: i32) -> Result<i32, String> {
    if n > 2 {
        Err(format!("bad {n}"))?
    }
    Ok(n + 1)
}

fn main() {
    enums();
    println!("{}", options(Some(&3), Some(None), Some(Box::new(4)), None, Err(())));
    println!("{}", options(None, Some(Some(true)), None, Some('z'), Ok(8)));
    for s in [&[][..], &[1], &[2, 3, 2], &[1, 2, 3, 4], &[5, 6]] {
        println!("{}", slices(s));
    }
    println!("{:?}", arrays(black_box([1, 2, 3, 4, 5])));
    drops();
    objects();
    closures();
    let m = Matrix { rows: std::array::from_fn(|i| std::array::from_fn(|j| (i * 4 + j) as f64 / 3.0)) };
    print!("{}", &(&m * &m) * &m);
    statics();
    addresses();
    sizes();
    never();
    collections();
    threads();
    println!("{} {:?} {:?}", fib(20), result(1), result(5));
    let text = "Ünï cödé 日本 🦀";
    println!("{} {:?}", text.len(), text.char_indices().rev().take(3).collect::<Vec<_>>());
    println!("{:?}", text.bytes().map(u32::from).sum::<u32>());
    println!("{:>8}|{:<6}|{:^7}|{:+}|{:#x}|{:#010b}|{:e}", "ab", 12, "mid", 5, 255, 5, 1234.5);
}
