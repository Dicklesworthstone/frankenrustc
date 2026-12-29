//! Functions whose bodies take some of rustc's rules to get right. Custody and rustc have to build the same.
#![allow(dead_code, unused)]

use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Rc;

// Plain expressions.

pub fn arithmetic(a: i32, b: i32, c: u64) -> i64 {
    let d = a + b * 2 - (a / b) % 7;
    let e = !(a ^ b) & 0xff | (a << 3) >> (c as u32 & 7);
    let mut f = -(d as i64) + e as i64;
    f += c as i64;
    f -= 1;
    f *= 3;
    f /= 5;
    f %= 11;
    f <<= 1i8;
    f >>= 2u16;
    f
}

pub fn floats(a: f32, b: f64) -> f64 {
    let c = a as f64 * b - 1.5 / b % 2.0;
    if c < 0.0 { -c } else { c }
}

pub fn logic(a: bool, b: bool, c: Option<u8>) -> bool {
    let d = a && b || !a;
    if a && let Some(n) = c
        && (n > 3 || d)
    {
        b & d
    } else {
        (a || b) && d
    }
}

pub fn casts(a: u8, p: *const u8, f: fn(u8) -> u8, order: std::cmp::Ordering) -> usize {
    let c = a as char as u32 as usize;
    let d = p as *const u32 as usize;
    let e = f as usize;
    let g = casts as fn(u8, *const u8, fn(u8) -> u8, std::cmp::Ordering) -> usize as usize;
    let h = order as i8 as usize;
    let i = Level::High as u16 as usize;
    c ^ d ^ e ^ g ^ h ^ i
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Level {
    Low = 3,
    Middle,
    High = 1000,
}

pub static TABLE: [u32; 4] = [1, 2, 3, 4];
pub static mut COUNTER: u32 = 0;
const SIZE: usize = 3;
pub const NAMES: &[&str] = &["one", "two"];
pub static LAZY: std::sync::LazyLock<String> = std::sync::LazyLock::new(|| "lazy".to_owned());

thread_local! {
    static LOCAL: RefCell<Vec<u32>> = const { RefCell::new(Vec::new()) };
}

pub fn statics(n: usize) -> u32 {
    let one = TABLE[n];
    LOCAL.with(|all| all.borrow_mut().push(one));
    unsafe {
        COUNTER += one;
        COUNTER + TABLE[SIZE] + LAZY.len() as u32
    }
}

// Places, borrows and drops.

pub struct Pair {
    pub one: String,
    pub two: (String, Vec<u8>),
    pub number: u32,
}

pub fn build(one: &str, number: u32) -> Pair {
    let two = (one.to_owned() + "!", one.as_bytes().to_vec());
    Pair { number: number + 1, two, one: String::from(one) }
}

pub fn update(pair: Pair) -> Pair {
    Pair { one: "new".into(), ..pair }
}

pub fn take_apart(pair: Pair) -> (String, Vec<u8>) {
    let Pair { one, two: (_, bytes), .. } = pair;
    (one, bytes)
}

pub fn assign(pair: &mut Pair, flag: bool) {
    pair.one = String::new();
    if flag {
        pair.two.0 = format!("{}{}", pair.one, pair.number);
        return;
    }
    let mut late;
    late = String::from("a");
    late = pair.two.0.clone();
    drop(late);
}

pub fn conditional_move(flag: bool, text: String) -> usize {
    let kept;
    if flag {
        kept = text;
        kept.len()
    } else {
        0
    }
}

pub fn temporaries(cell: &RefCell<Vec<String>>) -> usize {
    let len = cell.borrow().len();
    if cell.borrow().is_empty() {
        cell.borrow_mut().push(String::new());
    } else {
        cell.borrow_mut().clear();
    }
    match cell.borrow().first() {
        Some(first) => first.len(),
        None => len,
    }
}

pub fn extended() -> usize {
    let text = &String::from("a");
    let all = [&vec![1u8], &vec![2, 3]];
    let part = &(String::new(), 3).0;
    text.len() + all[1].len() + part.len()
}

pub fn boxes(node: Box<Pair>) -> Box<Pair> {
    let mut again = Box::new(*node);
    again.one.push('x');
    let one = again.one;
    again.one = one + "y";
    again
}

pub fn index(all: &mut [Vec<u32>; 3], n: usize, rest: &mut Vec<u32>, map: &HashMap<u32, u32>) -> u32 {
    all[n][1] += rest[n];
    rest[0] = all[2][n] + map[&1];
    let part = &all[n][1..];
    part.len() as u32
}

pub fn repeated(n: u8, text: String) -> ([u8; 4], [String; 1], [String; 0]) {
    ([n; 4], [text.clone(); 1], [text; 0])
}

pub fn raw(value: &mut Pair) -> (*const u32, *mut String) {
    (&raw const value.number, &raw mut value.one)
}

// Control flow.

pub fn loops(all: &[u32]) -> u32 {
    let mut sum = 0;
    for n in all {
        if *n == 7 {
            continue;
        }
        sum += n;
    }
    let mut n = 0;
    while n < 10 {
        n += 1;
        if n == 5 {
            break;
        }
    }
    let found = 'outer: loop {
        loop {
            n += 1;
            if n > 20 {
                break 'outer n * 2;
            }
            if n % 3 == 0 {
                continue 'outer;
            }
        }
    };
    sum + found
}

pub fn labelled(text: Option<String>) -> usize {
    let len = 'found: {
        let Some(text) = text else { break 'found 0 };
        if text.is_empty() {
            break 'found 1;
        }
        text.len()
    };
    len + 1
}

pub fn question(text: &str) -> Result<u32, std::num::ParseIntError> {
    let one: u32 = text.parse()?;
    let two = text.trim().parse::<u32>()?;
    Ok(one + two)
}

pub fn never(flag: bool) -> u32 {
    let text = String::from("a");
    if flag {
        panic!("{text}");
    }
    let n: u32 = if text.is_empty() { return 1 } else { unreachable!() };
    n
}

pub enum Void {}

pub fn impossible(value: Result<u32, Void>) -> u32 {
    let Ok(n) = value;
    n
}

pub fn no_value(void: Void) -> u32 {
    match void {}
}

// Patterns.

pub enum Tree {
    Leaf,
    Text(String),
    Number { value: i64, is_even: bool },
    Node(Box<Tree>, Box<Tree>),
    Many(Vec<Tree>),
}

pub fn guards(tree: Tree, limit: i64) -> i64 {
    match tree {
        Tree::Leaf => 0,
        Tree::Text(text) if text.len() > 3 => text.len() as i64,
        Tree::Text(ref text) if text.is_empty() => -1,
        Tree::Text(text) => {
            drop(text);
            1
        }
        Tree::Number { value, is_even: true } if value < limit => value,
        Tree::Number { value: value @ (1 | 3 | 5), .. } => value * 2,
        Tree::Number { value: 10..20, .. } => 15,
        Tree::Number { value: 20..=30, is_even } if is_even || limit > 5 => 25,
        Tree::Number { value, .. } => value,
        Tree::Node(one, two) => guards(*one, limit) + guards(*two, limit),
        Tree::Many(all) if let Some(&Tree::Number { value, .. }) = all.first() => value,
        Tree::Many(all) => all.into_iter().map(|tree| guards(tree, limit)).sum(),
    }
}

pub fn by_reference(tree: &mut Tree) -> Option<&mut String> {
    match tree {
        Tree::Text(text) => Some(text),
        Tree::Node(one, _) => by_reference(one),
        Tree::Many(all) => match all.as_mut_slice() {
            [] => None,
            [one] => by_reference(one),
            [first, .., last] => by_reference(if matches!(first, Tree::Text(_)) { first } else { last }),
        },
        _ => None,
    }
}

pub fn written_reference(pair: &Pair, mut other: Pair) -> usize {
    let Pair { ref one, two: (ref two, _), .. } = *pair;
    let Pair { one: ref mut three, ref number, .. } = other;
    three.push('a');
    let &Pair { number: again, .. } = pair;
    one.len() + two.len() + three.len() + *number as usize + again as usize
}

pub fn slices(all: &[u32], array: [String; 4]) -> u32 {
    let one = match all {
        [] => 0,
        [one] | [one, _] => *one,
        [1, 2, rest @ ..] => rest.len() as u32,
        [first, middle @ .., 9] => first + middle.len() as u32,
        [.., a, b] => a + b,
    };
    let [a, rest @ .., d] = array;
    let [b, c] = &rest;
    one + (a.len() + b.len() + c.len() + d.len()) as u32
}

pub fn nested(value: Option<Result<(u8, Option<char>), String>>) -> u32 {
    match value {
        Some(Ok((0, Some('a'..='z')))) => 1,
        Some(Ok((1..=9, Some(c)))) => c as u32,
        Some(Ok((n, None))) => n as u32,
        Some(Ok((_, Some('\0' | 'A')))) => 2,
        Some(Err(text)) if text == "x" => 3,
        Some(Ok(_)) => 4,
        Some(Err(_)) | None => 5,
    }
}

pub fn let_else(text: &str, all: Vec<Option<String>>) -> usize {
    let Some((one, two)) = text.split_once('=') else {
        return 0;
    };
    let ((Some(Some(first)), n) | (Some(None), n @ first)) = (None::<Option<usize>>, 3usize) else { panic!() };
    let [Some(x), ..] = &all[..] else { return one.len() };
    let 1..=5 = x.len() else { return two.len() };
    first + n + x.len()
}

pub fn texts(name: &str, bytes: &[u8]) -> u32 {
    let one = match name {
        "one" => 1,
        "two" | "zwei" => 2,
        _ if name.starts_with('t') => 3,
        _ => 4,
    };
    let two = match bytes {
        b"abcdef" => 1,
        b"ab" => 2,
        [b'x', ..] => 3,
        _ => 0,
    };
    one + two
}

pub fn whole_numbers(n: i8, f: f32, level: Level) -> u32 {
    let one = match n {
        i8::MIN..=-1 => 1,
        0 => 2,
        1.. => 3,
    };
    let two = match f {
        0.0 => 1,
        1.0..=2.0 => 2,
        _ => 3,
    };
    const MIDDLE: Level = Level::Middle;
    let three = match level {
        Level::Low => 1,
        MIDDLE => 2,
        Level::High => 3,
    };
    one + two + three
}

pub fn never_zero(n: std::num::NonZeroI32) -> u32 {
    match n {
        std::num::NonZeroI32::MIN => 1,
        std::num::NonZeroI32::MAX => 2,
        _ => 3,
    }
}

pub struct Peeked<I: Iterator> {
    pub items: I,
    pub next: Option<I::Item>,
}

impl<I: Iterator> Peeked<I> {
    pub fn take_apart(self) -> (I, Option<I::Item>) {
        let Self { items, mut next } = self;
        let Peeked::<I> { items: ref all, .. } = (Peeked::<I> { items, next: next.take() });
        let Peeked { items, .. } = elsewhere(all);
        (items, next)
    }
}

fn elsewhere<I: Iterator>(all: &I) -> Peeked<I> {
    loop {}
}

pub fn if_lets(one: Option<&mut String>, two: Option<Box<(u8, String)>>) -> usize {
    if let Some(text) = one {
        text.push('a');
    }
    let mut len = 0;
    if let Some(inner) = two
        && let (1 | 2, text) = *inner
        && !text.is_empty()
    {
        len = text.len();
    }
    let mut all = vec![1, 2, 3];
    while let Some(n) = all.pop() {
        len += n;
    }
    len
}

// Closures.

pub fn closures(mut pair: Pair, text: String) -> usize {
    let mut count = 0;
    let mut add = |n: usize| {
        count += n;
        pair.two.0.push('a');
    };
    add(1);
    add(2);
    let len = move || text.len() + pair.one.len();
    let look = |tree: &Tree| {
        let Tree::Text(text) = tree else { return 0 };
        text.len()
    };
    len() + look(&Tree::Leaf) + count
}

pub fn nested_closures(all: &mut [Vec<u32>]) -> impl Fn(u32) -> u32 + '_ {
    all.iter_mut().for_each(|part| {
        let extra = part.len() as u32;
        part.iter_mut().for_each(|n| *n += extra);
    });
    let first = all.first().map_or(0, |part| part.len() as u32);
    move |n| n + first
}

pub fn boxed(f: &dyn Fn(&str) -> usize, g: Box<dyn FnOnce(String)>, mut h: impl FnMut(u8, u8) -> bool) -> usize {
    g("a".to_owned());
    if h(1, 2) { f("b") } else { 0 }
}

pub fn captured_pattern(value: Option<(String, u32)>) -> impl FnOnce() -> u32 {
    move || match value {
        Some((_, n)) => n,
        None => 0,
    }
}

// Types that the program wrote.

pub fn written<'a>(x: &'a u8, all: &'a [(u8, &'static str)]) -> &'a u8 {
    let y: &'a u8 = x;
    let (a, b): (&'a u8, Option<&'a str>) = (y, None);
    let z: Vec<&'a u8>;
    z = Vec::<&'a u8>::new();
    let none = None::<&'a u8>;
    let [(first, _), ..]: &'a [(u8, &'static str)] = all else { return a };
    std::convert::identity::<&'a u8>(first)
}

pub fn generic<T: Clone + Default, const N: usize>(items: &[T; N], or: T) -> [T; N]
where
    [T; N]: Sized,
{
    let mut out = std::array::from_fn(|_| T::default());
    for n in 0..N {
        out[n] = if n == 0 { or.clone() } else { items[n].clone() };
    }
    out
}

// Only the clauses of these bodies say that a value is copied, and that nothing happens when it goes away.

pub fn twice<T: Copy>(value: T) -> (T, T) {
    (value, value)
}

pub fn first_twice<I>(mut all: I) -> Option<(I::Item, I::Item)>
where
    I: Iterator,
    I::Item: Copy,
{
    let first = all.next()?;
    Some((first, first))
}

pub struct Few<T: Copy> {
    pub one: T,
    pub more: Option<(T, u8)>,
}

pub fn more<T: Copy>(few: Few<T>, or: T) -> T {
    let get = move |is_first: bool| if is_first { few.one } else { few.more.map_or(or, |(value, _)| value) };
    match few.more {
        Some((value, 0)) => value,
        _ => get(true),
    }
}

pub trait Shape {
    const SIDES: u32;
    fn area(&self) -> f32;
    fn describe(&self) -> String {
        format!("{} {}", Self::SIDES, self.area())
    }
}

impl Shape for Rc<Pair> {
    const SIDES: u32 = 3 + 1;
    fn area(&self) -> f32 {
        self.number as f32 * (self.two.1.len() as f32)
    }
}

pub fn shared(pair: Rc<Pair>, mut other: Rc<Vec<u8>>) -> String {
    Rc::make_mut(&mut other).push(1);
    pair.describe() + &pair.one
}

/// A written type counts wherever it stands: for nothing, where nobody gets, and once more for each place.
pub fn written_types(n: usize) -> usize {
    let _: Vec<&str>;
    let (a, _): (Option<&u8>, Option<&str>) = (None, None::<&str>);
    if n == 0 {
        return size_of::<&str>();
        size_of::<&u8>();
    }
    size_of::<&str>() + size_of::<&str>() + a.is_some() as usize
}

pub union Bits {
    pub int: u32,
    pub float: f32,
}

pub fn union(float: f32) -> u32 {
    let mut bits = Bits { float };
    unsafe {
        bits.int += 1;
        match bits {
            Bits { int: 0 } => 0,
            Bits { float } => float as u32,
        }
    }
}
