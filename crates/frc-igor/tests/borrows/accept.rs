//! rustc accepts all of this, and every loan has to end where rustc's does. See `../borrows.rs`.
#![allow(dead_code)]

use std::cell::Cell;
use std::collections::HashMap;
use std::mem::ManuallyDrop;

pub fn longest<'a>(one: &'a str, two: &'a str) -> &'a str {
    if one.len() > two.len() { one } else { two }
}

pub fn two_phase(v: &mut Vec<usize>) {
    v.push(v.len());
    let n = v.len();
    v[n - 1] += 1;
}

pub fn later(v: &mut Vec<String>) -> usize {
    let first = &v[0];
    let len = first.len();
    v.push(String::new());
    len
}

/// Only Polonius accepts this: the loan is returned in one arm and does not matter in the other.
pub fn conditional(map: &mut HashMap<u32, String>, key: u32) -> &mut String {
    match map.get_mut(&key) {
        Some(found) => found,
        None => {
            map.insert(key, String::new());
            map.get_mut(&key).unwrap()
        }
    }
}

pub struct Node {
    next: Option<Box<Node>>,
    value: u32,
}

pub fn last(mut list: &mut Option<Box<Node>>) -> &mut Option<Box<Node>> {
    while let Some(node) = list {
        list = &mut node.next;
    }
    list
}

pub fn fields(pair: &mut (String, String)) -> usize {
    let (one, two) = (&mut pair.0, &mut pair.1);
    one.push('a');
    two.push('b');
    one.len() + two.len()
}

pub fn closures(words: &[String]) -> Vec<usize> {
    let mut count = 0;
    let mut add = |n: usize| count += n;
    add(1);
    add(2);
    let base = count;
    words.iter().map(|word| word.len() + base).filter(|n| *n > 1).collect()
}

pub fn nested_closures(items: &mut [Vec<u32>]) {
    items.iter_mut().for_each(|item| {
        let extra = item.len() as u32;
        item.iter_mut().for_each(|n| *n += extra);
    });
}

pub fn moves(flag: bool) -> String {
    let one = String::from("a");
    let two;
    if flag {
        two = one;
    } else {
        two = String::from("b");
        drop(one);
    }
    two
}

pub fn generic<'a, T: Clone + 'a, I: Iterator<Item = &'a T>>(items: I) -> Vec<T> {
    items.cloned().collect()
}

pub fn dynamic<'a>(name: &'a str) -> Box<dyn Fn() -> usize + 'a> {
    Box::new(move || name.len())
}

pub fn arrays() -> usize {
    let mut all = [String::new(), String::new(), String::new()];
    let [one, .., three] = &mut all;
    one.push('a');
    three.push('b');
    let [x, y, _] = all;
    x.len() + y.len()
}

pub fn guard(v: &mut Option<String>) -> usize {
    match v {
        Some(s) if s.is_empty() => {
            s.push('a');
            1
        }
        Some(s) => s.len(),
        None => {
            *v = Some(String::new());
            0
        }
    }
}

pub fn higher(f: for<'x> fn(&'x u8) -> &'x u8, x: &u8) -> u8 {
    let g: fn(&u8) -> &u8 = f;
    *g(x)
}

pub fn written<'a>(x: &'a u8) -> &'a u8 {
    let y: &'a u8 = x;
    std::convert::identity::<&'a u8>(y)
}

/// `Cell::new` stands here for some `Cell<_>`, and it is another one each time. Only the first has to live for ever.
pub fn written_twice() -> (&'static u8, u8) {
    let long = Cell::new(&1);
    let mut byte = 2;
    let short = Cell::new(&byte);
    short.get();
    byte += 1;
    (long.get(), byte)
}

pub union Either {
    one: ManuallyDrop<String>,
    two: ManuallyDrop<Vec<u8>>,
}

/// A union that was moved gets its value back with any of its fields.
pub fn union_again() {
    let mut u = Either { one: ManuallyDrop::new(String::new()) };
    let _one = unsafe { u.one };
    u.two = ManuallyDrop::new(Vec::new());
    let _two = unsafe { u.two };
}

pub trait Lender {
    type Item<'a>
    where
        Self: 'a;
    fn lend(&mut self) -> Self::Item<'_>;
}

/// The bound says that the items do not borrow anything, although their type mentions the loan.
pub fn items_borrow_nothing<T: Lender>(t: &mut T)
where
    for<'a> T::Item<'a>: 'static,
{
    let one = t.lend();
    let two = t.lend();
    drop((one, two));
}

pub struct Two<'a, 'b>(&'a u8, &'b u8);

impl<'a, 'b> Two<'a, 'b> {
    /// `Self` has the regions of the implementation. The value gets shorter ones when it is returned.
    pub fn shorter(&self) -> Two<'_, '_> {
        Self(self.0, self.1)
    }
}

pub struct Ordered<'a, 'b: 'a>(&'a u8, &'b u8);

/// The bound is about the value and not about the variable, whose first region is longer because of the other loan.
pub fn ordered(flag: bool) -> u8 {
    let (one, mut two, other) = (1, 2, 3);
    let mut pair = Ordered(&one, &two);
    if flag {
        pair = Ordered(&other, &two);
    }
    let first = pair.0;
    two = *first;
    two
}

pub struct Near<'a>(&'a u8);

pub trait Reads {
    type Read;
    fn read(self) -> Self::Read;
}

impl<'a> Reads for Near<'a> {
    type Read = &'a u8;
    fn read(self) -> &'a u8 {
        self.0
    }
}

/// The solver takes the clause and not the `impl`, so it finds that there is only one region that fits.
pub fn a_clause_wants_more<'a>(x: Near<'a>)
where
    Near<'a>: Reads,
{
    x.read();
}

/// That does not count here, where every region fits.
pub fn read_both<'a, 'b>(one: Near<'a>, two: Near<'b>) -> (&'a u8, &'b u8) {
    (one.read(), two.read())
}

pub struct Exact<'a>(&'a mut &'a u8);

/// The `None` has the type of the other arm, so the loan is alive there as well.
pub fn exact(flag: bool) -> bool {
    let mut byte = &1;
    let exact = Exact(&mut byte);
    let chosen = if flag { Some(exact) } else { None };
    chosen.is_some()
}
