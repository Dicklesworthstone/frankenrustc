//! What is close to the wrong functions of `wrong.rs`, and right.
#![feature(extern_types)]
#![allow(unused)]

use std::any::Any;
use std::collections::HashMap;
use std::fmt::{Debug, Display};
use std::marker::PhantomData;
use std::sync::atomic::{AtomicPtr, Ordering};

pub struct Copied<T: Copy>(pub T);
pub struct Tail<T: ?Sized>(pub u8, pub T);
pub struct Point {
    pub x: u8,
    pub y: (u8, u16),
}

pub trait Upper<T> {
    fn upper(&self) -> T;
}
pub trait Lower: Upper<u8> + Upper<u16> + Send {}
pub trait Named {
    type Name: Copy;
    fn name(&self) -> Self::Name;
}
pub trait Alone<T: ?Sized> {}
impl Alone<u8> for u8 {}

unsafe extern "C" {
    fn print(format: *const u8, ...);
}

fn alone<T: Alone<U> + ?Sized, U: ?Sized>() {}
fn half(of: impl Into<f32>) -> f32 {
    of.into() / 2.0
}

pub fn casts(byte: u8, of: &[u16; 2], any: *const (dyn Any + Send)) {
    let letter = byte as char as u32 as f32;
    let first = of as *const u16 as usize;
    let less = any as *const dyn Any;
    let part = of as *const [u16] as *const [u8];
}

pub fn coercions<'a>(tail: &'a Tail<[u8; 2]>, text: &'a &'a str) -> (&'a Tail<[u8]>, &'a dyn Display) {
    let pointer: fn(u8) -> u8 = |of| of + 1;
    let trusted: unsafe fn(u8) -> u8 = pointer;
    (tail, text)
}

/// The supertraits of an object include its auto traits.
pub fn objects(lower: Box<dyn Lower>, named: &dyn Named<Name = u8>) -> (Box<dyn Upper<u16> + Send>, u8) {
    alone::<dyn Alone<u32>, _>();
    (lower, named.name())
}

pub fn unsized_values(of: &str, inside: &Tail<str>) -> usize {
    std::mem::size_of_val(of) + std::mem::size_of_val(inside) + std::mem::size_of_val(&inside.1)
}

pub fn found_out() {
    let (first, ref second);
    first = 5;
    second = "";
    let ref third;
    third = "";
}

pub fn repeated<const N: usize>() -> ([Option<String>; N], [String; 1], [PhantomData<String>; 3]) {
    const NONE: Option<String> = None;
    ([NONE; N], [String::new(); 1], [PhantomData; 3])
}

pub fn calls() -> u8 {
    let two = |one: u8, two| one + two;
    let later = async { 1u8 };
    unsafe { print(std::ptr::null(), 1i32, 1.0f64) }
    drop(later);
    two(1, 2)
}

pub fn offsets() -> usize {
    std::mem::offset_of!(Point, y.1) + std::mem::offset_of!((u8, Copied<u16>), 1.0)
}

pub fn patterns(of: &(i8, [u8; 4]), all: Vec<(u8, u8)>) -> i8 {
    let (sign, [first, .., last]) = of;
    let [one, rest @ ..] = &of.1;
    let (mut two, mut three);
    [two, .., three] = of.1;
    for &(ref one, two) in &all {}
    match *sign {
        -128..=-1 => -1,
        0 => 0,
        _ => 1,
    }
}

pub fn branches(of: Option<u8>) -> Result<u8, Box<dyn std::error::Error + Send + Sync>> {
    let found = loop {
        if let Some(found) = of {
            break found;
        }
        return Err("nothing")?;
    };
    let either = if found > 1 { Ok(found) } else { Err("small") };
    let never: u8 = if found > 2 { panic!() } else { 1 };
    Ok(either? + never)
}

pub fn indices(names: &HashMap<&str, u8>, owned: String, all: &[f32]) -> (u8, f32) {
    let part: &[f32] = &all[1..];
    (names[&*owned], part[0] + half(1.5))
}

pub fn operators(one: u8, two: &u8) -> (u8, bool) {
    let mut sum = one + two;
    sum += two;
    sum <<= &1;
    (sum & two, &one == two && two < &3)
}

/// The size of the field depends on an associated type that there is only if `Node` has a size.
pub struct Node {
    next: AtomicPtr<Node>,
}
impl Display for Node {
    fn fmt(&self, _: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        Ok(())
    }
}

pub fn next(of: &'static Node) -> (*mut Node, &'static dyn Display) {
    (of.next.load(Ordering::Acquire), of)
}

/// Only the clause of the method says that this has a size.
pub struct Loose<T: ?Sized>(T);
impl<T: ?Sized> Loose<T> {
    pub fn boxed(self) -> Box<Self>
    where
        Self: Sized,
    {
        Box::new(self)
    }
}

/// An `impl` without this method takes over its hidden type as well.
pub trait Serve<T> {
    fn serve<U>(self, _: U) -> impl Iterator<Item = (T, U)>
    where
        Self: Sized,
    {
        std::iter::empty()
    }
}
impl<A, B> Serve<(A, B)> for Vec<A> {}

pub fn taken_over(of: Vec<u8>) -> Option<((u8, bool), char)> {
    of.serve('a').next()
}

/// The bounds of the hidden type name an associated type.
pub trait Taker<T> {
    type Left;
}
pub struct Rest<I>(I);
impl<I: Iterator> Taker<I::Item> for Rest<I> {
    type Left = I;
}
pub fn rest<I: Iterator>(of: I) -> impl Taker<I::Item, Left = I> {
    Rest(of)
}

/// The clause has no parameters, so it counts only if nothing else says that `u8` can be copied.
pub fn told<T>(of: T) -> (T, u8)
where
    u8: Copy,
    Copied<u8>: Sized,
{
    let twice = [Copied(1u8).0; 2];
    (of, twice[1])
}

/// The clause must not decide what the range in the loop is made of.
pub fn counted<T: Copy>(of: std::ops::Range<T>, count: usize) -> Option<T>
where
    std::ops::Range<T>: Iterator<Item = T>,
{
    let mut last = None;
    for n in 0..count {
        last = of.clone().nth(n);
    }
    last
}
