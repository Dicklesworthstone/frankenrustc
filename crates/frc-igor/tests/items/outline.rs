//! Items whose signatures, generics, clauses and bounds take some of rustc's rules to get right.

use std::fmt::{Debug, Display};
use std::ops::Deref;

pub struct Plain<'a, T: ?Sized, const N: usize = 3> {
    pub reference: &'a T,
    pub counts: [u8; N],
}

// The lifetime of an object that nobody wrote depends on where it stands.
pub struct Objects<'a> {
    pub alone: Box<dyn Debug>,
    pub behind: &'a dyn Debug,
    pub inside: &'a Box<dyn Debug>,
    pub bounded: Plain<'a, dyn Debug>,
    pub two: Bounded<'a, 'static, dyn Debug + Send>,
    pub function: fn(&dyn Debug) -> Box<dyn Debug>,
}

pub struct Bounded<'a, 'b, T: ?Sized + 'b>(pub &'a u8, pub &'b T);

pub trait Outlived<'a>: 'a {}
pub struct WithBound<'a>(pub Box<dyn Outlived<'a>>);

pub enum Choice<T, U = Vec<<T as Iterator>::Item>>
where
    T: Iterator<Item: Display>,
    U: IntoIterator<Item = T::Item>,
{
    One(T),
    Other(U, T::Item),
    Neither,
}

pub union Bits {
    pub int: u32,
    pub float: f32,
}

pub type Pair<'a, T> = (&'a T, Option<&'a T>);
pub type Callback<'a> = Box<dyn Fn(&str, &'a u8) -> Pair<'a, u8> + Send + 'a>;

pub trait Shape: Sized {
    type Part<'a>: Iterator<Item = &'a Self> + 'a
    where
        Self: 'a;
    type Name: Deref<Target: Display> + ?Sized;
    const SIDES: usize;
    fn parts<'a>(&'a self) -> Self::Part<'a>;
    fn name(&self) -> &Self::Name;
    fn first(&self, others: &[Self]) -> Option<Self>;
}

pub trait Child<X = Self>: Shape + From<X>
where
    Self::Name: Clone,
    X: PartialEq<Self>,
{
    fn renamed(self, name: Self::Name) -> Self;
}

pub trait Unsized {
    fn boxed(self: Box<Self>) -> Box<dyn Unsized>;
}

pub struct Square(pub u8);

impl Shape for Square {
    type Part<'a> = std::iter::Once<&'a Square>;
    type Name = Box<str>;
    const SIDES: usize = 4;
    fn parts<'a>(&'a self) -> Self::Part<'a> {
        std::iter::once(self)
    }
    fn name(&self) -> &Self::Name {
        unimplemented!()
    }
    fn first(&self, _: &[Self]) -> Option<Self> {
        None
    }
}

impl<'a, T: Clone + 'a, const N: usize> Plain<'a, T, N>
where
    for<'b> &'b T: Into<String>,
{
    // One lifetime is late and one is early, because a clause mentions it.
    pub fn both<'b, 'c: 'c, U>(&self, one: &'b U, other: &'c U) -> &'b U
    where
        U: PartialOrd<T>,
    {
        let _ = other;
        one
    }

    pub fn elided(&self, text: &str) -> Plain<'_, T, N> {
        let _ = text;
        Plain { reference: self.reference, counts: self.counts }
    }

    pub fn own(self) -> Self {
        self
    }
}

impl<'a, T: Iterator<Item = &'a str>> From<T> for Bounded<'a, 'a, str> {
    fn from(_: T) -> Self {
        unimplemented!()
    }
}

pub fn returned_only<'a>() -> &'a str {
    ""
}

pub fn projected<'a, T: Shape>(part: T::Part<'a>, shape: &'a T) -> <T as Shape>::Part<'a>
where
    T: 'a,
{
    let _ = shape;
    part
}

pub fn arguments(show: impl Display + Clone, all: &[impl AsRef<str>], call: impl for<'a> Fn(&'a str) -> &'a str) {
    let _ = (show, all.len(), call);
}

pub fn shortened<I: IntoIterator>(items: I) -> Vec<I::Item>
where
    I::IntoIter: ExactSizeIterator,
    <I::Item as ToOwned>::Owned: Debug,
    I::Item: Clone,
{
    items.into_iter().collect()
}

pub fn pointers(call: unsafe extern "C" fn(*const u8, ...) -> i32, back: for<'a> fn(&'a u8, &u8) -> &'a u8) -> ! {
    let _ = (call, back);
    loop {}
}

pub const ZERO: [&str; 2] = ["", ""];
pub static HANDLER: &(dyn Fn(&u8) -> &u8 + Sync) = &|one| one;

unsafe extern "C" {
    pub safe fn abs(value: i32) -> i32;
    pub fn printf(format: *const u8, ...) -> i32;
    pub static environ: usize;
}

/// Many implementations for types with the same head, and one for any length.
pub trait Half {
    type Half: Copy;
}
macro_rules! halves {
    ($($length:literal $half:literal,)*) => {
        $(impl Half for [u8; $length] {
            type Half = [u8; $half];
        })*
    };
}
halves!(0 0, 2 1, 4 2, 6 3, 8 4, 10 5, 12 6, 14 7, 16 8,);
impl<const N: usize> Half for [u16; N] {
    type Half = [u8; N];
}
impl<T: Half> Half for [Option<T>; 4] {
    type Half = T::Half;
}
pub struct Halves<T: Half> {
    pub quarter: <<[u8; 8] as Half>::Half as Half>::Half,
    pub bytes: <[u16; 5] as Half>::Half,
    pub inner: <[Option<[u8; 6]>; 4] as Half>::Half,
    pub open: <[Option<T>; 4] as Half>::Half,
}

/// Lifetimes that a type declares, with other types between them and their use.
pub trait Looks<'a> {
    fn look(&self) -> &'a u8;
}
pub type Listens<T> = fn(T) -> usize;
pub struct Between {
    pub alias: for<'a> fn(Listens<&'a u8>),
    pub outer: for<'a> fn(Listens<for<'b> fn(&'a u8, &'b u8)>, &'a u8),
    pub outside: for<'a> fn(fn(&'a u8)),
    pub inside: fn(for<'a> fn(&'a u8)),
    pub object: for<'a> fn(&'a mut (dyn Looks<'a> + 'a), &'a dyn Looks<'a>) -> &'a u8,
    pub usual: Box<dyn for<'a> Fn(&'a dyn Looks<'a>, Box<dyn Looks<'a> + 'a>) -> Listens<&'a u8>>,
    pub left_out: fn(&u8, &dyn Fn(&u8) -> &u8) -> usize,
}
pub fn calls<'a, F>(_: F, _: Listens<&'a u8>, _: &dyn Looks<'a>)
where
    F: for<'b> Fn(Listens<&'b u8>, &'b dyn Looks<'a>) -> Listens<fn(&'b u8)>,
{
}
pub trait Shows<'a> {
    type Shown;
}
pub trait ShowsAll: for<'a> Shows<'a, Shown = fn(&'a u8)> {}
pub struct ShownBy<'a>(pub &'a dyn ShowsAll);

/// The first clause is one of the trait, the second one is a bound of the associated type.
pub trait Holds<'a>
where
    for<'x> <Self as Holds<'x>>::Held: Clone,
    <Self as Holds<'a>>::Held: Send,
{
    type Held;
}

/// What a trait implies does not have to be said again, and what it only asks for does.
pub trait Copies: Iterator
where
    Self::Item: Copy,
{
}
pub fn copies<T: Copies>(_: T)
where
    T::Item: Copy,
{
}
pub trait Implies: Iterator<Item: Copy> {}
pub fn implies<T: Implies>(_: T) {}

/// Without a bound, a clause says that the type is well-formed. rustc drops it for a parameter, also under the name `Self`.
pub trait Empty {
    fn of_self(&self)
    where
        Self:;
    fn of_vec(&self)
    where
        Vec<Self>:,
        Self: Sized;
}
#[rustfmt::skip]
impl<T> Empty for T {
    fn of_self(&self) where Self: {}
    fn of_vec(&self) where Vec<Self>:, Self: Sized {}
}
