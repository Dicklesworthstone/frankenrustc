//! rustc rejects one item for each rule here, and Cortex must not accept any of them.

pub struct Copied<T: Copy>(pub T);
pub struct Bytes<const N: u8>;

pub trait Shape {
    type Unit: Copy;
    const SIDES: usize;
    fn area(&self, scale: u8) -> u32;
    fn name<T>(&self, of: T);
}

pub trait Same {
    fn same(&self, other: &Self) -> bool;
}

pub trait Holds {
    type Item;
}

pub struct Square;
pub struct Circle;
pub struct Line;

// E0277: what a type asks for.
pub struct NoCopy(pub Copied<String>);

// E0277: a length for something without a size.
pub fn unsized_items(_: &[[u8]; 2]) {}

// E0277: a default that its own bound rules out.
pub struct Default<T: Copy = String>(pub T);

// E0277: a clause that nobody can make true.
pub fn never() -> u8
where
    String: Copy,
{
    0
}

// E0277: shared between threads.
pub static SHARED: std::cell::Cell<u8> = std::cell::Cell::new(0);

// E0038: `Self` as an input.
pub fn takes_same(_: &dyn Same) {}

// E0191: without its associated type.
pub fn takes_holds(_: &dyn Holds) {}

// A constant of another type, for which there is no code.
pub fn bytes<const N: usize>(_: Bytes<N>) {}

// E0207: nothing tells `T`.
impl<T> Square {
    pub fn new(_: T) -> Self {
        Square
    }
}

// E0307: not a receiver.
impl Line {
    pub fn length(self: u32) {}
}

// E0046: most of the trait is missing.
impl Shape for Line {
    type Unit = u8;
}

impl Shape for Square {
    // E0277: not what the trait promises.
    type Unit = String;
    // E0326
    const SIDES: u8 = 4;

    // E0053
    fn area(&self, _: u16) -> u32 {
        0
    }

    // E0276: more than the trait asks for.
    fn name<T: Copy>(&self, _: T) {}
}

impl Shape for Circle {
    type Unit = u8;
    const SIDES: usize = 0;

    // E0186: without a receiver.
    fn area(_: u8) -> u32 {
        0
    }

    // E0049: without the parameter.
    fn name(&self, _: u8) {}
}

// E0119: every type that is `Clone` has it already.
pub trait Marked {}
impl<T: Clone> Marked for T {}
impl Marked for Square2 {}
#[derive(Clone)]
pub struct Square2;

// E0119: `String` may become `Copy` some day.
pub trait Later {}
impl<T: Copy> Later for T {}
impl Later for String {}

// E0117: neither the trait nor the type is from here.
impl std::fmt::Display for Vec<u8> {
    fn fmt(&self, _: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        Ok(())
    }
}

// E0210: a parameter comes before the type of this crate.
impl<T> PartialEq<Circle> for Box<T> {
    fn eq(&self, _: &Circle) -> bool {
        false
    }
}

// E0204: a field that is not `Copy`.
#[derive(Clone)]
pub struct Named(pub String);
impl Copy for Named {}

// E0184: `Copy` next to `Drop`.
#[derive(Clone, Copy)]
pub struct Closed;
impl Drop for Closed {
    fn drop(&mut self) {}
}

// E0366: only for one type.
pub struct Some1<T>(pub T);
impl Drop for Some1<u8> {
    fn drop(&mut self) {}
}

// E0367: only for types that are `Copy`.
pub struct Some2<T>(pub T);
impl<T: Copy> Drop for Some2<T> {
    fn drop(&mut self) {}
}

// E0200: without `unsafe`.
pub struct Shared(pub *const u8);
impl Send for Shared {}

// E0199: with `unsafe`.
pub trait Safe {}
unsafe impl Safe for Shared {}

// E0371: the type has the trait already.
pub trait Below {}
pub trait Above: Below {}
impl Below for dyn Above {}

// E0116: a type of another crate.
impl Vec<u8> {
    pub fn first_byte(&self) {}
}

// E0592: the same name for the same types.
pub struct Pair<A, B>(pub A, pub B);
impl<A> Pair<A, u8> {
    pub fn swap(&self) {}
}
impl<B> Pair<u8, B> {
    pub fn swap(&self) {}
}

// E0740: a field of a union that has to be dropped.
pub union Either {
    pub left: u8,
    pub right: String,
}

// E0091: a parameter without a use.
pub type Unused<T> = u8;

// E0191: what are the items?
pub type Items = dyn Iterator;

// E0221: both traits have such a type.
pub trait One {
    type Same;
}
pub trait Two {
    type Same;
}
pub fn both<T: One + Two>(_: T::Same) {}

// E0038: `&Rc<Self>` does not become `&Rc<dyn Held>`.
pub trait Held {
    fn held(self: &std::rc::Rc<Self>);
}
pub fn hold(_: &dyn Held) {}

// E0277: `Copy` is said about `This`, and not about `Kept`, which a clause makes the same.
pub trait Itself {
    type This: ?Sized;
}
pub trait Keeps {
    type Kept: Itself<This: Copy>;
}
pub fn kept<T: Keeps>(_: Copied<T::Kept>)
where
    T::Kept: Itself<This = T::Kept>,
{
}

// E0277: every type is `Whole2`, and with that `Partial2`, but not `Copy`.
pub trait Partial2: Copy {}
pub trait Whole2: Partial2 {}
impl<T> Partial2 for T where T: Whole2 {}
impl<T> Whole2 for T {}

// The same type is fine in the first function, but in the second one the constant has another type.
pub fn row<const N: usize>(_: [u8; N]) {}
pub fn short_row<const N: u8>(_: [u8; N]) {}

// The same in an alias, which nobody has to use for that.
pub type Row<const N: bool> = [u8; N];

// E0119: one of many arrays has it already.
pub trait Size {}
macro_rules! sizes {
    ($($length:literal)*) => { $(impl<T> Size for [T; $length] {})* };
}
sizes!(0 1 2 3 4 5 6 7 8 9);
impl Size for [u8; 3] {}

// E0277: and the others do not.
pub struct Sized2<T: Size>(pub T);
pub fn ten(_: Sized2<[u8; 10]>) {}

// E0212: there is one for each `'x`.
pub trait Lends<T> {
    type Lent;
}
pub fn lent<T: for<'x> Lends<&'x u8>>(_: T::Lent) {}

// E0212: a trait above says it.
pub trait LendsAll: for<'x> Lends<&'x u8> {}
pub struct Lent<T: LendsAll>(pub T::Lent);

// E0228: `dyn Below + 'r`, or `dyn Below + 'static`?
pub trait Within {
    type In<'a, T: ?Sized + 'a>;
}
pub fn within<'r, T: Within>(_: T::In<'r, dyn Below>) {}

// E0582: an iterator with an item for each `'x`.
pub fn for_each<T: for<'x> Iterator<Item = &'x u8>>(_: T) {}

// E0582: the same for a trait object.
pub fn for_each_dyn(_: &dyn for<'x> Iterator<Item = &'x u8>) {}

// E0581: a function for each `'x`, without a use for it.
pub struct NoInput(pub for<'x> fn() -> &'x u8);

// E0277: `T` hears functions for one lifetime each, and not a function for all of them.
pub trait Hears<T> {}
pub struct HearsAll<T: Hears<for<'x> fn(&'x u8)>>(pub T);
pub struct HearsEach<T: for<'x> Hears<fn(&'x u8)>>(pub HearsAll<T>);

// E0277: a function for one kind of functions, or one for each lifetime.
pub struct NestedAll<T: Hears<fn(for<'x> fn(&'x u8))>>(pub T);
pub struct NestedEach<T: Hears<for<'x> fn(fn(&'x u8))>>(pub NestedAll<T>);

// E0277: the trait says it for each `'x`, so whoever uses the trait has to prove it.
pub trait Stores<'a>
where
    for<'x> <Self as Stores<'x>>::Stored: Clone,
{
    type Stored;
}
pub fn stores<'a, T: Stores<'a>>(_: T) {}

// E0191: one of two is there.
pub trait Twice: Lends<u8, Lent = u8> + Lends<u16> {}
pub fn twice(_: &dyn Twice) {}

// E0277: a trait implies its supertraits, and nothing else about their associated types.
pub trait Copies: Iterator
where
    Self::Item: Copy,
{
}
pub fn copies<T: Copies>(_: T) {}
