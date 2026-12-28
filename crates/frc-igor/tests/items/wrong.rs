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
