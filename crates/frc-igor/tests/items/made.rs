//! Items that are written in ways that only matter to someone who reads them off an expanded tree.

#![allow(unused)]

use std::fmt::{Debug, Display};

macro_rules! byte {
    () => {
        u8
    };
}

macro_rules! three {
    () => {
        3
    };
}

pub const SIZE: usize = 2;

pub struct Grid<const WIDTH: usize, const HEIGHT: usize = { SIZE + 1 }>(pub [[u8; WIDTH]; HEIGHT]);

// A name can be a type or a constant, and rustc finds out which one it is as late as it needs to.
pub struct Named(pub Grid<SIZE>, pub Grid<{ SIZE }, SIZE>, pub [byte!(); three!()], pub [u8; SIZE]);

macro_rules! twice {
    ($size:ident) => {
        pub fn twice(one: Grid<$size, $size>, other: &Grid<$size>) -> [Grid<$size>; $size] {
            unreachable!()
        }
    };
}

twice!(SIZE);

// Each of the members comes from a call, and one of the calls from another one.
macro_rules! members {
    ($($name:ident: $ty:ty;)*) => { $(fn $name(&self, one: &$ty) -> &$ty;)* };
    (all) => { members! { first: u8; second: Self::Item; } type Item: Debug; };
}

pub trait Made {
    members!(all);
    #[cfg(not(all()))]
    fn never(&self);
    const COUNT: usize = three!();
}

macro_rules! both {
    ($($ty:ty),*) => { $(
        impl Made for $ty {
            type Item = $ty;
            fn first(&self, one: &u8) -> &u8 { unreachable!() }
            fn second(&self, one: &Self::Item) -> &Self::Item { self }
        }
    )* };
}

both!(u32, [u8; SIZE], fn(&u8) -> byte!());

macro_rules! packed {
    ($($hint:tt)*) => {
        #[repr($($hint)*)]
        pub struct Packed<#[cfg(not(all()))] Gone, T: Copy>(pub u8, #[cfg(all())] pub T);
    };
}

packed!(C, packed(2));

#[cfg_attr(all(), repr(u16))]
pub enum Small {
    One = 1,
    Two(#[cfg(not(all()))] u8, u32) = 2,
}

// The parameters that nobody named come behind the others, the inner one first.
pub fn inner<'a, T>(one: impl Iterator<Item = impl Display + 'a>, two: &'a impl Into<T>, three: &(impl Copy, &T)) {}

pub fn calls(one: &dyn Fn(&u8, [u8; SIZE]) -> &u8, two: impl FnOnce(&str) -> Box<dyn for<'a> Fn(&'a u8) -> &'a u8>) {}

// What is in a length does not belong to the function.
pub fn length(one: [u8; {
        fn inside(one: impl Debug, two: &u8) {}
        impl Made for (u8,) {
            members! {}
            type Item = [u8; { 1 + 1 }];
            fn first(&self, one: &u8) -> &u8 { unreachable!() }
            fn second(&self, one: &Self::Item) -> &Self::Item { unreachable!() }
        }
        4
    }]) {
    struct Local<'a>(&'a [u8; three!()]);
    impl Local<'_> {
        fn of(self, other: Local) -> Self { self }
    }
}

unsafe extern "C" {
    safe fn known(one: &u8, ...) -> byte!();
    fn unknown(#[cfg(not(all()))] gone: u8, two: Option<&u8>);
    static VALUE: [u8; SIZE];
}

#[derive(Clone, Debug)]
pub struct Derived<T>(pub T);
