//! What `nested.rs` does not have: other crates, derives, attributes, globs that disagree, and items in bodies.
#![doc = words!()]
#![feature(cfg_accessible, macro_attr, macro_derive)]
#![allow(ambiguous_glob_reexports, out_of_scope_macro_calls, unused)]

#[macro_use]
extern crate alloc as heap;
extern crate self as me;

macro_rules! words {
    () => {
        "words"
    };
}

pub use heap::vec::{self, Vec as List};
use std::collections::{hash_map::*, *};
use std::fmt::{self, Debug as _, Display as _};
use std::io::Result;
use std::u8;

#[derive(Clone, Copy, Debug, Default, PartialEq, ::std::cmp::Eq, std::hash::Hash)]
pub enum Color {
    #[default]
    Red,
    Green,
}

use Color::*;

pub mod left {
    pub struct Same;
    pub struct Both;
    pub fn only_left() {}
}
pub mod right {
    pub struct Same;
    pub use super::left::Both;
    pub(super) use super::left::only_left;
}
pub use left::*;
pub use right::*;

#[macro_export]
macro_rules! everywhere {
    ($($name:ident)*) => { $(pub const $name: usize = $crate::count!($name);)* };
}
#[macro_export(local_inner_macros)]
macro_rules! count {
    () => { 0 };
    ($name:ident) => { helped!() };
}
#[macro_export]
macro_rules! helped {
    () => {
        1
    };
}

mod uses {
    crate::everywhere!(A B);
    me::everywhere!(C);
    use crate::uses as again;
    pub(in crate::uses) use again::{A as First, uses_nothing::*};
    mod uses_nothing {}
}

#[cfg_accessible(std::collections::BTreeMap)]
mod there {
    pub use std::collections::BTreeMap;
}
#[cfg_accessible(std::collections::NoSuchMap)]
mod not_there {
    compile_error!("this has no such map");
}

macro_rules! marked {
    attr() ($($item:tt)*) => { $($item)* pub struct Marked; };
    derive() ($($item:tt)*) => { pub struct Derived; };
    () => { pub struct Called; };
}
#[marked]
fn has_an_attribute() {}
mod called {
    marked!();
    #[derive(marked)]
    struct HasADerive;
}

#[rustfmt::skip]
fn body(#[allow(unused)] argument: u8) -> usize {
    macro_rules! inner { ($e:expr) => { { use left::Same; fn shadow() {} $e } }; }
    fn shadow() {}
    use right::Same as Other;
    let found = match argument {
        #[cfg(false)]
        0 => no_such_macro!(),
        _ => inner!(vec![1_u8, argument].len()),
    };
    {
        use self::rest_of_the_world as _;
        enum Local { V { field: u8 } }
        use Local::V;
        println!("{found}");
    }
    found
}

mod rest_of_the_world {}

trait Has {
    const NUMBER: usize = count!();
    fn method(&self) {}
    type Kind;
}

impl Has for Color {
    type Kind = Vec<u8>;
}

unsafe extern "C" {
    fn getenv(name: *const u8) -> *const u8;
}
