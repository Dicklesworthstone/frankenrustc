//! rustc rejects how a type implements `Drop` here, and goes on as if it did not implement it at all.

#![feature(view_types)]
#![allow(incomplete_features)]

pub struct List<T> {
    head: T,
}

impl Drop for List<i32> {
    fn drop(&mut self) {}
}

pub fn make() -> i32 {
    let list = List { head: 1 };
    list.head
}

pub struct Two {
    one: u8,
    two: u8,
}

/// Cortex does not know types that show only some fields.
pub fn sees_one(two: &std::view::view_type!(Two.{ one })) -> u8 {
    two.one
}
