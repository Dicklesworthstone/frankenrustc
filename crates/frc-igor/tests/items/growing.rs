//! Types whose fields need one more lifetime bound each time one looks, and some that only look like it. Nobody has to write
//! such bounds, so both rustc and Cortex go on until nothing is added. rustc gives up for the whole crate at
//! `recursion_limit`, and Cortex once went on for ever.
#![allow(dead_code)]

pub trait Has {
    type Next: Has;
}

mod wrong {
    use super::Has;

    /// `T: 'a`, so `T::Next: 'a`, so `<T::Next as Has>::Next: 'a`.
    pub struct List<'a, T: Has> {
        next: Box<List<'a, T::Next>>,
        node: &'a T,
    }

    pub struct Even<'a, T: Has> {
        next: Option<Box<Odd<'a, T>>>,
    }

    pub struct Odd<'a, T: Has> {
        next: Vec<Even<'a, T::Next>>,
        node: &'a T,
    }
}

mod right {
    use super::Has;

    /// Nothing here asks for `T: 'a`.
    pub struct Loose<'a, T: Has> {
        next: Option<Box<Loose<'a, T::Next>>>,
        node: &'a u8,
    }

    /// Always the same bound.
    pub struct Same<'a, T: Has> {
        next: Option<Box<Same<'a, T>>>,
        node: &'a T::Next,
    }

    pub struct Once<'a, T: Has> {
        next: Same<'a, T::Next>,
        node: &'a T,
    }
}
