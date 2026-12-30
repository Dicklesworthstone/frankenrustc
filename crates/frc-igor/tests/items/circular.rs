//! Items whose meaning depends on itself, and some that only look like it. rustc stops at the first one, so Cortex has to
//! judge them before it.
#![allow(dead_code)]

pub trait Two {
    type A;
    type B;
}

pub trait Of<X> {
    type Out;
}

mod wrong {
    use super::{Of, Two};

    pub trait Own: Own {}

    pub trait Upper: Lower {}

    pub trait Lower: Upper {}

    pub trait Item: Iterator<Item = Self::Item> {}

    /// To find the trait of `T::B`, rustc reads the whole bound.
    pub fn bound<T: Two<A = T::B>>(_: T) {}

    pub fn clause<T: Two>(_: T)
    where
        T: Two<A = T::B>,
    {
    }

    pub fn argument<T: Of<T::Out>>(_: T) {}

    pub fn crossed<T: Two<A = U::A>, U: Two<A = T::A>>(_: T, _: U) {}

    pub struct Default<T = Default>(T);

    pub type Loop = Option<Loop>;
}

mod right {
    use super::Two;

    pub trait Item: Iterator<Item = Self::Own> {
        type Own;
    }

    /// Here nothing has to be found.
    pub fn full<T: Two<A = <T as Two>::B>>(_: T) {}

    pub fn another<T: Iterator<Item = T::A> + Two>(_: T) {}

    pub fn clause<T: Two>(_: T)
    where
        T: Iterator<Item = T::A>,
    {
    }

    pub fn inside<T: Two<A: Into<T::B>>>(_: T) {}

    pub fn crossed<T: Two<A = U::A>, U: Two>(_: T, _: U) {}
}
