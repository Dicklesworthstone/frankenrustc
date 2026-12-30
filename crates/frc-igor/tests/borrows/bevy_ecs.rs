//! rustc makes an exception for a type called `ParamSet` in a crate with the name of this file: what looking up the types in
//! its bounds demands is taken for granted. It accepts all functions here but the last. See `../borrows.rs`.
#![allow(dead_code, unused_variables)]

pub trait SystemParam {
    type State;
}

pub struct Query<T>(T);

impl<T: 'static> SystemParam for Query<T> {
    type State = ();
}

pub struct ParamSet<T: SystemParam>(T)
where
    T::State: Sized;

pub fn takes_a_set<'a>(one: ParamSet<Query<&'a u8>>) {
    let two: ParamSet<_> = one;
}

pub fn takes_a_reference_to_one<'a>(one: &ParamSet<Query<&'a u8>>) {}

pub struct OtherSet<T: SystemParam>(T)
where
    T::State: Sized;

/// Under any other name, `'a` has to be `'static`.
pub fn takes_another_set<'a>(one: OtherSet<Query<&'a u8>>) {}
