//! rustc accepts only `in_a_closure_and_static`. Custody cannot tell yet, and has to say so instead of accepting all of
//! them. See `../borrows.rs`.
#![feature(adt_const_params, generic_const_parameter_types, unsized_const_params)]
#![allow(dead_code, incomplete_features, unused_variables)]

pub trait Gives {
    type Given<'a>
    where
        Self: 'a;
}

/// The closure has to prove the bound again, and so that `T` outlives every `'a`.
pub fn in_a_closure<T>(one: T)
where
    for<'a> T: Gives<Given<'a> = ()>,
{
    || {
        let two = one;
    };
}

pub fn in_a_closure_and_static<T: 'static>(one: T)
where
    for<'a> T: Gives<Given<'a> = ()>,
{
    || {
        let two = one;
    };
}

pub fn a_constant_with_a_lifetime<'a, const N: &'a u32>() {
    let one: &'static u32 = N;
}
