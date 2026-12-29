//! Bodies that need more than most programs do: clauses about types without parameters, arguments without a size, statics
//! that are wrong themselves, and types that only one of rustc's two trait solvers looks into. rustc rejects two of them.

#![feature(intrinsics, trivial_bounds, type_alias_impl_trait, unsized_fn_params)]
#![allow(internal_features, trivial_bounds)]

pub trait Same<Marker> {
    type Type;
}

impl<T, Marker> Same<Marker> for T {
    type Type = T;
}

/// What the clause says must not count in the next function.
pub fn copies<Marker>(text: &String) -> String
where
    <String as Same<Marker>>::Type: Copy,
{
    *text
}

pub fn moves(text: &String) -> String {
    *text
}

/// Nor may what the last one found out count here.
pub fn copies_twice(text: String) -> (String, String)
where
    String: Copy,
{
    (text, text)
}

pub fn takes(bytes: [u8], more: u8) -> usize {
    bytes.len() + more as usize
}

pub fn gives(bytes: Box<[u8]>, other: Box<[u8]>) -> usize {
    takes(*bytes, 1) + takes(*other, other_byte())
}

fn other_byte() -> u8 {
    2
}

pub trait Meal {
    fn eat(self, with: String);
}

pub fn eats(meal: Box<dyn Meal>, with: String) {
    meal.eat(with)
}

unsafe extern "C" {
    static WITHOUT_LENGTH: [u8];
}

pub fn first() -> u8 {
    unsafe { WITHOUT_LENGTH[0] }
}

struct Later<F: FnOnce()>(F, F::Output);

/// The new solver knows here what `impl Sized` is, but not where it asks whether the value needs a drop.
pub fn hidden() -> impl Sized {
    Later(hidden, ());
}

#[derive(Clone, Copy)]
pub enum Never {}

type Secret = impl Copy;

/// Its name does not tell that there is an `impl Trait` inside.
pub struct Holds(Secret);

/// This body knows that `Holds` has no values, so nothing reaches the arm.
#[define_opaque(Secret)]
pub fn knows(never: Never) -> Secret {
    if false {
        match Holds(knows(never)) {
            _ => {}
        }
    }
    never
}

pub struct Named<'a> {
    field: &'a <() as Same<u8>>::Type,
    pair: &'a <(String, u8) as Same<u8>>::Type,
}

pub fn takes_apart(Named { field: (), pair: (text, number) }: Named<'_>) -> usize {
    text.len() + *number as usize
}

/// It has no body.
#[rustc_intrinsic]
pub unsafe fn unreachable() -> !;
