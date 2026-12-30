//! A function and a variable that another crate could replace, but none does. They are used by a second name.
#![feature(extern_item_impls, extern_item_default_impls)]
#![allow(incomplete_features)]

#[eii(greeting)]
pub fn greet(number: u64) {
    println!("nobody says otherwise: {number}");
}

#[eii(amount)]
pub static AMOUNT: u64 = 5;

fn main() {
    greet(AMOUNT);
}
