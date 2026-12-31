//! Procedural macros for the other programs here.

extern crate proc_macro;

use proc_macro::TokenStream;

/// Gives back what it gets.
#[proc_macro_attribute]
pub fn keep(_: TokenStream, item: TokenStream) -> TokenStream {
    item
}

#[proc_macro_derive(One, attributes(helper))]
pub fn one(_: TokenStream) -> TokenStream {
    TokenStream::new()
}

#[proc_macro_derive(Two)]
pub fn two(_: TokenStream) -> TokenStream {
    TokenStream::new()
}

/// Makes a struct with a name that has nothing to do with that of the type.
#[proc_macro_derive(Same)]
pub fn same(_: TokenStream) -> TokenStream {
    "pub struct Same; impl Same { pub const HERE: u8 = 1; }".parse().unwrap()
}
