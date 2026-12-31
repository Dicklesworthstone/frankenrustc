//! The macro for `program.rs`. It allocates, so its crate has an allocator of its own, as every procedural macro has.

use proc_macro::{TokenStream, TokenTree};

/// Gives a type a function that repeats its definition.
#[proc_macro_derive(Described)]
pub fn described(item: TokenStream) -> TokenStream {
    let text = item.to_string();
    let mut tokens = item.into_iter();
    let is_start = |token: &TokenTree| ["struct", "enum"].contains(&&*token.to_string());
    tokens.find(is_start).expect("the definition of a type");
    let name = tokens.next().expect("a name");
    format!("impl {name} {{ fn described() -> &'static str {{ {text:?} }} }}").parse().unwrap()
}
