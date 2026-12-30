//! Every kind of fragment, taken by a macro that wants another kind. Many of these calls are errors, and those have to be
//! errors in both. No program does anything here: only what the macros make is compared.

#![feature(macro_guard_matcher)]
#![allow(unused)]

macro_rules! end {
    ($($all:tt)*) => {};
}

macro_rules! take_block {
    ($x:block $($rest:tt)*) => { end!($x $($rest)*); };
}
macro_rules! take_expr {
    ($x:expr $(, $($rest:tt)*)?) => { end!($x $($($rest)*)?); };
}
macro_rules! take_expr_2021 {
    ($x:expr_2021 $(, $($rest:tt)*)?) => { end!($x $($($rest)*)?); };
}
macro_rules! take_guard {
    ($x:guard $(, $($rest:tt)*)?) => { end!($x $($($rest)*)?); };
}
macro_rules! take_ident {
    ($x:ident $($rest:tt)*) => { end!($x $($rest)*); };
}
macro_rules! take_item {
    ($x:item $($rest:tt)*) => { end!($x $($rest)*); };
}
macro_rules! take_lifetime {
    ($x:lifetime $($rest:tt)*) => { end!($x $($rest)*); };
}
macro_rules! take_literal {
    ($x:literal $($rest:tt)*) => { end!($x $($rest)*); };
}
macro_rules! take_meta {
    ($x:meta $($rest:tt)*) => { end!($x $($rest)*); };
}
macro_rules! take_pat {
    ($x:pat $(, $($rest:tt)*)?) => { end!($x $($($rest)*)?); };
}
macro_rules! take_pat_param {
    ($x:pat_param $(| $($rest:tt)*)?) => { end!($x $($($rest)*)?); };
}
macro_rules! take_path {
    ($x:path $(, $($rest:tt)*)?) => { end!($x $($($rest)*)?); };
}
macro_rules! take_stmt {
    ($x:stmt $(; $($rest:tt)*)?) => { end!($x $($($rest)*)?); };
}
macro_rules! take_ty {
    ($x:ty $(, $($rest:tt)*)?) => { end!($x $($($rest)*)?); };
}
macro_rules! take_vis {
    ($x:vis $(, $($rest:tt)*)?) => { end!($x $($($rest)*)?); };
}

/// Gives some tokens to all of them.
macro_rules! take {
    ($($x:tt)*) => {
        take_block!($($x)*);
        take_expr!($($x)*);
        take_expr_2021!($($x)*);
        take_guard!($($x)*);
        take_ident!($($x)*);
        take_item!($($x)*);
        take_lifetime!($($x)*);
        take_literal!($($x)*);
        take_meta!($($x)*);
        take_pat!($($x)*);
        take_pat_param!($($x)*);
        take_path!($($x)*);
        take_stmt!($($x)*);
        take_ty!($($x)*);
        take_vis!($($x)*);
    };
}

/// The same fragment in different places.
macro_rules! forms {
    ($x:tt) => {
        take!($x);
        take!(#[allow(unused)] $x);
        take!(#[first] #[second = "a"] $x);
        take!(/** Text */ $x);
        take!(#[allow(unused)] $x + 1);
        take!(#[allow(unused)] -$x);
        take!(#[allow(unused)] $x.name);
        take!(#[allow(unused)] $x = 1);
        take!(#[allow(unused)] let a = $x);
        take!(#[allow(unused)] name!($x));
        take!(#[allow(unused)] name! { $x });
        take!(#[allow(unused)] { $x });
        take!(#[allow(unused)] #[first] name($x));
        take!($x;);
        take!($x, $x);
        take!(-$x);
        take!($x + $x);
        take!($x $x);
        take!($x::name);
        take!($x!());
        take!($x { a: 1 });
        take!($x | $x);
        take!($x..=$x);
        take!($x = $x);
        take!($x.name);
        take!($x());
        take!($x<u8>);
        take!(($x));
        take!([$x]);
        take!({ $x });
        take!(&$x);
        take!(if $x);
        take!(if $x && let $x = $x);
        take!(let _ = $x);
        take!(let $x = 1);
        take!(fn name() -> $x { 1 });
        take!(#[$x] struct Name;);
        take!($x fn name() {});
        take!(name = $x);
        take!($x name);
        take!(name $x);
        take!(name::<$x>);
        take!(<$x as Name>::name);
        take!(dyn $x);
        take!(return $x);
        take!(|$x| $x);
        take!(move || $x);
        take!($x: u8);
        take!($x: loop {});
        take!(pub(in $x));
        take!(unsafe $x);
        take!(const $x);
        take!($x?);
        take!($x as $x);
    };
}

macro_rules! block {
    ($x:block) => { forms!($x); };
}
macro_rules! expr {
    ($x:expr) => { forms!($x); };
}
macro_rules! expr_2021 {
    ($x:expr_2021) => { forms!($x); };
}
macro_rules! guard {
    ($x:guard) => { forms!($x); };
}
macro_rules! ident {
    ($x:ident) => { forms!($x); };
}
macro_rules! item {
    ($x:item) => { forms!($x); };
}
macro_rules! lifetime {
    ($x:lifetime) => { forms!($x); };
}
macro_rules! literal {
    ($x:literal) => { forms!($x); };
}
macro_rules! meta {
    ($x:meta) => { forms!($x); };
}
macro_rules! pat {
    ($x:pat) => { forms!($x); };
}
macro_rules! pat_param {
    ($x:pat_param) => { forms!($x); };
}
macro_rules! path {
    ($x:path) => { forms!($x); };
}
macro_rules! stmt {
    ($x:stmt) => { forms!($x); };
}
macro_rules! ty {
    ($x:ty) => { forms!($x); };
}
macro_rules! vis {
    ($x:vis) => { forms!($x); };
}

block!({});
block!({ 1 });
expr!(1);
expr!(-1);
expr!("a");
expr!(a);
expr!(a::b);
expr!(a + b);
expr!({ 1 });
expr!(a!());
expr!(#[a] b);
expr!(a = b);
expr!(if a { b } else { c });
expr_2021!(1);
expr_2021!(a.b());
guard!(if a);
guard!(if 1);
guard!(if let a = b);
ident!(a);
ident!(r#a);
ident!(fn);
ident!(r#fn);
item!(struct A;);
item!(fn a() {});
item!(pub fn a() {});
item!(#[a] fn a() { #![b] });
item!(a!(););
lifetime!('a);
lifetime!('static);
lifetime!('_);
literal!(1);
literal!(-1);
literal!("a");
literal!(r#"a"#);
literal!(true);
literal!('a');
literal!(1.0f32);
meta!(a);
meta!(a = 1);
meta!(a(b, c));
meta!(unsafe(a));
pat!(a);
pat!(1);
pat!(1 | 2);
pat!(A { .. });
pat!(ref a @ 1..=2);
pat_param!(a);
pat_param!(-1);
pat_param!(..);
path!(a);
path!(a::b);
path!(a<u8>);
path!(crate::a);
stmt!(1);
stmt!(let a = 1);
stmt!(struct A;);
stmt!(a!());
stmt!(a);
stmt!(#[a] let b = 1);
stmt!({ 1 });
ty!(a);
ty!(u8);
ty!(&u8);
ty!(a::b<u8>);
ty!([u8; 1]);
ty!(dyn A + B);
ty!(impl A);
ty!(!);
ty!(a!());
vis!(pub);
vis!(pub(crate));
vis!();

fn main() {}
