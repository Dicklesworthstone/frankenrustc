//! What macros can do besides taking fragments. There is no error in here.

#![feature(decl_macro, macro_metavar_expr, macro_metavar_expr_concat)]
#![allow(unused)]

use std::collections::HashMap;

macro_rules! end {
    ($($all:tt)*) => {};
}

// Repetitions in repetitions, with and without separators, and one that takes nothing.
macro_rules! table {
    ($($name:ident: [$($value:expr),* $(,)?] $(as $ty:ty)?);* $(;)?) => {
        $(
            #[allow(non_upper_case_globals)]
            const $name: &[(&str, i64)] = &[$((stringify!($name), $value)),*];
            $(const _: $ty = 0;)?
        )*
        const NAMES: &[&str] = &[$(stringify!($name $($value)-*)),*];
    };
}
table! { one: [1, 2,]; two: []; three: [3] as u8; }

// The first rule that fits is taken, and a token can belong to several rules at first.
#[macro_export]
macro_rules! first {
    () => { 0 };
    (a) => { 1 };
    (a b) => { 2 };
    ($x:ident) => { 3 };
    ($x:ident $y:tt) => { 4 };
    (-$x:literal) => { 5 };
    ($x:literal) => { 6 };
    ($($x:tt)*) => { 7 };
}

// Signs that are cut in two.
macro_rules! parts {
    (Vec<$x:ty>) => { end!([$x]) };
    (Vec<$x:ty> = $y:expr) => { end!([$x] $y) };
    (<$x:ty as $y:path>::$z:ident) => { end!($x, $y, $z) };
}

// Macros that write macros, with names from inside and outside.
macro_rules! writer {
    ($name:ident, $inner:ident, $($part:ident)*) => {
        macro_rules! $name {
            $(($part) => { stringify!($part) };)*
            ($$x:expr) => { { let $inner = 1; let hidden = $$x; $$x + $inner + hidden } };
            ($$($$y:ident)? ; $$($$z:tt)*) => { $crate::first!($$($$z)*) };
        }
    };
}
writer!(written, visible, alpha beta);

// A `macro` hides all of its names, also in a `macro_rules!` that it calls.
macro hidden($x:ident, $value:expr) {{
    let $x = $value;
    let other = 5;
    macro_rules! inner {
        ($y:ident $z:ident) => { $y + $z + $y };
    }
    inner!($x other)
}}
macro several {
    ($x:ident) => { stringify!($x) },
    ($x:ident, $($rest:tt)*) => { several!($($rest)*) },
}

macro_rules! numbers {
    ($($x:ident [$($y:expr),*]),*) => {
        [$((${index()}, ${len()}, ${count($y)}, [$((${index()}, ${index(1)}, ${len(1)}, $y)),*].len())),*]
    };
}
macro_rules! joined {
    ($x:ident $y:ident $z:literal) => {
        fn ${concat($x, _, $y)}() -> &'static str { $z }
        const ${concat(UPPER_, $x)}: &str = $z;
    };
}
joined!(left right "text");

macro_rules! documented {
    ($(#[$meta:meta])* $name:ident { $($(#[doc = $text:literal])* $field:ident: $ty:ty,)* }) => {
        $(#[$meta])*
        #[derive(Debug, Default)]
        struct $name { $($(#[doc = $text])* $field: $ty,)* }
    };
}
documented! {
    /// A "text" with r#"quotes"#
    #[must_use]
    /** and a block */
    Documented {
        /// First
        ///
        /// second
        a: u8,
        b: Vec<Vec<HashMap<u8, Vec<u8>>>>,
    }
}

// Lifetimes, labels, raw names and signs that touch each other.
macro_rules! names {
    ($l:lifetime $r:ident $($t:tt)*) => {
        fn $r<$l>(x: &$l u8) -> &$l u8 { '_a: loop { break '_a; } $($t)* x }
    };
}
names!('a r#fn let mut r#type = 1 + 2; let _ = r#type <<= 1 >> 2;);

macro_rules! closing {
    ($($x:tt)*) => { $($x)*; };
}

// What stands for `$x` is one thing, whatever is around it.
macro_rules! twice {
    ($x:expr) => { $x * 2 };
}

// Calls at all other places where one can stand. A `$x:vis` can be empty.
macro_rules! pair {
    ($x:ty) => { ($x, $x) };
}
macro_rules! either {
    ($x:pat, $y:pat) => { $x | $y };
}
macro_rules! method {
    ($how:vis $name:ident) => { $how fn $name(&self) -> u8 { 1 } };
}
macro_rules! foreign {
    ($name:ident) => { safe fn $name(x: i32) -> i32; };
}
struct Holder;
impl Holder {
    method!(pub one);
    method!(two);
}
trait Three {
    method!(three);
}
impl Three for Holder {
    method!(three);
}
unsafe extern "C" {
    foreign!(abs);
}

fn main() {
    let firsts = [first!(), first!(a), first!(a b), first!(b), first!(b c), first!(-1), first!(1), first!(+ +)];
    assert_eq!(firsts, [0, 1, 2, 3, 4, 5, 6, 7]);
    parts!(Vec<Vec<u8>>);
    parts!(Vec<Vec<Vec<u8>>>);
    parts!(Vec<u8> = 1);
    parts!(Vec<Vec<u8>> = 1 + 1);
    parts!(<Vec<u8> as Iterator<Item = Vec<u8>>>::next);
    let visible = 10;
    assert_eq!(written!(visible), 21);
    assert_eq!(written!(beta), "beta");
    assert_eq!(written!(; a b), 2);
    let x = 1;
    assert_eq!(hidden!(x, x + 1), 9);
    assert_eq!(several!(a, b, c), "c");
    assert_eq!(numbers!(a [1, 2], b [4], c [3])[0], (0, 3, 2, 2));
    assert_eq!((left_right(), UPPER_left), ("text", "text"));
    assert_eq!((one.len(), two.len(), three[0].1), (2, 0, 3));
    let both: pair!(u8) = (1, 2);
    let is_one = match both.0 {
        either!(1, 3) => true,
        _ => false,
    };
    assert_eq!((twice!(1 + 1), is_one, abs(-4)), (4, true, 4));
    assert_eq!(Holder.one() + Holder.two() + Holder.three(), 3);
    println!("{x:?} {} {visible}", vec![1; 3].len());
    closing!(let y = matches!(x, 1 | 2 if x > 0));
    if !y || (x..=2) != (1..=2) {
        unreachable!("{y}");
    }
}
