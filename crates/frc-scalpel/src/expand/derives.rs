#![feature(derive_const, const_trait_impl, const_clone, const_cmp, const_default)]
#![allow(dead_code)]

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct Plain { a: u8, b: Unit, c: u8 }
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct Unit;
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct Braces {}
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct Parens();
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct Pair<'a: 'static, T: Iterator = std::vec::IntoIter<u8>, const N: usize = 3>(T::Item, &'a [u8; N], Option<T>) where T: Clone;
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(C, packed(2))]
struct Packed { a: u8, b: u32 }
#[derive(Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(packed)]
struct PackedOf<T>(T, (), u16) where T: Copy,;
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum Never {}
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum One { #[default] A }
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum OneBraces { A {} }
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum OneParens { A() }
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum OneField { A(u8) }
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum Few { #[default] A, B {}, C() }
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum Many { A, Bb = 7, Ccc, D, E }
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[allow(non_camel_case_types)]
enum Mixed<T> { A, B(u8, T), C { r#x: Vec<Vec<T>> }, D }
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum Far { A(u8), B, C, D(u8), E, F(u8) }
#[derive(Clone, Copy)]
union Either<T: Copy> { a: u8, b: T }
#[derive(Debug)]
struct Six { a: u8, b: u8, c: u8, d: u8, e: u8, f: [u8] }
#[derive(Clone)]
struct Wide<T: Trait<Y: Copy>> { #[cfg(nothing)] gone: u8, f: for<'b> fn(&'b <T as Trait>::X, Option<T::Y>), g: std::rc::Rc<dyn for<'c> Fn(&'c T::Y) -> [T::Y; 1]>, h: Vec<T::Y> }
trait Trait { type X; type Y; }
#[derive_const(Clone, Default, PartialEq)]
struct Constant<T>(T);
#[derive(PartialEq, PartialOrd)]
struct Floats { a: f32, b: [u8; 2], c: bool, d: &'static str, e: *const u8, f: (), g: char }
macro_rules! made { ($name:ident $field:ident $ty:ty) => {
    #[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
    struct $name { $field: $ty, other: $ty, cmp: [$ty; 2] }
} }
made!(Made state Option<u8>);
#[derive(Clone, Copy)]
#[derive(Debug, PartialEq, PartialOrd)]
struct Twice(u8, Inner<u8>);
#[derive(Clone, Copy, Debug, PartialEq, PartialOrd)]
struct Inner<T>(T);
fn main() {
    #[derive(Clone, Debug, PartialEq)]
    struct Local<T>(T);
    let _ = Local(1).clone() == Local(1);
}
