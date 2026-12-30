//! rustc's type checker rejects each function here for the reason above it, and Cortex must not accept any of them. The items
//! are right.
#![feature(extern_types)]
#![allow(unused, unreachable_code)]

use std::any::Any;
use std::fmt::{Debug, Display};
use std::ops::Deref;
use std::rc::Rc;

pub struct Copied<T: Copy>(pub T);
pub struct Tail(pub [u8]);
pub struct Both<T: ?Sized>(pub std::marker::PhantomData<T>, pub T);
pub struct Point {
    pub x: u8,
    pub y: u8,
}
pub enum Shape {
    Dot,
    Line(u8),
    Box { side: u8 },
}

mod inside {
    pub struct Hidden {
        pub seen: u8,
        unseen: u8,
    }
    pub trait Unnamed {
        fn unnamed(&self) {}
    }
    impl Unnamed for u8 {}
}
use inside::Hidden;

pub trait Upper<T> {}
pub trait Lower: Upper<u8> + Upper<u16> {}
pub trait Named {
    type Name: Copy;
    fn name(&self) -> Self::Name;
    fn make() -> Self
    where
        Self: Sized;
}
pub trait Same<T: ?Sized> {}
impl<T: ?Sized> Same<T> for T {}

unsafe extern "C" {
    type Unknown;
    fn print(format: *const u8, ...);
}

fn send<T: Send>(_: T) {}
fn same<T: Same<U> + ?Sized, U: ?Sized>() {}
fn debug<T: Debug>(_: T) {}
fn two(_: u8, _: u8) {}
fn text<'a>() -> &'a str {
    ""
}

// Casts. E0282, E0604, E0605, E0606 and E0607.
pub fn from_what(of: &str) -> u64 {
    of.parse().unwrap() as u64
}
pub fn to_what(of: u8) {
    let to = of as _;
}
pub fn letter(of: u32) -> char {
    of as char
}
pub fn whole(of: Point) -> u8 {
    of as u8
}
pub fn address(of: &u8) -> u32 {
    of as u32
}
pub fn longer(of: *const u8) -> *const [u8] {
    of as *const [u8]
}
pub fn other_table(of: *const dyn Any) -> *const dyn Debug {
    of as *const dyn Debug
}

// Coercions. E0308: what unsizes is only in the last field.
pub fn both(of: &Both<[u8; 2]>) -> &Both<[u8]> {
    of
}
// E0308: a reference that others may have.
pub fn exclusive(of: &u8) -> &mut u8 {
    of
}
// E0277: no table for something without a size.
pub fn table(of: &str) -> &dyn Display {
    of
}
// E0308: an auto trait out of nothing.
pub fn sent(of: Box<dyn Any>) -> Box<dyn Any + Send> {
    of
}
// E0308: a function that not everybody may call.
pub fn trusted(of: unsafe fn()) -> fn() {
    of
}
// E0308: the closure has captured something.
pub fn pointer(by: u8) -> fn(u8) -> u8 {
    move |of| of + by
}

// Sizes. E0277 for each.
pub fn local(of: &str) {
    let copy = *of;
}
pub fn constructor() -> fn(&'static [u8]) {
    let make: fn(_) -> Tail = Tail;
    |_| {}
}
pub fn unknown(of: &Unknown) -> usize {
    std::mem::size_of_val(of)
}

// What types ask for. E0277, also if the type is found out later.
pub fn written() {
    let none: Option<Copied<String>> = None;
}
pub fn named() {
    send(Vec::<Copied<String>>::new)
}
pub fn found_out() {
    let (ref first, second);
    first = "";
    second = 5;
}
pub fn repeated() -> [String; 2] {
    [String::new(); 2]
}
pub fn shared() {
    send(Rc::new(0))
}
pub fn debugged(of: Point) {
    debug(of)
}

// Trait objects. E0271 and E0277: what is given for the associated type does not fit the declaration of the trait.
pub fn nameless(of: &dyn Named<Name = String>) -> String {
    of.name()
}
// E0283: it may be the trait of the object, or the implementation for everything.
pub fn ambiguous() {
    same::<dyn Same<u32>, _>()
}
// E0308: which one of the two?
pub fn upper(of: &dyn Lower) -> &dyn Upper<u32> {
    of
}
// E0599: only for something with a size.
pub fn made() {
    <dyn Named<Name = u8>>::make();
}

// Calls. E0057, E0061, E0617, E0618, E0040.
pub fn closure() {
    let one = |_: u8| {};
    one(1, 2)
}
// This one is right. Cortex tries traits in vain here, and what it says about the next function must not name them.
pub fn unwrapped(of: Result<u8, u8>) -> u8 {
    of.unwrap()
}
pub fn missing() {
    two(1)
}
pub fn surplus() {
    "".len(1);
}
pub fn variadic() {
    unsafe { print(std::ptr::null(), 1u8) }
}
pub fn number() {
    1u8()
}
pub fn dropped(mut of: Vec<u8>) {
    Drop::drop(&mut of)
}

// Methods and paths. E0599, E0034 and E0689.
pub fn no_method() {
    ().nothing()
}
pub fn out_of_scope() {
    0u8.unnamed()
}
pub fn no_function() {
    u8::nothing()
}
pub fn several() {
    0u8.min(1).from(1u8)
}

// Fields. E0560, E0609, E0616, E0063, E0062, E0451 and E0610.
pub fn no_field(of: Point) -> u8 {
    of.z
}
pub fn unseen(of: Hidden) -> u8 {
    of.unseen
}
pub fn incomplete() -> Point {
    Point { x: 1 }
}
pub fn excess() -> Point {
    Point { x: 1, y: 2, z: 3 }
}
pub fn offset() -> usize {
    std::mem::offset_of!(Point, z)
}
pub fn offset_unseen() -> usize {
    std::mem::offset_of!(Hidden, unseen)
}
pub fn offset_open() -> usize {
    std::mem::offset_of!((_, u8), 0)
}

// Patterns. E0023, E0026, E0027, E0527, E0528, E0529, E0532, E0029, E0308 and E0600.
pub fn more_parts(of: Shape) {
    if let Shape::Line(one, two) = of {}
}
pub fn other_field(of: Point) {
    let Point { x, z, .. } = of;
}
pub fn less_fields(of: Point) {
    let Point { x } = of;
}
pub fn longer_array(of: [u8; 3]) {
    let [one, two] = of;
}
pub fn longer_still(of: [u8; 1]) {
    let [one, .., two] = of;
}
pub fn no_slice(of: u8) {
    let [one] = of;
}
pub fn no_range(of: &str) {
    if let "a".."b" = of {}
}
pub fn negative(of: u8) -> bool {
    matches!(of, -1)
}
pub fn other_letter(of: char) -> bool {
    matches!(of, 1)
}
pub fn assigned(of: &(u8, u8)) {
    let (mut one, mut two) = (&0, &0);
    (one, two) = of;
}
pub fn no_pointer(of: u8) {
    let &one = of;
}

// Operators. E0277, E0369, E0368, E0600, E0608, E0614, E0067 and E0070.
pub fn added(one: u8, two: u16) -> u8 {
    one + two
}
pub fn compared(one: u8, two: &u8) -> bool {
    one == two
}
pub fn joined(one: Point, two: Point) {
    one + two;
}
pub fn joined_in_place(mut one: Point, two: Point) {
    one += two;
}
pub fn negated(of: u32) -> u32 {
    -of
}
pub fn no_index(of: Point) {
    of[0];
}
pub fn small_index(of: &[u8], at: u8) -> u8 {
    of[at]
}
pub fn followed(of: u8) {
    *of;
}
pub fn no_place() {
    1 = 2;
}
pub fn no_place_either() {
    1 += 2;
}

// Values of branches and loops. E0308, E0317, E0069 and E0571.
pub fn other_value() -> u8 {
    ""
}
pub fn other_arm(of: bool) {
    let either = if of { 1u8 } else { "" };
}
pub fn no_else(of: bool) -> u8 {
    if of {
        1
    }
}
pub fn no_value() -> u8 {
    return;
}
pub fn left_twice() {
    let value = loop {
        if true {
            break;
        }
        break 1;
    };
}
pub fn unfinished() -> u8 {
    1;
}
pub fn no_error() -> u8 {
    Some(1)?
}

// Types that nobody tells. E0282 and E0283.
pub fn open() {
    let none = None;
}
pub fn open_method() {
    let all = Vec::new();
    all[0].len();
}
pub fn open_number() {
    "1".parse().unwrap();
}
