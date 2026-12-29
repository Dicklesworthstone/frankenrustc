//! Each function has one fault that rustc finds, and Custody has to find it as well. See `../borrows.rs`.
#![allow(dead_code, unreachable_code, unused_variables)]

pub fn use_after_move() -> usize {
    let s = String::new();
    drop(s);
    s.len()
}

pub fn move_in_loop(s: String) {
    for _ in 0..2 {
        drop(s);
    }
}

pub fn no_value() -> u32 {
    let x: u32;
    x
}

pub fn a_part_is_gone(pair: (String, String)) -> (String, String) {
    drop(pair.0);
    pair
}

pub fn closure_moves_out(s: String) {
    let f = || drop(s);
    f();
    f();
}

pub fn push_while_borrowed(v: &mut Vec<String>) -> usize {
    let first = &v[0];
    v.push(String::new());
    first.len()
}

pub fn dangling<'a>() -> &'a String {
    let s = String::new();
    &s
}

pub fn assign_borrowed() -> u32 {
    let mut x = 1;
    let y = &x;
    x = 2;
    *y
}

pub fn closure_conflict() -> u32 {
    let mut n = 0;
    let mut add = || n += 1;
    n += 1;
    add();
    n
}

/// Like `conditional` in the other file, but here the loan matters in both arms.
pub fn used_in_both_arms(map: &mut std::collections::HashMap<u32, String>, key: u32) -> usize {
    let found = map.get_mut(&key);
    if key == 0 {
        map.clear();
    }
    found.map_or(0, |found| found.len())
}

pub fn drop_order() {
    struct Holder<'a>(&'a String);
    impl Drop for Holder<'_> {
        fn drop(&mut self) {}
    }
    let holder;
    let s = String::new();
    holder = Holder(&s);
}

const TAKES_STATIC: fn(&'static u8) = |_| {};

pub fn constant_wants_static() {
    let x = 1;
    TAKES_STATIC(&x);
}

pub fn too_short<'a, 'b>(one: &'a str, two: &'b str) -> &'a str {
    if one.is_empty() { two } else { one }
}

pub fn cannot_be_written<'a, 'b>(x: &mut &'a str, y: &'b str) {
    *x = y;
}

pub fn written_static(x: &u8) {
    let y: &'static u8 = x;
}

/// A written type counts even if the program never gets there.
pub fn written_and_never_reached<'a>(x: &'a u8) {
    fn wants<T: 'static>() {}
    return;
    wants::<&'a u8>();
}

/// The same if it belongs to no variable and no value.
pub fn written_for_nothing<'a>(x: &'a u8) {
    let _: &'static &'a u8;
}

pub fn closure_with_written_type<'a>(x: &u8) {
    let take = |y: &'a u8| {};
    take(x);
}

/// Pointers can be compared only if there is a type that both can become.
pub fn compare<'a, 'b>(one: *mut &'a u8, two: *mut &'b u8) -> bool {
    one == two
}

pub struct Outer<'a, 'b: 'a>(&'a &'b ());

impl<'a, 'b> Outer<'a, 'b> {
    pub fn longer(x: &'b u8) -> &'a u8 {
        x
    }
}

/// `Outer` exists only if the second region outlives the first one.
pub fn wants_what_a_type_implies<'a, 'b>(x: &'b u8) -> &'a u8 {
    Outer::longer(x)
}

pub fn generic_too_short<'a, T>(t: T) -> Box<dyn FnOnce() -> T + 'a> {
    Box::new(move || t)
}

pub trait Reaches<'x> {}
impl<'x, 'a: 'x> Reaches<'x> for &'a i32 {}

fn wants_all<'x, T>(_: &'x T)
where
    for<'a> &'a T: Reaches<'x>,
{
}

/// The bound is about every region, and the implementation only about those that outlive `'x`.
pub fn behind_a_for(x: &i32) {
    wants_all(x);
}

pub struct Near<'a>(&'a u8);
pub trait Reads {}
impl Reads for Near<'_> {}

fn reads(_: impl Reads) {}

/// Here the `impl` counts, which wants nothing from the regions. What was found out for this must not be used below.
fn read_both(one: Near<'_>, two: Near<'_>) {
    reads(one);
    reads(two);
}

/// The solver takes the clause and not the `impl`, so both have to be of one region.
pub fn a_clause_wants_more<'a>(one: Near<'a>, two: Near<'_>)
where
    Near<'a>: Reads,
{
    reads(one);
    reads(two);
}

pub fn not_mut() {
    let v = Vec::<u8>::new();
    v.push(1);
}

pub fn assign_twice() -> u32 {
    let x;
    x = 1;
    x = 2;
    x
}

pub fn closure_is_not_mut() {
    let mut n = 0;
    let f = || n += 1;
    f();
}

pub fn move_out_of_reference(s: &String) -> String {
    *s
}

pub struct NoCopy;

/// This constant gets a body of its own, and the fault is in there.
pub fn move_in_a_constant() -> &'static NoCopy {
    &([NoCopy][0],).0
}
