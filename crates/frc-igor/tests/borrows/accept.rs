//! rustc accepts all of this, and every loan has to end where rustc's does. See `../borrows.rs`.
#![feature(intrinsics)]
#![allow(dead_code, internal_features)]

use std::cell::Cell;
use std::collections::HashMap;
use std::mem::ManuallyDrop;

/// This has no body, and rustc crashes if it is asked for one. `core` has hundreds of these.
#[rustc_intrinsic]
pub fn black_box<T>(dummy: T) -> T;

pub fn longest<'a>(one: &'a str, two: &'a str) -> &'a str {
    if one.len() > two.len() { one } else { two }
}

pub fn two_phase(v: &mut Vec<usize>) {
    v.push(v.len());
    let n = v.len();
    v[n - 1] += 1;
}

pub fn later(v: &mut Vec<String>) -> usize {
    let first = &v[0];
    let len = first.len();
    v.push(String::new());
    len
}

/// Only Polonius accepts this: the loan is returned in one arm and does not matter in the other.
pub fn conditional(map: &mut HashMap<u32, String>, key: u32) -> &mut String {
    match map.get_mut(&key) {
        Some(found) => found,
        None => {
            map.insert(key, String::new());
            map.get_mut(&key).unwrap()
        }
    }
}

pub struct Node {
    next: Option<Box<Node>>,
    value: u32,
}

pub fn last(mut list: &mut Option<Box<Node>>) -> &mut Option<Box<Node>> {
    while let Some(node) = list {
        list = &mut node.next;
    }
    list
}

pub fn fields(pair: &mut (String, String)) -> usize {
    let (one, two) = (&mut pair.0, &mut pair.1);
    one.push('a');
    two.push('b');
    one.len() + two.len()
}

pub fn closures(words: &[String]) -> Vec<usize> {
    let mut count = 0;
    let mut add = |n: usize| count += n;
    add(1);
    add(2);
    let base = count;
    words.iter().map(|word| word.len() + base).filter(|n| *n > 1).collect()
}

pub fn nested_closures(items: &mut [Vec<u32>]) {
    items.iter_mut().for_each(|item| {
        let extra = item.len() as u32;
        item.iter_mut().for_each(|n| *n += extra);
    });
}

pub fn moves(flag: bool) -> String {
    let one = String::from("a");
    let two;
    if flag {
        two = one;
    } else {
        two = String::from("b");
        drop(one);
    }
    two
}

pub fn generic<'a, T: Clone + 'a, I: Iterator<Item = &'a T>>(items: I) -> Vec<T> {
    items.cloned().collect()
}

pub fn dynamic<'a>(name: &'a str) -> Box<dyn Fn() -> usize + 'a> {
    Box::new(move || name.len())
}

pub fn arrays() -> usize {
    let mut all = [String::new(), String::new(), String::new()];
    let [one, .., three] = &mut all;
    one.push('a');
    three.push('b');
    let [x, y, _] = all;
    x.len() + y.len()
}

pub fn guard(v: &mut Option<String>) -> usize {
    match v {
        Some(s) if s.is_empty() => {
            s.push('a');
            1
        }
        Some(s) => s.len(),
        None => {
            *v = Some(String::new());
            0
        }
    }
}

pub fn higher(f: for<'x> fn(&'x u8) -> &'x u8, x: &u8) -> u8 {
    let g: fn(&u8) -> &u8 = f;
    *g(x)
}

/// What takes a function for any one lifetime also takes a function for all of them.
pub fn nested_higher(f: for<'x> fn(fn(&'x u8))) -> fn(for<'x> fn(&'x u8)) {
    f
}

pub struct Loose<T>(std::marker::PhantomData<fn() -> T>);

impl<T> Clone for Loose<T> {
    fn clone(&self) -> Self {
        Loose(std::marker::PhantomData)
    }
}

impl<T: 'static> Copy for Loose<T> {}

pub fn copies_because_of_a_bound<T: 'static>(one: Loose<T>) -> [Loose<T>; 2] {
    [one, one]
}

pub trait Stretches {
    type Item<'a>: ?Sized;
}

pub struct Ends<'a, T: Stretches>(u8, T::Item<'a>);

fn takes<S>(_: S) {}

pub fn has_a_size_because_of_a_clause<'a, T: Stretches>(one: &T::Item<'a>, two: Box<Ends<'a, T>>)
where
    T::Item<'a>: Sized,
{
    let three = *two;
    takes(three);
}

pub trait Contains {
    type Part: ?Sized;
}

impl Contains for () {
    type Part = Whole<()>;
}

pub struct Whole<T: Contains>(T::Part);

/// No value of this type can exist, but only code generation finds that out.
pub fn has_itself_as_its_last_field() {
    let x: Whole<()>;
}

pub trait Publishes<'a> {
    type Output;
    type Kept;
}

pub struct Paper<'a>(&'a u8);

impl<'a> Publishes<'a> for Paper<'a> {
    type Output = u64;
    type Kept = &'a u8;
}

pub fn looks_up_with_one_lifetime<'a>(one: <Paper<'a> as Publishes<'a>>::Kept) -> &'a u8 {
    one
}

pub fn looks_up_with_both_bounds<'a: 'b, 'b: 'a>(one: <Paper<'a> as Publishes<'b>>::Kept) -> &'b u8 {
    one
}

pub trait Same {
    type Byte;
    type Itself;
}

impl<T> Same for T {
    type Byte = u8;
    type Itself = T;
}

pub struct Wrapped<T>(T);

/// `&'a &'b ()` exists only if `'b` outlives `'a`.
impl<'a, 'b> Wrapped<<&'a &'b () as Same>::Itself> {
    pub fn uses_what_the_impl_implies(one: &'b u8) -> &'a u8 {
        one
    }
}

/// In a signature, what is written counts as well as what it stands for.
pub fn uses_what_is_written<'a, 'b>(one: <&'a &'b () as Same>::Byte, two: &'b u8) -> &'a u8 {
    two
}

/// The other arguments say that both lifetimes are the same.
pub fn looks_up_what_is_implied<'a, 'b>(
    one: <Paper<'a> as Publishes<'b>>::Output,
    two: &'a &'b u8,
    three: &'b &'a u8,
) -> &'b u8 {
    three
}

/// All references have a size, whatever a clause says about one of them.
pub fn a_clause_that_says_nothing<'a>(one: &'a u8, two: &u8) -> u8
where
    &'a u8: Sized,
{
    let three = two;
    *three
}

/// One element is no copy.
pub fn repeats_once<T>() -> [Loose<T>; 1] {
    [Loose(std::marker::PhantomData); 1]
}

/// A constant can be repeated although nobody can copy a `String`.
pub fn repeats_a_constant() -> [String; 3] {
    const EMPTY: String = String::new();
    [EMPTY; 3]
}

pub fn copies_because_of_a_clause<'a, T: Lender>(one: T::Item<'a>) -> [T::Item<'a>; 2]
where
    T::Item<'a>: Copy,
{
    [one, one]
}

pub fn written<'a>(x: &'a u8) -> &'a u8 {
    let y: &'a u8 = x;
    std::convert::identity::<&'a u8>(y)
}

/// `Cell::new` stands here for some `Cell<_>`, and it is another one each time. Only the first has to live for ever.
pub fn written_twice() -> (&'static u8, u8) {
    let long = Cell::new(&1);
    let mut byte = 2;
    let short = Cell::new(&byte);
    short.get();
    byte += 1;
    (long.get(), byte)
}

pub union Either {
    one: ManuallyDrop<String>,
    two: ManuallyDrop<Vec<u8>>,
}

/// A union that was moved gets its value back with any of its fields.
pub fn union_again() {
    let mut u = Either { one: ManuallyDrop::new(String::new()) };
    let _one = unsafe { u.one };
    u.two = ManuallyDrop::new(Vec::new());
    let _two = unsafe { u.two };
}

pub trait Lender {
    type Item<'a>
    where
        Self: 'a;
    fn lend(&mut self) -> Self::Item<'_>;
}

/// The bound says that the items do not borrow anything, although their type mentions the loan.
pub fn items_borrow_nothing<T: Lender>(t: &mut T)
where
    for<'a> T::Item<'a>: 'static,
{
    let one = t.lend();
    let two = t.lend();
    drop((one, two));
}

pub struct Two<'a, 'b>(&'a u8, &'b u8);

impl<'a, 'b> Two<'a, 'b> {
    /// `Self` has the regions of the implementation. The value gets shorter ones when it is returned.
    pub fn shorter(&self) -> Two<'_, '_> {
        Self(self.0, self.1)
    }
}

pub struct Ordered<'a, 'b: 'a>(&'a u8, &'b u8);

/// The bound is about the value and not about the variable, whose first region is longer because of the other loan.
pub fn ordered(flag: bool) -> u8 {
    let (one, mut two, other) = (1, 2, 3);
    let mut pair = Ordered(&one, &two);
    if flag {
        pair = Ordered(&other, &two);
    }
    let first = pair.0;
    two = *first;
    two
}

pub struct Near<'a>(&'a u8);

pub trait Reads {
    type Read;
    fn read(self) -> Self::Read;
}

impl<'a> Reads for Near<'a> {
    type Read = &'a u8;
    fn read(self) -> &'a u8 {
        self.0
    }
}

/// The solver takes the clause and not the `impl`, so it finds that there is only one region that fits.
pub fn a_clause_wants_more<'a>(x: Near<'a>)
where
    Near<'a>: Reads,
{
    x.read();
}

/// That does not count here, where every region fits.
pub fn read_both<'a, 'b>(one: Near<'a>, two: Near<'b>) -> (&'a u8, &'b u8) {
    (one.read(), two.read())
}

/// Nobody proves this bound again. A closure would, see `reject.rs`.
pub fn a_bound_without_a_closure<'a>(one: &'a u8) -> &'a u8
where
    <Near<'a> as Reads>::Read: 'static,
{
    one
}

/// Without a type that has to be looked up, the bound itself says that `'a` is `'static`.
pub fn a_closure_below_a_bound<'a>(one: &'a u8)
where
    Near<'a>: 'static,
{
    let _two = || one;
}

/// Nothing but the closure asks about `T` here.
pub fn a_closure_below_a_bound_about_a_parameter<'a, T: 'a>(one: &'a u8) -> u8 {
    let two = || *one;
    two()
}

pub trait Lends {
    type Lent<'a>
    where
        Self: 'a;
}

impl<T> Lends for Loose<T> {
    type Lent<'a>
        = &'a T
    where
        T: 'a;
}

/// `T` outlives the lifetime of the argument, and what is written there says that this lifetime is `'static`.
pub fn a_closure_that_writes_static<T>() {
    let _one = |_two: <Loose<Loose<T>> as Lends>::Lent<'static>| ();
}

pub struct Between<'a, 'b, 'x>(std::cell::Cell<(&'a &'x u8, &'b &'x u8)>);

/// Two lifetimes that the function knows are shorter than `'x`, and the closure has to name both of them.
pub fn a_closure_that_knows_two_shorter_ones<'a, 'b>() {
    let _one = |two: Between<'a, 'b, '_>| takes(two);
}

#[derive(Clone, Copy)]
pub struct Exactly<'a>(*mut &'a ());

impl<'a> Exactly<'a> {
    fn is_shorter_than<'b: 'a>(self, _: Exactly<'b>) {}
}

pub struct Longer<'a, 'b: 'a>(Exactly<'a>, Exactly<'b>);

fn takes_a_closure<'b, 'c, 'd>(_: impl for<'a> FnOnce(Exactly<'a>, Longer<'a, 'b>, Longer<'a, 'c>, Exactly<'d>)) {}

/// `'d` has to outlive `'a`, and both `'b` and `'c` could stand for that. The closure needs `'d: 'b` anyway, so that is
/// what it demands. Nobody knows whether `'d` outlives `'c`.
pub fn a_closure_that_has_a_choice<'b, 'c, 'd: 'b>() {
    takes_a_closure::<'b, 'c, 'd>(|one, two, three, four| {
        one.is_shorter_than(two.1);
        one.is_shorter_than(three.1);
        two.1.is_shorter_than(four);
    });
}

pub trait Serves {
    type Input;
    type Output;
    type Error;
}

pub struct Chain<P>(P);

impl<P: Serves> Serves for Chain<P>
where
    P::Error: 'static,
{
    type Input = P::Input;
    type Output = P::Output;
    type Error = ();
}

impl<'a> Serves for &'a u8 {
    type Input = u8;
    type Output = u8;
    type Error = &'a u8;
}

pub struct Linked<P: Serves, N: Serves<Input = P::Output>>(P, N);

/// The result can exist because the bound of the `impl` is given.
pub fn returns_what_an_impl_allows<P: Serves, N: Serves<Input = P::Output>>() -> Linked<Chain<P>, N>
where
    P::Error: 'static,
{
    loop {}
}

pub fn takes_what_a_lifetime_allows<N: Serves<Input = u8>>(one: &Linked<Chain<&'static u8>, N>) {}

/// Without `Chain`, no `impl` with such a bound is needed.
pub fn returns_what_needs_no_bound<'a, N: Serves<Input = u8>>(one: &'a u8, two: N) -> Linked<&'a u8, N> {
    Linked(one, two)
}

pub struct Exact<'a>(&'a mut &'a u8);

/// The `None` has the type of the other arm, so the loan is alive there as well.
pub fn exact(flag: bool) -> bool {
    let mut byte = &1;
    let exact = Exact(&mut byte);
    let chosen = if flag { Some(exact) } else { None };
    chosen.is_some()
}
