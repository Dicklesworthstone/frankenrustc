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
    fn longer(x: &'b u8) -> &'a u8 {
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

/// The same for the rule that all references can be copied.
pub fn a_clause_about_copies<'a>(one: &'a u8, two: &u8) -> u8
where
    &'a u8: Copy,
{
    let three = two;
    *three
}

pub trait Family {
    type Item<'a>;
}

pub fn a_clause_about_copies_of_an_associated_type<'a, T: Family>(one: T::Item<'a>, two: T::Item<'_>)
where
    T::Item<'a>: Copy,
{
    let three = two;
    let four = two;
}

pub trait Stretches {
    type Item<'a>: ?Sized;
}

/// Its last field has a size only because of a clause.
pub struct Ends<'a, T: Stretches>(u8, T::Item<'a>);

pub fn a_clause_about_sizes<'a, T: Stretches>(one: Ends<'a, T>, two: Box<Ends<'_, T>>)
where
    T::Item<'a>: Sized,
{
    let three = *two;
}

fn takes<S>(_: S) {}

pub fn a_clause_about_the_size_of_an_argument<'a, 'b, T: Stretches>(one: &'a T::Item<'a>, two: Box<Ends<'b, T>>)
where
    T::Item<'a>: Sized,
{
    takes(*two);
}

pub struct Tail<'a, T: ?Sized>(&'a u8, T);

pub fn a_clause_about_the_size_of_a_structure<'a, T: ?Sized>(one: &Tail<'a, T>, two: Box<Tail<'_, T>>)
where
    Tail<'a, T>: Sized,
{
    let three = *two;
}

pub struct Odd<T>(std::marker::PhantomData<T>)
where
    for<'a> &'a T: 'static;

/// This type cannot exist, although there is neither a lifetime nor a parameter in it.
pub fn names_what_cannot_exist() -> usize {
    size_of::<Odd<u8>>()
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

/// The type of the argument can only be looked up if both lifetimes are the same, and nobody says that.
pub fn looks_up_an_argument<'a, 'b>(one: <Paper<'a> as Publishes<'b>>::Output) {}

pub fn looks_up_its_result<'a, 'b>() -> <Paper<'a> as Publishes<'b>>::Output {
    1
}

pub fn looks_up_a_reference<'a, 'b>(one: <Paper<'a> as Publishes<'b>>::Kept) {}

pub fn looks_up_with_half_of_a_bound<'a: 'b, 'b>(one: <Paper<'a> as Publishes<'b>>::Output) {}

pub fn uses_what_it_looked_up<'a, 'b>(one: <Paper<'a> as Publishes<'b>>::Output, two: &'a u8) -> &'b u8 {
    two
}

pub struct Wrapped<T>(T);

impl<'a, 'b> Wrapped<<Paper<'a> as Publishes<'b>>::Output> {
    pub fn looks_up_the_type_around_it(&self) {}
}

pub trait Same {
    type Byte;
    type Itself;
}

impl<T> Same for T {
    type Byte = u8;
    type Itself = T;
}

/// What is written here exists only if `'b` outlives `'a`. But only what it stands for counts, and that is a `u8`.
impl<'a, 'b> Wrapped<<&'a &'b () as Same>::Byte> {
    pub fn wants_what_the_impl_does_not_say(one: &'b u8) -> &'a u8 {
        one
    }
}

pub trait Lists<'a> {
    type Entry;
}

impl<'a> Lists<'a> for Near<'a> {
    type Entry = &'a u8;
}

/// The bound is given, but the closure proves it again. That needs `'a: 'static`, and from a type that has to be looked up
/// nobody concludes that.
pub fn a_closure_below_a_bound<'a>(one: &'a u8)
where
    <Near<'a> as Lists<'a>>::Entry: 'static,
{
    let two = || one;
}

/// It does not matter how deep the closure is.
pub fn a_closure_in_a_closure<'a>(one: &'a u8)
where
    <Near<'a> as Lists<'a>>::Entry: 'static,
{
    let two = || {
        let three = || one;
    };
}

#[derive(Clone, Copy)]
pub struct Exactly<'a>(*mut &'a ());

impl<'a> Exactly<'a> {
    fn is_shorter_than<'b: 'a>(self, _: Exactly<'b>) {}
}

pub struct Longer<'a, 'b: 'a>(Exactly<'a>, Exactly<'b>);

fn takes_a_closure<'b, 'c, 'd>(_: impl for<'a> FnOnce(Exactly<'a>, Longer<'a, 'b>, Longer<'a, 'c>, Exactly<'d>)) {}

/// `'d` has to outlive `'a`, and both `'b` and `'c` could stand for that. Nothing in the closure says which one, so it
/// demands both, and only one of them is given.
pub fn a_closure_without_a_choice<'b, 'c, 'd: 'b>() {
    takes_a_closure::<'b, 'c, 'd>(|one, two, three, four| {
        one.is_shorter_than(four);
    });
}

/// With this bound the solver does not look for an `impl`, so the type of the pointer is possible only if `'a` is
/// `'static`. It does not say so in the signature, but `[x; n]` asks.
pub fn repeats_what_has_to_be_possible<'a, 'b>(one: *const <Near<'static> as Lists<'b>>::Entry)
where
    Near<'a>: Lists<'b>,
{
    let two = [one; 2];
}

pub trait Gives {
    type Given<'a>
    where
        Self: 'a;
}

fn needs_what_is_given<T>(_: T)
where
    for<'a> T: Gives<Given<'a> = ()>,
{
}

/// The bound is there word for word. But the associated type may only be named where `T` outlives `'a`, for every `'a`.
pub fn passes_on_what_is_given<T>(one: T)
where
    for<'a> T: Gives<Given<'a> = ()>,
{
    needs_what_is_given(one)
}

pub struct Holds<T>(T)
where
    for<'a> T: Gives<Given<'a> = ()>;

pub fn holds_what_is_given<T>(one: T)
where
    for<'a> T: Gives<Given<'a> = ()>,
{
    let two = Holds(one);
}

pub struct Fixed<'a>(&'a u8);

impl Clone for Fixed<'_> {
    fn clone(&self) -> Self {
        Fixed(self.0)
    }
}

impl Copy for Fixed<'static> {}

pub fn copies_what_is_not_static<'a>(one: Fixed<'a>) -> [Fixed<'a>; 2] {
    [one, one]
}

/// The value is moved into the array, but the second element is a copy.
pub fn repeats_what_is_not_static(x: &u8) -> [Fixed<'_>; 2] {
    [Fixed(x); 2]
}

/// Nobody knows how many elements there are.
pub fn repeats_perhaps<const N: usize>(x: &u8) -> [Fixed<'_>; N] {
    [Fixed(x); N]
}

pub struct Loose<T>(std::marker::PhantomData<fn() -> T>);

impl<T> Clone for Loose<T> {
    fn clone(&self) -> Self {
        Loose(std::marker::PhantomData)
    }
}

impl<T: 'static> Copy for Loose<T> {}

/// There is no lifetime in this type, but copying it needs one of the parameter.
pub fn copies_without_a_bound<T>(one: Loose<T>) -> [Loose<T>; 2] {
    [one, one]
}

pub fn copies_inside_of_a_tuple<T>(one: (Loose<T>, u8)) -> [(Loose<T>, u8); 2] {
    [one, one]
}

pub fn repeats_without_a_bound<T>() -> [Loose<T>; 3] {
    [Loose(std::marker::PhantomData); 3]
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

pub struct Linked<P: Serves, N: Serves<Input = P::Output>>(P, N);

/// Whether the result can exist depends on what `Chain<P>` puts out, and only the `impl` says that. Its bound is not given.
pub fn returns_what_an_impl_has_to_allow<P: Serves, N: Serves<Input = P::Output>>() -> Linked<Chain<P>, N> {
    loop {}
}

pub fn takes_what_an_impl_has_to_allow<P: Serves, N: Serves<Input = P::Output>>(one: &Linked<Chain<P>, N>) {}

impl<'a> Serves for &'a u8 {
    type Input = u8;
    type Output = u8;
    type Error = &'a u8;
}

/// The same with a lifetime in the place of the parameter.
pub fn returns_what_a_lifetime_has_to_allow<'a, N: Serves<Input = u8>>(one: &'a u8) -> Linked<Chain<&'a u8>, N> {
    loop {}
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
