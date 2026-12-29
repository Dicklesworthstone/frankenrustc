//! Bodies for the comparison of types. Each one of the later ones was wrong or left out once, in a crate that ripgrep or
//! asupersync needs.

use std::any::Any;
use std::borrow::Cow;
use std::cell::RefCell;
use std::collections::HashMap;
use std::ffi::c_void;
use std::fmt::Debug;
use std::future::Future;
use std::panic::{RefUnwindSafe, UnwindSafe};
use std::pin::Pin;
use std::ptr::NonNull;
use std::sync::Arc;

pub fn fallback() -> usize {
    let x = 1;
    let y = 2.5;
    let _ = (x, y);
    std::mem::size_of_val(&x)
}

pub fn words(text: &str) -> HashMap<String, usize> {
    let mut all = HashMap::new();
    for word in text.split_whitespace() {
        *all.entry(word.to_owned()).or_insert(0) += 1;
    }
    all
}

pub fn chain(all: &[u32]) -> Vec<(usize, String)> {
    let mut out: Vec<_> = all.iter().enumerate().filter(|(_, n)| **n > 3).map(|(i, n)| (i, format!("{n}"))).collect();
    out.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
    out
}

pub fn question(path: &str) -> Result<u64, Box<dyn std::error::Error>> {
    let text = std::fs::read_to_string(path)?;
    let sum = text.lines().map(|line| line.trim().parse::<u64>()).sum::<Result<u64, _>>()?;
    Ok(sum)
}

pub fn object(flag: bool) -> Box<dyn Fn(i32) -> i32> {
    if flag { Box::new(|x| x + 1) } else { Box::new(move |x| x * 2) }
}

pub fn opaque(n: u8) -> impl Iterator<Item = char> {
    (0..n).map(|x| x as char).rev()
}

pub fn late() -> Vec<u16> {
    let mut all = Vec::new();
    let first = all.first().copied().unwrap_or_default();
    all.push(first);
    all
}

// Trait aliases, metadata of pointers and discriminants.

pub fn nothing<T>() -> (*const T, *mut u8) {
    (std::ptr::null(), std::ptr::null_mut())
}

pub fn metadata(all: &[u8], any: &dyn Any) -> usize {
    let (one, two) = (NonNull::from(all), NonNull::from(any));
    one.len() + std::mem::size_of_val(unsafe { two.as_ref() })
}

#[repr(i8)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Small {
    #[default]
    One = -1,
    Two = 1,
}

pub fn same(a: &Option<Small>, b: &Option<Small>) -> bool {
    std::mem::discriminant(a) == std::mem::discriminant(b) && a < b
}

// Types that contain a pattern type, such as `NonNull`, behind auto traits.

pub trait Search: Send + Sync + UnwindSafe + RefUnwindSafe {
    fn find(&self, text: &[u8]) -> Option<usize>;
}

pub struct Table {
    all: Vec<u32>,
    shared: Arc<[u8]>,
}

impl Search for Table {
    fn find(&self, text: &[u8]) -> Option<usize> {
        text.iter().position(|&byte| self.shared.contains(&byte) || self.all.contains(&byte.into()))
    }
}

pub fn searcher(bytes: &[u8]) -> Arc<dyn Search> {
    let table = Table { all: Vec::new(), shared: Arc::from(bytes) };
    Arc::new(table)
}

// Calls of values whose type is a parameter, and associated types that only a where clause or a bound explains.

pub fn trimmed<F: FnMut(char) -> bool>(text: &str, mut trim: F) -> &str {
    let rest = text.trim_start_matches(&mut trim);
    match rest.char_indices().rev().find(|&(_, c)| !trim(c)) {
        Some((at, c)) => &rest[..at + c.len_utf8()],
        None => "",
    }
}

pub fn choice<I>(all: I) -> Option<I::Item>
where
    I: IntoIterator,
    I::IntoIter: ExactSizeIterator,
{
    let mut all = all.into_iter();
    let len = all.len();
    if len == 0 {
        return None;
    }
    all.nth(len / 2)
}

pub fn wrapped<T, E, F>(value: Result<T, E>, make: F) -> Result<T, std::io::Error>
where
    E: Into<Box<dyn std::error::Error + Send + Sync>>,
    F: FnOnce(T) -> T,
{
    let value = value.map_err(|e| std::io::Error::new(std::io::ErrorKind::Other, e))?;
    Ok(make(value))
}

pub fn replaced<A, N>(mut text: &str, mut append: A, mut name: N, out: &mut Vec<u8>)
where
    A: FnMut(usize, &mut Vec<u8>),
    N: FnMut(&str) -> Option<usize>,
{
    while let Some(at) = text.find('$') {
        out.extend(&text.as_bytes()[..at]);
        text = &text[at + 1..];
        let Some(end) = text.find(' ').map(|end| end + 1) else { break };
        if let Some(n) = name(&text[..end - 1]) {
            append(n, out);
        }
        text = &text[end..];
    }
}

// Implementations that need each other, and traits with one for every size of a tuple.

pub fn name(name: Option<&str>, other: Cow<'_, str>) -> (Option<Arc<str>>, Arc<str>) {
    (name.map(Arc::from), Arc::from(other))
}

pub trait Pick<T> {
    fn pick(&self) -> T;
}

pub struct Any1;

macro_rules! picks {
    ($($t:ty)*) => { $(impl Pick<$t> for Any1 {
        fn pick(&self) -> $t { Default::default() }
    })* };
}
picks!(u8 u16 u32 u64 i8 i16 i32 i64 bool char);

macro_rules! tuples {
    ($(($($t:ident)*))*) => { $(impl<$($t),*> Pick<($($t,)*)> for Any1 where $(Any1: Pick<$t>),* {
        fn pick(&self) -> ($($t,)*) { ($(<Self as Pick<$t>>::pick(self),)*) }
    })* };
}
tuples!((A) (A B) (A B C) (A B C D) (A B C D E) (A B C D E F) (A B C D E F G) (A B C D E F G H));

impl<T, const N: usize> Pick<[T; N]> for Any1
where
    Any1: Pick<T>,
{
    fn pick(&self) -> [T; N] {
        std::array::from_fn(|_| self.pick())
    }
}

pub fn picked() -> u64 {
    let later = Any1.pick();
    let (a, [b, c]): (u8, [u16; 2]) = Any1.pick();
    let sum: u64 = later;
    sum + u64::from(a) + u64::from(b | c)
}

// Constants, casts, holes, ranges and operators.

pub struct Matrix<const N: usize>([[f32; N]; N]);

impl<const N: usize> std::ops::Mul<f32> for &Matrix<N> {
    type Output = Matrix<N>;
    fn mul(self, by: f32) -> Matrix<N> {
        Matrix(self.0.map(|row| row.map(|x| x * by)))
    }
}

pub fn constants(by: f32) -> usize {
    let two = Matrix::<{ 1 + 1 }>([[by; 2]; 2]);
    let cells = [const { RefCell::new(0u8) }; 3];
    (&two * 2.0).0.len() + cells.iter().filter(|cell| *cell.borrow() == 0).count()
}

unsafe extern "C" {
    fn give(data: *const c_void, len: usize) -> i32;
}

pub fn casts(fields: &[u8]) -> Vec<String> {
    fn field(n: usize) -> String {
        format!("field{n}")
    }
    unsafe { give(&[] as *const _, 0) };
    let functions = [field as fn(_) -> _];
    (0..=fields.len()).map(functions[0]).collect()
}

pub fn camel(name: &str) -> String {
    name[..1].to_ascii_lowercase() + &name[1..]
}

pub fn matched(n: u8, pair: &(u8, Option<String>)) -> &str {
    match (n, pair) {
        (0..=9, (_, Some(text))) if text.len() > 1 => text,
        (b'a'..b'z', &(first, _)) | (first, (_, None)) if first == n => "first",
        _ => "",
    }
}

// A type alias that uses its parameter twice, a struct named through an associated type, and `offset_of!`.

pub struct Seen<I, T, S> {
    from: I,
    all: HashMap<T, bool, S>,
}

impl<I: Iterator<Item = T>, T: std::hash::Hash + Eq, S: std::hash::BuildHasher> Seen<I, T, S> {
    fn new(from: I, with: S) -> Self {
        Seen { from, all: HashMap::with_hasher(with) }
    }

    pub fn repeats(self) -> usize {
        let Seen { from, mut all } = self;
        from.filter_map(|one| all.insert(one, true)).count()
    }
}

pub type Items<I, S = std::hash::RandomState> = Seen<I, <I as Iterator>::Item, S>;

pub fn seen<I, S>(all: I, with: S) -> Items<I, S>
where
    I: Iterator<Item: std::hash::Hash + Eq>,
    S: std::hash::BuildHasher,
{
    Items::new(all, with)
}

pub trait Flavor<B> {
    type Nonce;
    fn nonce(block: &[B]) -> Self::Nonce;
}

pub struct Nonce<B> {
    pub count: u32,
    pub first: Option<B>,
}

pub enum Small32 {}

impl<B: Copy> Flavor<B> for Small32 {
    type Nonce = Nonce<B>;
    fn nonce(block: &[B]) -> Self::Nonce {
        let count = 0;
        let made = Self::Nonce { count, first: block.first().copied() };
        let Self::Nonce { first: Some(_), .. } = made else { return made };
        Self::Nonce { count: 1, ..made }
    }
}

pub fn offset() -> usize {
    std::mem::offset_of!(Nonce<u8>, first) + std::mem::offset_of!((u8, u32), 1)
}

pub fn last_two(all: &[u8], [first, rest @ .., _]: [u16; 5]) -> Option<(u8, u16, [u16; 3])> {
    match all.last_chunk() {
        Some([a, b]) if a < b => Some((*a, first, rest)),
        _ => None,
    }
}

// The parameter of a trait that is `Self` unless something else is written.

pub struct Name<T>(Vec<T>);
pub struct NameRef<T>([T]);

impl<T> std::ops::Deref for Name<T> {
    type Target = NameRef<T>;
    fn deref(&self) -> &NameRef<T> {
        unsafe { &*(self.0.as_slice() as *const [T] as *const NameRef<T>) }
    }
}

impl<T: PartialEq> PartialEq for NameRef<T> {
    fn eq(&self, other: &NameRef<T>) -> bool {
        self.0 == other.0
    }
}

impl<T: PartialEq> PartialEq<Name<T>> for NameRef<T> {
    fn eq(&self, other: &Name<T>) -> bool {
        <NameRef<T> as PartialEq>::eq(self, other)
    }
}

// What is not known yet: the type of a function, an array, what a pointer points to, the parameters of a closure.

pub fn defaults(n: usize) -> (Vec<u8>, String) {
    let mut all = vec![<_>::default(); n];
    all.push(1u8);
    (all, <_>::default())
}

pub fn three(all: Vec<u32>) -> Result<u32, String> {
    let [a, b, c] = all.try_into().map_err(|_| String::new())?;
    Ok(a + b + c)
}

pub fn to_raw<'a, T>(of: Box<dyn Future<Output = T> + 'a>) -> *mut (dyn Future<Output = T> + 'a) {
    let mut this = std::mem::ManuallyDrop::new(of);
    unsafe { std::pin::Pin::new_unchecked(&mut **this).get_unchecked_mut() as *mut _ }
}

pub struct Whole;

impl AsRef<dyn Debug + Send> for Whole {
    fn as_ref(&self) -> &(dyn Debug + Send + 'static) {
        &1
    }
}

impl AsRef<dyn Debug> for Whole {
    fn as_ref(&self) -> &(dyn Debug + 'static) {
        &2
    }
}

pub fn borrowed(of: &Whole) -> &(dyn Debug + 'static) {
    of.as_ref()
}

pub struct Guard<T, D, F: FnMut(&D, &mut T)> {
    pub value: T,
    pub data: D,
    pub at_end: F,
}

pub fn guarded(len: &mut u32) -> u32 {
    let mut guard = Guard { value: len, data: 3usize, at_end: |&len, all| **all = len as u32 };
    (guard.at_end)(&guard.data, &mut guard.value);
    *guard.value
}

pub fn objects(name: &str) -> usize {
    let all = [(1, Some(&1 as &dyn Debug)), (2, Some(&name)), (3, None)];
    all.iter().filter(|one| one.1.is_some()).count()
}

unsafe fn quick(n: u32) -> u32 {
    n
}

unsafe fn quicker(n: u32) -> u32 {
    n + 1
}

fn slow(n: u32) -> u32 {
    n + 2
}

pub fn chosen(n: u32) -> u32 {
    let one = if n > 5 { quick } else { slow };
    let two = if n > 3 { slow } else { quicker };
    unsafe { one(n) + two(n) }
}

pub trait Radix {
    type Base: Copy;
}

pub trait Digits<'a, D: 'a>: Iterator<Item = D> {}
impl<'a, D: 'a, I: Iterator<Item = D>> Digits<'a, D> for I {}

pub trait Order {
    fn of<D>(all: &[D]) -> impl Digits<'_, &D>;
}

pub fn digits<R: Radix, O: Order>(all: &[R::Base]) -> impl Digits<'_, &R::Base> {
    O::of(all)
}

// Clauses without parameters, as derive macros write them.

pub trait Store {
    type Stored;
    fn stored(&self) -> Self::Stored;
}

impl Store for u32 {
    type Stored = [u8; 4];
    fn stored(&self) -> [u8; 4] {
        self.to_le_bytes()
    }
}

pub fn first_byte<T>(n: u32, other: &T) -> u8
where
    u32: Store,
    <u32 as Store>::Stored: PartialEq<T>,
{
    let all = n.stored();
    if all == *other { 0 } else { all[0] }
}

/// Three closures, two of them behind other types. How rustc borrows them for a call depends on what they capture.
pub fn called(text: String) -> usize {
    let shared = Arc::new(|n: usize| n + text.len());
    let mut sum = 0;
    let mut add = |n: usize| sum += n;
    let again = &mut add;
    again(shared(1));
    let last = move |n: usize| (n, shared);
    let (n, shared) = last(2);
    shared(n) + sum
}

// Futures.

pub async fn countdown(n: u32) -> u32 {
    if n == 0 { 0 } else { Box::pin(countdown(n - 1)).await + 1 }
}

pub async fn twice<F>(start: F) -> Result<u32, String>
where
    F: Future<Output = Result<u32, std::num::ParseIntError>>,
{
    let n = start.await.map_err(|e| e.to_string())?;
    Ok(n * 2)
}

pub fn boxed(text: String) -> Pin<Box<dyn Future<Output = usize> + Send>> {
    Box::pin(async move {
        let n = twice(async { text.parse() }).await.unwrap_or_default();
        n as usize + text.len()
    })
}

// What happens to values: whether something happens when they go away, whether they are copied, and whether they can exist.

pub union Bits {
    pub whole: u32,
    pub kept: std::mem::ManuallyDrop<String>,
}

pub enum Nothing {}

mod hidden {
    pub struct Locked {
        inside: super::Nothing,
    }

    pub fn opened(locked: Result<u8, Locked>) -> u8 {
        let Ok(value) = locked;
        value
    }
}

#[derive(Clone, Copy)]
pub struct Tagged<T, const N: usize>(pub [T; N], pub std::marker::PhantomData<String>);

pub struct Ends<'a>(pub &'a mut u32);

impl Drop for Ends<'_> {
    fn drop(&mut self) {
        *self.0 += 1;
    }
}

pub struct Around<T: Store>(pub T::Stored, pub Option<Box<Around<T>>>);

pub fn outside(locked: Result<u8, hidden::Locked>) -> u8 {
    match locked {
        Ok(value) => value,
        Err(_) => hidden::opened(Ok(1)),
    }
}

pub fn natures<T: Copy, U, S: Store<Stored: Copy>, const N: usize>(
    one: T,
    two: U,
    bits: Bits,
    mut count: u32,
) -> usize {
    let copied = [Tagged([one; 2], std::marker::PhantomData); 2];
    let none: [String; 0] = [];
    let some = Tagged([two], std::marker::PhantomData);
    let many: [Option<U>; N] = std::array::from_fn(|_| None);
    let shown = |n: u32| n + count;
    let twice = (shown, shown);
    let seen = twice.0(1) + twice.1(2);
    let mut counted = || count += 1;
    counted();
    let taken = move || some;
    let first = taken();
    let ends = (Ends(&mut count), 1_u8);
    let around: Option<Around<u32>> = None;
    let stored: Option<(S::Stored, S)> = None;
    let whole = unsafe { bits.whole };
    let never: Result<u8, Nothing> = Ok(1);
    let Ok(value) = never;
    drop((first, ends, around, stored));
    copied.len() + none.len() + many.len() + (whole + seen) as usize + usize::from(value)
}

/// A clause about a whole type says more than its parts do.
pub fn copied<T, U>(one: Tagged<T, 2>, two: Option<Tagged<U, 3>>) -> (Tagged<T, 2>, Option<Tagged<U, 3>>)
where
    Tagged<T, 2>: Copy,
{
    let both = (one, one);
    (both.0, two)
}

pub fn unnamed(text: String) -> (impl Fn() -> usize + Clone, impl Copy) {
    (move || text.len(), 1)
}

pub fn named() -> usize {
    let (length, one) = unnamed("text".into());
    let again = (length.clone(), one, one);
    again.0() + length()
}

/// Its definition knows that `F::Word` is `Copy`. For `Self::Elf` that is `Self::Word`, and nothing says so about it.
pub trait File {
    type Word: Copy;
}

pub struct Words<F: File> {
    pub at: F::Word,
}

pub trait Section {
    type Elf: File<Word = Self::Word>;
    type Word: Into<u64>;

    fn words(&self) -> Option<Words<Self::Elf>> {
        None
    }

    /// As the type of a whole value, its definition does not count.
    fn some_words(words: Words<Self::Elf>, pair: (Words<Self::Elf>, u8)) -> Option<Option<Words<Self::Elf>>> {
        let (first, _) = pair;
        let some = [Some(words), Some(first)];
        some.into_iter().next()
    }

    fn word(&self, word: Self::Word) -> u64 {
        let word = word;
        word.into()
    }
}

/// `Copy` is said about `This`. A clause that makes `Inner` the same type does not say it about `Inner`.
pub trait Itself {
    type This: ?Sized;
}

pub trait Outer {
    type Inner: Itself<This: Copy>;
}

pub fn passed<T: Outer>(one: T::Inner) -> T::Inner
where
    T::Inner: Itself<This = T::Inner>,
{
    let two = one;
    two
}

pub type Shared<T> = (std::cell::Cell<u8>, T);

pub fn frozen<T, U: Copy>(one: Shared<T>, two: &Shared<U>, many: [Option<std::cell::RefCell<U>>; 2]) -> usize {
    let marker = std::marker::PhantomData::<Shared<T>>;
    let pointer: *const Shared<T> = &one;
    let boxed = Box::new(std::sync::atomic::AtomicUsize::new(1));
    let read = || two.0.get();
    let all = (marker, pointer, boxed, read, two.1);
    many.len() + usize::from(all.3())
}
