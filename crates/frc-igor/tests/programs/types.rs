//! Bodies for the comparison of types. Each one of the later ones was wrong or left out once, in a crate that ripgrep or
//! asupersync needs.

use std::any::Any;
use std::borrow::Cow;
use std::cell::RefCell;
use std::collections::HashMap;
use std::ffi::c_void;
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

// Futures.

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
