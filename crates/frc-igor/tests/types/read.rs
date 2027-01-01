//! Every form of an expression, a pattern and a statement that Cortex reads off Scalpel's trees. The bodies in `apart` are
//! those that it leaves to rustc.

#![allow(internal_features, unused, clippy::all)]
#![feature(closure_lifetime_binder, decl_macro, gen_blocks, pattern_types, rustc_attrs, try_blocks)]

use std::collections::HashMap;
use std::fmt::{self, Write as _};
use std::future::Future;
use std::mem::offset_of;

pub const LENGTH: usize = 2 + 1;
pub static NAMES: [&str; LENGTH] = ["a", "b", r#"c"#];
static mut COUNT: u32 = 0;

#[derive(Default)]
pub struct Point {
    pub x: i32,
    pub y: i32,
}

pub struct Pair<T>(pub T, pub T);

pub struct Nothing;

#[repr(u8)]
pub enum Shape {
    Dot = 1,
    Line(f32) = { 2 } + 1,
    Box { wide: u8, high: u8 },
}

pub trait Area {
    const SCALE: u32 = 1 << 3;
    const TABLE: [u8; { 2 * 2 }];
    fn area(&self) -> u32;
    fn scaled(&self) -> u32 {
        self.area() * Self::SCALE
    }
}

impl Area for Point {
    const TABLE: [u8; 4] = [7; 4];
    fn area(&self) -> u32 {
        (self.x * self.y) as u32 + Self::TABLE[0] as u32
    }
}

impl<T: Copy> Pair<T> {
    pub const ONE: usize = 1;
    pub fn new(one: T) -> Self {
        Self(one, one)
    }
    pub fn swap(self: Box<Self>) -> Pair<T> {
        let Self(a, b) = *self;
        Pair(b, a)
    }
}

pub fn literals() -> (u8, i64, f32, f64, char, bool, &'static str, &'static [u8; 2], &'static std::ffi::CStr, u8) {
    (1, -2i64, 3.0f32, 4e2, '\n', true, "text\
        over two lines", b"ab", c"c", b'x')
}

pub fn operators(a: u32, b: u32, c: bool) -> bool {
    let mut sum = a + b * 2 - 3 / 1 % 5;
    sum += 1;
    sum <<= 2;
    sum |= a ^ b & !a;
    sum == a && c || !c && a != b || a < b
}

pub fn references(list: &mut Vec<u8>) -> *const u8 {
    let first = &mut list[0];
    *first = 3;
    let raw = &raw const list[1];
    let other = &raw mut list[2];
    unsafe {
        *other = *raw;
        COUNT += 1;
    }
    raw
}

pub fn ranges(list: &[u8], a: usize) -> usize {
    let all = [&list[..], &list[a..], &list[..a], &list[a..2], &list[..=a], &list[1..=a]];
    all.len()
}

pub fn structs(x: i32) -> (Point, Shape, Nothing) {
    let y = 2;
    let one = Point { x, y };
    let two = Point { x: 1, ..one };
    let three = Point { y: 3, ..Default::default() };
    (Point { x: two.x, y: three.y }, Shape::Box { wide: 1, high: 2 }, Nothing)
}

pub fn patterns(shape: &Shape, list: &[u8], pair: (Option<u8>, i32)) -> u8 {
    match shape {
        Shape::Dot => 0,
        Shape::Line(length) if *length > 1.0 => 1,
        Shape::Line(..) => 2,
        Shape::Box { wide, high: 3 } => *wide,
        Shape::Box { wide: w @ 1..=9, .. } | Shape::Box { high: w, .. } => match (list, pair) {
            | ([], _) => 0,
            ([first], (None, -1)) => *first,
            ([first, .., last], (Some(LENGTH_OF_ALL), _)) => first + last,
            ([_, rest @ ..], (Some(ref one @ (4 | 5)), ..)) => *one + rest.len() as u8,
            (_, (_, i32::MIN..0)) => 1,
            (_, (_, (0..))) => *w,
            _ => 9,
        },
    }
}

const LENGTH_OF_ALL: u8 = 7;

pub fn boxes(&(ref a, mut b): &(String, u8), [c, d]: [u8; 2], Point { x, .. }: Point) -> usize {
    b += c + d;
    a.len() + b as usize + x as usize
}

pub fn conditions(a: Option<u8>, b: Result<u8, ()>) -> u8 {
    if let Some(a) = a
        && a > 1
        && let Ok(b) = b
    {
        a + b
    } else if a.is_none() {
        0
    } else {
        let Ok(b) = b else { return 1 };
        b
    }
}

pub fn loops(list: &[u8]) -> u32 {
    let mut sum = 0;
    for (at, one) in list.iter().enumerate() {
        if at == 2 {
            continue;
        }
        sum += u32::from(*one);
    }
    let mut rest = list;
    while let [first, others @ ..] = rest {
        rest = others;
    }
    while sum > 10 {
        sum -= 1;
    }
    let found = 'outer: loop {
        loop {
            sum += 1;
            if sum > 20 {
                break 'outer sum;
            }
            break;
        }
    };
    'block: {
        if found == 3 {
            break 'block 4;
        }
        found
    }
}

pub fn closures(mut count: u32) -> impl Fn(u32) -> u32 {
    let mut add = |by| count += by;
    add(1);
    add(2);
    let typed = |a: u32, (b, c): (u32, u32)| -> u32 { a + b + c };
    let all = for<'a> |text: &'a str| -> &'a str { text };
    let length = all("abc").len() as u32;
    move |x| typed(x, (count, length))
}

pub fn questions(text: &str) -> Result<u32, Box<dyn std::error::Error>> {
    let first: u32 = text.parse()?;
    let none = (|| {
        let c = text.chars().next()?;
        Some(c)
    })();
    let tried: Option<u8> = try { text.bytes().next()? };
    Ok(first + none.map_or(0, |c| c as u32) + u32::from(tried.unwrap_or_default()))
}

pub async fn waits(one: impl Future<Output = u8>, (a, b): (u8, u8)) -> u8 {
    let other = async { a + b };
    let moved = async move { b };
    one.await + other.await + moved.await
}

pub fn constants<const N: usize>() -> usize {
    let list = [0u8; N];
    let other = [[1; 2]; { 1 + 1 }];
    let inline = const { N + 1 };
    let nothing = [const { None::<String> }; 3];
    list.len() + other.len() + inline + nothing.len() + offset_of!(Point, y)
}

pub fn assigned(mut a: u8, mut b: u8, mut point: Point) -> u8 {
    (a, b) = (b, a);
    [a, _] = [1, 2];
    (_, .., b) = (1, 2, 3);
    Point { x: point.y, y: _ } = Point { x: 1, y: 2 };
    Pair(a, b) = Pair(3, 4);
    (a, _) = (5, { b });
    _ = point.x;
    a + b
}

pub fn formats(f: &mut fmt::Formatter<'_>, name: &str, width: usize) -> fmt::Result {
    let text = format!("{name}: {:>width$} {0:?} {:#x} {{}} {3:.*}", 1, 255, 3, 1.5f32);
    let inside = format!("{} {}", format_args!("a{}b", 1), concat!("c", 2, 'd'));
    println!("{}", "a literal");
    eprintln!();
    write!(f, "{text}{inside:?}")?;
    f.write_str(stringify!(a + b))?;
    writeln!(f, "{}", line!())
}

pub fn checks(a: u32, map: &HashMap<u32, String>) -> String {
    assert!(a > 1, "{a} is too small");
    assert_eq!(a, 2);
    debug_assert_ne!(a, 3, "not {}", 3);
    if matches!(a, 1 | 2 if a > 0) {
        let list = vec![1u8, 2];
        let all = vec![0u8; 3];
        return map[&a].clone();
    }
    match a {
        4 => unreachable!(),
        5 => panic!("five: {}", a),
        _ => todo!(),
    }
}

macro_rules! twice {
    ($value:expr, $name:ident) => {{
        let x = $value;
        let $name = x + 1;
        x + $name
    }};
}

macro_rules! statements {
    ($($name:ident = $value:expr;)*) => { $(let $name = $value;)* };
}

pub fn macros(x: u32) -> u32 {
    statements! { a = 1; b = a + x; }
    let y = twice!(x + b, z);
    twice! { y, x }
}

pub fn attributes(level: u8) -> &'static str {
    #[allow(unused)]
    let x = 1;
    #[cfg(any())]
    let x = "nothing";
    #[allow(unused)]
    drop(x);
    #[allow(unreachable_code)]
    return match level {
        #[cfg(any())]
        1 => "never",
        #[cfg(all())]
        0 => "a",
        _ => "b",
    };
}

pub fn inside(x: u8) -> u8 {
    use std::cmp::max as most;
    const ONE: u8 = 1;
    struct Local {
        a: u8,
    }
    impl Local {
        fn get(&self) -> u8 {
            self.a
        }
    }
    fn free<T>(one: T) -> T {
        one
    }
    ;
    most(free::<u8>(x), Local { a: ONE }.get())
}

pub fn methods(text: &str) -> usize {
    let words = text.split(' ').map(str::len).collect::<Vec<usize>>();
    let made: fn(u8) -> Option<u8> = Some;
    let other = <str as ToOwned>::to_owned(text);
    let size = <[u8]>::len(&[1, 2]);
    words.iter().copied().sum::<usize>() + Vec::<u8>::with_capacity(3).len() + Pair::<u8>::ONE
}

pub fn casts(a: u8) -> usize {
    let address = &a as *const u8 as usize;
    a as char as u32 as usize + (a as i8 as f32) as usize + address
}

pub trait Named {
    type Kind;
    type Other: Default;
    fn kind(number: u8) -> Self::Kind;
}

pub enum Kind {
    Small,
    Large(u8),
    Wide { by: u8 },
}

/// These names are found only once it is known what the associated types are.
impl Named for Nothing {
    type Kind = Kind;
    type Other = Point;
    fn kind(number: u8) -> Self::Kind {
        let Self::Other { x, .. } = Self::Other { x: 1, y: 2 };
        match Self::Kind::Small {
            Self::Kind::Wide { by } => Self::Kind::Wide { by },
            Self::Kind::Small if x == 2 => <Self as Named>::Kind::Small,
            _ => Self::Kind::Large(number),
        }
    }
}

pub fn other<T: Named>() -> T::Other {
    <T::Other>::default()
}

pub fn never(a: bool) -> ! {
    if a { std::process::exit(1) } else { loop {} }
}

/// # Safety
///
/// Nothing can go wrong.
pub unsafe fn dangerous(a: *const u8) -> u8 {
    unsafe { *a }
}

#[rustc_builtin_macro]
macro rustdoc_skip_body($item:item) {}

/// Its body gets into one more block.
#[rustdoc_skip_body]
pub fn skipped(a: u8) -> u8 {
    a
}

pub mod apart {
    pub fn generated() -> impl Iterator<Item = u8> {
        gen {
            yield 1;
        }
    }

    pub fn later() -> impl AsyncFn(u8) -> u8 {
        async |x| x
    }

    #[derive(Clone)]
    pub struct Derived(pub u8);

    /// The type behind `impl` has the lifetime in it, although nothing says so.
    pub fn hidden<'a>() -> impl Copy {
        1_u8
    }

    /// rustc may make calls of the constants.
    pub type Ranged = std::pat::pattern_type!(u8 is 1..=9);
}

pub struct Row<const N: usize>(pub [u8; N]);

/// An argument that is a name can be a constant.
pub fn row() -> Row<LENGTH> {
    Row([1; 3])
}

/// Here some arguments have to be constants.
#[cfg(target_arch = "x86_64")]
pub mod inputs {
    use std::arch::x86_64::{__m128i, _mm_slli_si128, _mm_shuffle_epi32, _mm_srli_epi32};

    const LANES: i32 = 0b01_00_11_10;

    pub fn other_half(all: __m128i) -> __m128i {
        unsafe { _mm_shuffle_epi32(all, LANES) }
    }

    pub fn moved<const N: i32>(all: __m128i) -> [__m128i; 2] {
        unsafe { [_mm_slli_si128(all, 4 + 1), _mm_srli_epi32(all, N)] }
    }
}

#[cfg(target_arch = "aarch64")]
pub mod inputs {
    use std::arch::aarch64::{int32x4_t, vextq_s32, vshlq_n_s32};

    const LANES: i32 = 2;

    pub fn other_half(all: int32x4_t) -> int32x4_t {
        unsafe { vextq_s32(all, all, LANES) }
    }

    pub fn moved<const N: i32>(all: int32x4_t) -> [int32x4_t; 2] {
        unsafe { [vshlq_n_s32(all, 4 + 1), vshlq_n_s32(all, N)] }
    }
}
