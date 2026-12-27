//! Uses every construct of MIR that source code can bring about, for the round trip through an export.
//!
//! `tests/agree.rs` fails if a construct of the format is neither here nor on its list of exceptions.
#![no_std]
#![feature(
    core_intrinsics,
    coroutine_trait,
    coroutines,
    explicit_tail_calls,
    fn_traits,
    reborrow,
    stmt_expr_attributes,
    thread_local,
    unboxed_closures,
    unsafe_binders
)]
#![allow(internal_features, incomplete_features, clippy::all, unused, unnecessary_transmutes)]

extern crate alloc;

use alloc::boxed::Box;
use core::arch::{asm, naked_asm};
use core::future::Future;
use core::intrinsics;
use core::marker::{CoerceShared, Reborrow};
use core::ops::Coroutine;
use core::pin::Pin;
use core::unsafe_binder::{unwrap_binder, wrap_binder};

#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    loop {}
}

pub enum Shape {
    Dot,
    Line(u32),
    Rect { wide: u8, high: u8 },
}

#[repr(C)]
pub union Bits {
    int: u32,
    float: f32,
}

pub struct Loud<'a>(pub &'a mut u32);
impl Drop for Loud<'_> {
    fn drop(&mut self) {
        *self.0 = self.0.wrapping_add(1);
    }
}

// Places and patterns.

pub fn slices(list: &[u32], fixed: [u16; 4], at: usize) -> u32 {
    let ends = match list {
        [] => 0,
        [one] => *one,
        [first, middle @ .., last] => first ^ last ^ middle.len() as u32,
    };
    let [a, .., b] = fixed;
    let [.., tail] = list else { return ends };
    ends ^ u32::from(a) ^ u32::from(b) ^ list[at] ^ tail
}

pub fn guarded(shape: &Shape, limit: u32) -> u32 {
    match *shape {
        Shape::Line(n) if n > limit => n,
        Shape::Line(ref n) if *n == 3 => 3,
        Shape::Rect { wide, high } => u32::from(wide) * u32::from(high),
        Shape::Line(_) | Shape::Dot => 0,
    }
}

pub fn words(text: &str, bytes: &[u8], yes: bool) -> u32 {
    let first = match text {
        "one" if yes => 1,
        "two" => 2,
        _ => 0,
    };
    let second = match bytes {
        // Long enough to be compared as a whole.
        b"the first of them" if yes => 1,
        b"another of the same" => 2,
        _ => 0,
    };
    first ^ second
}

pub unsafe fn borrowed<'a>(at: *const u32) -> &'a u32 {
    unsafe { &*at }
}

/// With `E = !` the body still has the branch for `Err`, which no value can take.
fn swapped<T, E>(value: Result<T, E>) -> Result<E, T> {
    match value {
        Ok(value) => Err(value),
        Err(error) => Ok(error),
    }
}

pub fn cannot_fail(value: Result<u32, !>) -> Result<!, u32> {
    swapped(value)
}

pub fn ascribed(value: u32) -> u32 {
    let same: u32 = value;
    let _ = same;
    let _: u32 = value;
    let uninit;
    if same > 3 {
        uninit = same;
    } else {
        uninit = 4;
    }
    uninit
}

pub fn unions(value: u32) -> f32 {
    let mut bits = Bits { int: value };
    unsafe { bits.int |= 1 };
    unsafe { bits.float }
}

pub fn indexed(table: &mut [[u8; 4]; 4], row: usize, column: usize) -> &mut u8 {
    table[row][column] += 1;
    &mut table[row][column]
}

// Arithmetic.

pub fn whole(a: i32, b: i32, by: u32) -> i32 {
    let sum = a + b - (a * b);
    let ratio = a / b + a % b;
    let bits = ((a & b) | (a ^ b)) << by >> by;
    let flags = (a == b) | (a != b) | (a < b) | (a <= b) | (a > b) | (a >= b);
    -sum ^ ratio ^ bits ^ !i32::from(flags)
}

pub unsafe fn unchecked(a: u32, b: u32, at: *const u32) -> u32 {
    unsafe {
        let sum = intrinsics::unchecked_add(a, b);
        let difference = intrinsics::unchecked_sub(sum, b);
        let product = intrinsics::unchecked_mul(difference, a);
        let shifted = intrinsics::unchecked_shr(intrinsics::unchecked_shl(product, 3u32), 2u32);
        let wrapped = intrinsics::wrapping_add(shifted, a) | intrinsics::wrapping_sub(shifted, a);
        intrinsics::assume(wrapped != 7);
        let order = intrinsics::three_way_compare(a, b) as i8;
        let next = intrinsics::offset(at, 1usize);
        *next ^ wrapped ^ order as u32
    }
}

pub unsafe fn memory(from: *const u64, to: *mut u64, count: usize) -> *const [u64] {
    unsafe { intrinsics::copy_nonoverlapping(from, to, count) };
    intrinsics::aggregate_raw_ptr::<*const [u64], _, usize>(from, count)
}

pub fn metadata(list: *const [u8]) -> usize {
    intrinsics::ptr_metadata(list)
}

// Casts.

pub fn numbers(int: i64, float: f64) -> (u8, u64, f32, f32) {
    (int as u8, float as u64, float as f32, int as f32)
}

pub fn pointers(value: &mut [u16; 4]) -> usize {
    let whole = &raw mut *value;
    let constant: *const [u16; 4] = whole;
    let first = constant as *const u16;
    let from_array = &*value as *const u16;
    let bytes = first as *const u8;
    let address = bytes as usize;
    let again = address as *const u8;
    again as usize ^ from_array.addr() ^ (add_one as fn(u32) -> u32 as *const ()).addr()
}

pub fn add_one(x: u32) -> u32 {
    x ^ 1
}

pub fn function_pointers(x: u32) -> u32 {
    let plain: fn(u32) -> u32 = add_one;
    let closure: fn(u32) -> u32 = |x| x ^ 2;
    let risky: unsafe fn(u32) -> u32 = plain;
    plain(x) ^ closure(x) ^ unsafe { risky(x) }
}

pub unsafe fn ordering(value: i8) -> core::cmp::Ordering {
    unsafe { core::mem::transmute(value) }
}

pub fn boxed(mut value: Box<(u32, Shape)>) -> Shape {
    value.0 += 1;
    value.1
}

pub fn configured() -> bool {
    intrinsics::ub_checks() | intrinsics::overflow_checks()
}

pub fn transmuted(value: f32) -> u32 {
    unsafe { core::mem::transmute(value) }
}

/// The type with a bound lifetime is a subtype of the other one, which only a cast can say in runtime MIR.
pub fn subtyped(f: for<'a> fn(&'a u8) -> u8) -> (fn(&'static u8) -> u8,) {
    let narrow: fn(&'static u8) -> u8 = f;
    let mut held = (narrow,);
    held.0 = f;
    held
}

// Traits, closures and unsizing.

pub trait Left {
    fn left(&self) -> u32;
}
pub trait Right {
    fn right(&self) -> u32;
}
pub trait Both: Left + Right {
    fn both(&self) -> u32 {
        self.left() ^ self.right()
    }
}
impl Left for u32 {
    fn left(&self) -> u32 {
        *self
    }
}
impl Right for u32 {
    fn right(&self) -> u32 {
        !*self
    }
}
impl Both for u32 {}

pub fn upcast<'a>(both: &'a (dyn Both + Send)) -> (&'a dyn Both, &'a dyn Left, &'a dyn Right) {
    (both, both, both)
}

pub fn unsize(value: &u32, array: &[u8; 3]) -> u32 {
    let both: &(dyn Both + Send) = value;
    let list: &[u8] = array;
    both.both() ^ upcast(both).2.right() ^ list.len() as u32
}

pub fn captures(mut count: u32) -> u32 {
    let by_ref = || count;
    let seen = by_ref();
    let mut by_mut = || count += 1;
    by_mut();
    by_mut();
    let slot = &mut count;
    // A unique borrow of an immutable binding.
    let mut unique = || *slot += 1;
    unique();
    call_once(move || count ^ seen)
}

fn call_once(f: impl FnOnce() -> u32) -> u32 {
    f()
}

pub fn two_phase(list: &mut Stack) {
    list.push(list.len);
}

pub struct Stack {
    items: [usize; 8],
    len: usize,
}
impl Stack {
    fn push(&mut self, item: usize) {
        self.items[self.len] = item;
        self.len += 1;
    }
}

#[track_caller]
pub fn tracked(value: Option<u32>) -> u32 {
    match value {
        Some(value) => value,
        None => core::panic::Location::caller().line(),
    }
}

pub fn calls_tracked() -> u32 {
    let through: fn(Option<u32>) -> u32 = tracked;
    tracked(None) ^ through(None)
}

// Drops, unwinding and loops.

pub fn drops(count: &mut u32, other: &mut u32, early: bool) {
    let first = Loud(count);
    let second = Loud(other);
    if early {
        drop(first);
    }
    let mut third = [None, Some(second)];
    third[0] = None;
    maybe_panics(early);
}

pub fn replaces(count: &mut u32, other: &mut u32) {
    let mut held = Loud(count);
    held = Loud(other);
}

#[inline(never)]
fn maybe_panics(yes: bool) {
    if yes {
        panic!("as asked");
    }
}

pub extern "C" fn stops_unwinding(yes: bool) {
    maybe_panics(yes);
}

pub extern "C" fn drops_then_stops(count: &mut u32, yes: bool) {
    let _held = Loud(count);
    maybe_panics(yes);
}

pub fn endless(counter: &mut u32) -> ! {
    loop {
        *counter = counter.wrapping_add(1);
    }
}

pub fn tail(n: u32, sum: u32) -> u32 {
    if n == 0 { sum } else { become tail(n - 1, sum ^ n) }
}

pub fn repeated(value: u16) -> ([u16; 8], [u8; 3], (u8, u16)) {
    ([value; 8], [1, 2, 3], (1, value))
}

pub fn promoted() -> &'static [u32; 3] {
    &[7, 8, 9]
}

// Statics and constant memory.

pub static TABLE: [&str; 2] = ["one", "two"];
pub static mut COUNTER: u64 = 0;
pub static OPERATIONS: [fn(u32) -> u32; 1] = [add_one];
#[thread_local]
pub static LOCAL: u32 = 5;

pub fn statics(at: usize) -> usize {
    unsafe {
        COUNTER += 1;
    }
    TABLE[at].len() ^ OPERATIONS[0](LOCAL) as usize
}

// Coroutines.

pub fn coroutine(limit: u32) -> impl Coroutine<u32, Yield = u32, Return = u32> {
    #[coroutine]
    move |mut resumed: u32| {
        while resumed < limit {
            maybe_panics(resumed == 7);
            resumed = yield resumed ^ 1;
        }
        resumed
    }
}

pub fn resume(mut it: Pin<&mut dyn Coroutine<u32, Yield = u32, Return = u32>>) {
    it.as_mut().resume(1);
}

pub fn resumes(limit: u32) {
    let mut it = core::pin::pin!(coroutine(limit));
    resume(it.as_mut());
}

pub async fn waits(first: impl Future<Output = u32>, count: &mut u32) -> u32 {
    let held = Loud(count);
    let value = first.await;
    drop(held);
    value
}

pub fn future(count: &mut u32) -> impl Future<Output = u32> {
    waits(core::future::ready(1), count)
}

pub fn async_closure(value: u32) -> impl AsyncFn(u32) -> u32 {
    async move |other| value ^ other
}

// Unusual types and calls.

unsafe extern "C" {
    fn printf(format: *const core::ffi::c_char, ...) -> core::ffi::c_int;
}

pub fn variadic(value: u32) -> i32 {
    unsafe { printf(c"%u %f".as_ptr(), value, 1.5f64) }
}

pub fn binders(value: &u32) -> u32 {
    let wrapped: unsafe<'a> &'a u32 = unsafe { wrap_binder!(value) };
    unsafe { *unwrap_binder!(wrapped) }
}

pub struct Exclusive<'a>(&'a mut u32);
#[derive(Clone, Copy)]
pub struct Common<'a>(&'a u32);
impl<'a> Reborrow for Exclusive<'a> {}
impl<'a> CoerceShared<Common<'a>> for Exclusive<'a> {}

fn takes(exclusive: Exclusive<'_>) {
    *exclusive.0 ^= 1;
}
fn reads(common: Common<'_>) -> u32 {
    *common.0
}
pub fn reborrows(exclusive: Exclusive<'_>) -> u32 {
    takes(exclusive);
    reads(exclusive)
}

pub fn assembly(mut value: u64) -> u64 {
    let (first, second): (u64, u64);
    unsafe {
        asm!("/* {0} {1} {2} {3} {4} */", in(reg) value, out(reg) first, lateout(reg) second, inout(reg) value, const 7);
        asm!("/* {0} */", "/* {1} */", inlateout(reg) value => _, out(reg) _, options(nostack, readonly));
        asm!("/* {0} {1} */", sym add_one, sym TABLE);
        #[cfg(target_arch = "aarch64")]
        asm!("/* fixed */", in("x3") value, out("x4") _);
        #[cfg(target_arch = "x86_64")]
        asm!("/* fixed */", in("rcx") value, out("rdx") _);
        asm!("/* {} */", label { return 1 });
    }
    value ^ first ^ second
}

#[unsafe(naked)]
pub extern "C" fn bare() {
    naked_asm!("ret")
}

core::arch::global_asm!("/* text of the whole crate, number {} */", const 3 + 4);
core::arch::global_asm!("/* {no operand} */", options(raw));

/// A back end that does not know `select_unpredictable` calls the Rust code behind it.
pub fn chosen(which: bool) -> u32 {
    core::hint::select_unpredictable(which, 3, 4)
}

pub fn inhabited() {
    intrinsics::assert_inhabited::<u32>();
}

/// rustc generates code to drop the value of a static, and nothing calls it.
pub static NEVER_DROPPED: Option<Box<u32>> = None;

pub struct Sorter {
    pub by: Option<Box<dyn Fn(&u8, &u8) -> bool + Send>>,
}

pub fn sorts(sorter: &Sorter) -> bool {
    sorter.by.is_some()
}

/// Dropping a trait object goes through its vtable. rustc also generates a function for it, and nothing calls that.
pub fn drops_object(sorter: Sorter) {}

/// LLVM's back end writes a function of its own for this, `__rust_try`.
pub fn catches(run: fn(*mut u8), data: *mut u8) -> bool {
    fn note(_: *mut u8, _: *mut u8) {}
    unsafe { intrinsics::catch_unwind(run, data, note) }
}

// Where a call says it comes from.

#[rustfmt::skip]
pub fn after_wide_characters(value: Option<u32>) -> (&'static str, u32) {
	("é字🦀	", tracked(value))
}

macro_rules! tracked_in_macro {
    ($value:expr) => {
        tracked($value)
    };
}

pub fn through_macro() -> u32 {
    tracked_in_macro!(None)
}

#[track_caller]
#[inline]
fn hands_on(value: Option<u32>) -> u32 {
    tracked(value) ^ tracked(None)
}

pub fn through_function(value: Option<u32>) -> u32 {
    hands_on(value)
}

pub trait Tells {
    #[track_caller]
    fn tell(&self) -> u32;
}

impl Tells for u32 {
    fn tell(&self) -> u32 {
        core::panic::Location::caller().column() + *self
    }
}

pub fn through_object(it: &dyn Tells) -> u32 {
    it.tell()
}

pub const KNOWN: &core::panic::Location<'static> = core::panic::Location::caller();
pub fn reads_constant() -> u32 {
    KNOWN.line()
}

// What the comparison of texts once took for something else.

/// Named like an operator.
pub struct Gt {
    pub spans: [u32; 2],
}

pub fn named_like_an_operator(spans: [u32; 2]) -> Gt {
    Gt { spans }
}

/// A parameter with the name of an operator, inside the type of a closure.
pub fn compares_with<Cmp: Fn(u32) -> u32>(compare: Cmp) -> impl Fn(u32) -> u32 {
    move |value| compare(value)
}

/// The constants have a type that is a range of `u32`.
pub fn is_a_known_code(code: core::num::NonZeroU32) -> bool {
    const FIRST: core::num::NonZeroU32 = core::num::NonZeroU32::new(1 << 31).unwrap();
    code.get() == FIRST.get()
}

/// The type of the result contains ` = &`.
pub fn hides_an_iterator<T>(items: &[T]) -> alloc::boxed::Box<dyn Iterator<Item = &T> + '_> {
    alloc::boxed::Box::new(items.iter())
}
