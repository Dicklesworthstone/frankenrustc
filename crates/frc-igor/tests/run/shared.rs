//! Functions that Reflex leaves to LLVM, between functions that it generates. Each side calls the other one.

#![feature(portable_simd)]

use std::arch::{asm, global_asm};
use std::cell::Cell;
use std::simd::prelude::*;
use std::sync::atomic::{AtomicU32, Ordering};

static CALLS: AtomicU32 = AtomicU32::new(0);

thread_local! {
    static DEPTH: Cell<u32> = const { Cell::new(0) };
}

/// The C library calls everything in these sections before `main`, and does not expect gaps. The standard library has one
/// entry, so there would be a gap behind it if a section began at a multiple of 16 bytes.
#[used]
#[unsafe(link_section = ".init_array.00100")]
static EARLIER: extern "C" fn() = early;

#[used]
#[unsafe(link_section = ".init_array")]
static EARLY: [extern "C" fn(); 2] = [early; 2];

extern "C" fn early() {
    CALLS.fetch_add(100, Ordering::Relaxed);
}

/// The linker puts these together from all crates, and says where they begin and end. The crate `linkme` makes its lists
/// like that. Nothing else refers to them, so they have to say that they are needed.
#[used]
#[unsafe(link_section = "gathered")]
static ONE: u32 = 17;

#[used]
#[unsafe(link_section = "gathered")]
static OTHERS: [u32; 2] = [18, 19];

/// A list in which nobody has put anything yet.
#[used]
#[unsafe(link_section = "nobody")]
static NOTHING: [u32; 0] = [];

unsafe extern "C" {
    #[link_name = "__start_gathered"]
    static FIRST: u32;
    #[link_name = "__stop_gathered"]
    static END: u32;
    #[link_name = "__start_nobody"]
    static NO_FIRST: u32;
    #[link_name = "__stop_nobody"]
    static NO_END: u32;
}

fn gathered(first: *const u32, end: *const u32) -> Vec<u32> {
    let mut all = unsafe { std::slice::from_raw_parts(first, end.offset_from_unsigned(first)) }.to_vec();
    all.sort_unstable();
    all
}

#[cfg(target_arch = "x86_64")]
global_asm!(".globl shared_seven", "shared_seven:", "mov eax, 7", "ret");
#[cfg(target_arch = "aarch64")]
global_asm!(".globl shared_seven", "shared_seven:", "mov w0, #7", "ret");

unsafe extern "C" {
    fn shared_seven() -> u32;
    // The first character says that the name is complete. Bindgen writes such names.
    #[link_name = "\u{1}strlen"]
    fn length(text: *const std::ffi::c_char) -> usize;
}

fn note(what: &str) -> u32 {
    println!("{what}, {} before", CALLS.fetch_add(1, Ordering::Relaxed));
    DEPTH.with(|depth| depth.replace(depth.get() + 1))
}

struct Noisy(&'static str);

impl Drop for Noisy {
    fn drop(&mut self) {
        println!("drop of {}", self.0);
    }
}

/// LLVM's, because of the assembly, which is in a syntax that neither generator knows. It calls a private function, reads a
/// static and has something to drop.
fn sum(a: u64, b: u64, then: &dyn Fn(u64) -> u64) -> u64 {
    let _noisy = Noisy("the guard in sum");
    let mut sum = a;
    #[cfg(target_arch = "x86_64")]
    unsafe {
        asm!("add {1}, {0}", inout(reg) sum, in(reg) b, options(att_syntax))
    };
    #[cfg(target_arch = "aarch64")]
    unsafe {
        asm!("add {0}, {0}, {1}", inout(reg) sum, in(reg) b)
    };
    note("sum");
    then(sum)
}

/// Generic, and with assembly as well.
fn swapped<T: Copy + Into<u64>>(all: &[T]) -> Vec<u64> {
    let swap = |x: T| {
        let mut x: u64 = x.into();
        #[cfg(target_arch = "x86_64")]
        unsafe {
            asm!("bswap {0}", inout(reg) x)
        };
        #[cfg(target_arch = "aarch64")]
        unsafe {
            asm!("rev {0}, {0}", inout(reg) x)
        };
        x
    };
    all.iter().map(|x| swap(*x)).collect()
}

#[inline(never)]
fn many(
    a: [Simd<u32, 4>; 4],
    [b, c, d, e, f, g, h, i]: [Simd<f32, 4>; 8],
    (j, k): (Simd<u8, 16>, Simd<u16, 4>),
) -> Simd<f32, 4> {
    stacked(b, c, d, e, f, g, h, i, a[0], k, j, a[3]) + b * i
}

#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn stacked(
    a: Simd<f32, 4>,
    b: Simd<f32, 4>,
    c: Simd<f32, 4>,
    d: Simd<f32, 4>,
    e: Simd<f32, 4>,
    f: Simd<f32, 4>,
    g: Simd<f32, 4>,
    h: Simd<f32, 4>,
    i: Simd<u32, 4>,
    j: Simd<u16, 4>,
    k: Simd<u8, 16>,
    l: Simd<u32, 4>,
) -> Simd<f32, 4> {
    println!("{i:?} {j:?} {k:?} {l:?}");
    a + b * c - d + e * f - g + h + i.cast() + j.cast()
}

fn main() {
    let ending = std::env::args().nth(1).unwrap_or_default();
    println!("{}", unsafe { shared_seven() });
    println!("{}", unsafe { length(c"twelve bytes".as_ptr()) });
    println!("{:?} {:?}", gathered(&raw const FIRST, &raw const END), gathered(&raw const NO_FIRST, &raw const NO_END));
    println!("{}", sum(40, 2, &|n| n * 2 + u64::from(note("in a closure"))));
    println!("{:x?}", swapped(&[1_u32, 0x1234_5678]));
    println!("{:x?}", swapped(&[1_u8, 0x12]));

    let mask = Simd::from_array([1_i8, -2, 3, -4, 5, -6, 7, -8]).is_negative();
    println!("{:?} {:#b} {}", mask, mask.to_bitmask(), mask.any());
    let mask = Simd::from_array([1.5_f64, -0.0]).is_sign_negative();
    println!("{:?} {:#b}", mask, mask.to_bitmask());
    println!(
        "{:?}",
        "a needle in a haystack".bytes().collect::<Vec<_>>().chunks_exact(8).map(small).collect::<Vec<_>>()
    );
    let lanes = |n: u32| Simd::from_array([n, n + 1, n + 2, n + 3]);
    let floats = [1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0].map(|x: f32| Simd::from_array([x, -x, x / 3.0, x * x]));
    let shorts = Simd::from_array([1_u16, 2, 3, 65_535]);
    println!("{:?}", many([10, 20, 30, 40].map(lanes), floats, (Simd::splat(9), shorts)));

    for x in [0.0_f64, -0.0, 1.5, -1.5, f64::INFINITY, f64::NEG_INFINITY] {
        println!("{} {} {}", x.copysign(-1.0), x.signum(), (x as f32).copysign(2.0));
    }
    let small = [0.9_f64, 1.0, 99.99];
    println!("{:?}", small.map(|x| unsafe { (x.to_int_unchecked::<u8>(), x.to_int_unchecked::<i64>()) }));
    println!("{:?}", small.map(|x| unsafe { (-x as f32).to_int_unchecked::<i128>() }));

    if ending == "1" {
        let result = std::panic::catch_unwind(|| sum(1, 2, &|n| panic!("with {n}"))); // ubs:ignore - wants a panic
        println!("{}", result.is_err());
        sum(3, 4, &|n| panic!("and with {n}")); // ubs:ignore - wants a panic
    }
}

#[inline(never)]
fn small(bytes: &[u8]) -> (Simd<u8, 8>, u64) {
    let all = Simd::<u8, 8>::from_slice(bytes);
    (upper(all), all.simd_eq(Simd::splat(b'e')).to_bitmask())
}

#[inline(never)]
fn upper(all: Simd<u8, 8>) -> Simd<u8, 8> {
    all.simd_ge(Simd::splat(b'a')).select(all - Simd::splat(32), all)
}
