//! Functions that take and give back one value of each type that travels in its own way. `passes` has the same functions,
//! and each crate calls those of the other one. So if two compilers make them, each has to put everything where the other
//! one looks for it.
#![feature(fn_align, portable_simd, rustc_attrs)]
#![allow(internal_features)]
#![allow(improper_ctypes_definitions)]

use std::fmt::Debug;
pub use std::simd::Simd;

macro_rules! types {
    ($($(#[$how:meta])* $name:ident($($field:ty),*);)*) => {
        $($(#[$how])* #[derive(Clone, Copy, Debug)] pub struct $name($(pub $field),*);)*
    };
}

types! {
    Nothing();
    #[repr(C)] Floats(f32, f32);
    #[repr(C)] ThreeFloats(f32, f32, f32);
    #[repr(C)] FiveFloats(f32, f32, f32, f32, f32);
    #[repr(C)] FloatAndDouble(f32, f64);
    #[repr(C)] DoubleAndInt(f64, u32);
    #[repr(C)] IntAndFloat(i32, f32);
    #[repr(C)] SmallInts(i8, i16, i32);
    #[repr(C)] ThreeLongs(u64, i64, u64);
    #[repr(C)] LargeAndSmall(u128, u8);
    #[repr(C, packed)] Packed(u8, u32, f64);
    #[repr(C, align(32))] Aligned32(u64, u8);
    #[repr(C, align(64))] Aligned64(f32);
    #[repr(C)] Around(u8, Aligned64, u8);
    #[repr(transparent)] Wrapped(f64);
    Pair(u8, u64);
}

#[derive(Clone, Copy, Debug)]
pub enum Choice {
    Neither,
    One(u8),
    Other(f64),
}

/// Calls a macro with a name, a type and a value for each kind.
#[macro_export]
macro_rules! all {
    ($what:ident) => {
        $what! {
            nothing: Nothing = Nothing();
            unit: () = ();
            truth: bool = true;
            letter: char = 'ß';
            u8: u8 = 0x81;
            i8: i8 = -3;
            u16: u16 = 0x8765;
            i16: i16 = -0x1234;
            u32: u32 = 0x8765_4321;
            i32: i32 = -0x1234_5678;
            u64: u64 = 0x8765_4321_0fed_cba9;
            i64: i64 = -0x1234_5678_9abc_def0;
            u128: u128 = 0x8765_4321_0fed_cba9_1234_5678_9abc_def0;
            i128: i128 = -0x1234_5678_9abc_def0_8765_4321_0fed_cba9;
            f32: f32 = 1.5;
            f64: f64 = -2.25;
            text: &'static str = "a text";
            slice: &'static [u16] = &[1, 2, 3];
            tuple: (u8, u32) = (7, 0x8000_0001);
            mixed: (u64, f64) = (9, 0.125);
            bytes3: [u8; 3] = [1, 0x82, 3];
            bytes16: [u8; 16] = [0x91; 16];
            longs3: [u64; 3] = [1, 2, u64::MAX];
            maybe: Option<u64> = Some(1 << 63);
            maybe_not: Option<u32> = None;
            maybe_text: Option<&'static str> = Some("there");
            maybe_large: Option<u128> = Some(1 << 127);
            result: Result<u32, u64> = Err(5);
            neither: Choice = Choice::Neither;
            one: Choice = Choice::One(200);
            other: Choice = Choice::Other(0.5);
            floats: Floats = Floats(1.0, 2.0);
            three_floats: ThreeFloats = ThreeFloats(1.0, 2.0, 3.0);
            five_floats: FiveFloats = FiveFloats(1.0, 2.0, 3.0, 4.0, 5.0);
            float_and_double: FloatAndDouble = FloatAndDouble(1.0, 2.0);
            double_and_int: DoubleAndInt = DoubleAndInt(1.0, 0x8000_0000);
            int_and_float: IntAndFloat = IntAndFloat(-1, 0.5);
            small_ints: SmallInts = SmallInts(-1, 300, -70_000);
            three_longs: ThreeLongs = ThreeLongs(1, -2, 3);
            large_and_small: LargeAndSmall = LargeAndSmall(1 << 100, 255);
            packed: Packed = Packed(1, 0x9999_9999, 4.0);
            aligned32: Aligned32 = Aligned32(6, 7);
            aligned64: Aligned64 = Aligned64(8.0);
            around: Around = Around(1, Aligned64(2.0), 3);
            wrapped: Wrapped = Wrapped(1e300);
            pair: Pair = Pair(1, 2);
            u8x4: Simd<u8, 4> = Simd::from_array([1, 2, 3, 0x84]);
            u16x4: Simd<u16, 4> = Simd::from_array([1, 2, 3, 0x8004]);
            u8x16: Simd<u8, 16> = Simd::from_array([0x99; 16]);
            i32x4: Simd<i32, 4> = Simd::from_array([-1, 2, -3, 4]);
            u64x2: Simd<u64, 2> = Simd::from_array([1, 1 << 63]);
            f32x4: Simd<f32, 4> = Simd::from_array([1.0, 2.0, 3.0, 4.0]);
            f64x2: Simd<f64, 2> = Simd::from_array([1.0, 2.0]);
            u8x1: Simd<u8, 1> = Simd::from_array([0x85]);
            u32x1: Simd<u32, 1> = Simd::from_array([123]);
            i64x1: Simd<i64, 1> = Simd::from_array([-5]);
            f32x1: Simd<f32, 1> = Simd::from_array([1.5]);
            f64x1: Simd<f64, 1> = Simd::from_array([2.5]);
        }
    };
}

/// The functions for each type, in a module with its name.
#[macro_export]
macro_rules! functions {
    ($($name:ident: $ty:ty = $value:expr;)*) => {
        $(pub mod $name {
            #[allow(unused_imports)]
            use $crate::*;

            pub type Function = fn($ty) -> $ty;
            pub type CFunction = extern "C" fn($ty) -> $ty;

            #[inline(never)]
            pub fn back(value: $ty) -> $ty {
                value
            }

            #[inline(never)]
            pub extern "C" fn c_back(value: $ty) -> $ty {
                value
            }

            /// Both kinds of registers have to go on where they were after the first value. The second one may not fit.
            #[inline(never)]
            pub fn among(a: i8, b: $ty, c: f32, d: $ty, e: u16, f: $ty, g: u64, h: f64) -> String {
                show(&(a, b, c, d, e, f, g, h))
            }

            #[inline(never)]
            pub extern "C" fn c_among(a: i8, b: $ty, c: f32, d: $ty, e: u16, f: $ty, g: u64, h: f64) -> String {
                show(&(a, b, c, d, e, f, g, h))
            }

            /// The last ones find no register any more.
            #[inline(never)]
            #[expect(clippy::too_many_arguments)]
            pub fn many(
                a: $ty, b: $ty, c: $ty, d: $ty, e: $ty, f: $ty, g: $ty, h: $ty, i: $ty, j: f32, k: $ty, l: u8,
            ) -> String {
                show(&(a, b, c, d, e, f, g, h, i, j, k, l))
            }

            #[inline(never)]
            #[expect(clippy::too_many_arguments)]
            pub extern "C" fn c_many(
                a: $ty, b: $ty, c: $ty, d: $ty, e: $ty, f: $ty, g: $ty, h: $ty, i: $ty, j: f32, k: $ty, l: u8,
            ) -> String {
                show(&(a, b, c, d, e, f, g, h, i, j, k, l))
            }

            /// Calls two functions that it does not know.
            #[inline(never)]
            pub fn ask(one: Function, other: CFunction) -> String {
                show(&(one($value), other($value)))
            }

            pub fn value() -> $ty {
                $value
            }
        })*
    };
}

/// How far the addresses of these functions are from where they have to be. One alone could be right by chance.
pub fn misplaced() -> [usize; 3] {
    #[rustc_align(256)]
    fn first() {}
    #[rustc_align(1024)]
    fn second() {}
    #[rustc_align(4096)]
    fn third() {}
    [first as fn() as usize % 256, second as fn() as usize % 1024, third as fn() as usize % 4096]
}

pub fn show(value: &dyn Debug) -> String {
    format!("{value:?}")
}

pub mod here {
    all!(functions);
}
