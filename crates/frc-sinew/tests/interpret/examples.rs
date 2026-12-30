//! Every operation in a small program, with what it gives and with what must stop it. How integers and floats are
//! computed is compared in `numbers.rs`, so here is one example of each.

use frc_sinew::interpret::memory::{Error, Numbers, Piece};
use frc_sinew::interpret::{End, Failure, Stop, World};
use frc_sinew::ops::{Op, Where};
use frc_sinew::*;

use crate::lanes::left;
use crate::read;
use crate::world::{EXCEPTION, FIXED, ROOM, machine};

/// One function around some instructions. The other bodies are those of [`others`].
///
/// - `v0` is the address of 64 bytes to write to, and `v6` that of 16 bytes from 1 to 16.
/// - `l0` doubles a number, `l1` returns and `l2` panics when it gets an address, and `l3` takes the exception.
/// - `l4` returns zeros, and `l5` panics. Neither has a body.
/// - `l6` is what `v6` points to, `l7` the same for `v0`, `l8` has no value, and `l9` is a table with addresses.
fn around(result: &str, insts: &str) -> Body {
    read(&format!(
        "concrete links \"1\" \"2\" \"3\" \"4\" \"100\" \"101\" \"200\" \"201\" \"202\" \"203\"
        signature rust(address, i64, i32, bool, f64, i32x4, address) -> {result}
        slot s0 nothing 16 8 slot s1 nothing 16 8
        b0: v0: address = param 0 v1: i64 = param 1 v2: i32 = param 2 v3: bool = param 3 v4: f64 = param 4
        v5: i32x4 = param 5 v6: address = param 6 {insts}"
    ))
}

fn others() -> [Body; 4] {
    [
        "concrete signature rust(i32) -> i32 b0: v0: i32 = param 0 v1: i32 = add v0 v0 return v1",
        "concrete signature rust(address) -> nothing b0: v0: address = param 0 return -",
        "concrete links \"101\" signature rust(address) -> nothing b0: v0: address = param 0
        call.leaves l0 (v0) rust(address) -> nothing - return -",
        "concrete links \"100\" signature rust(address, address) -> nothing
        b0: v0: address = param 0 v1: address = param 1 call.never l0 (v0 v1) rust(address, address) -> nothing - return -",
    ]
    .map(read)
}

const NUMBERS: [i128; 4] = [1, -2, 3, 4];

fn run(body: &Body, numbers: Numbers) -> std::result::Result<End, Failure> {
    let mut machine = machine(std::iter::once(body.clone()).chain(others()), numbers);
    let mut address = |link| machine.world.address(0, link, &mut machine.memory).expect("there is room");
    let (room, fixed) = (address(ROOM), address(FIXED));
    let mut args = vec![Piece::from(room), number(3, Type::I64), number(-7, Type::I32), Piece::number(1)];
    args.push(number(f(2.5), Type::F64));
    args.extend(NUMBERS.map(|n| number(n, Type::I32)));
    args.push(fixed.into());
    machine.run(0, &args)
}

fn number(number: i128, ty: Type) -> Piece {
    Piece::number(number as u128 & mask(ty.as_scalar().expect("a scalar")))
}

const fn f(float: f64) -> i128 {
    float.to_bits() as i128
}

enum Expected {
    Returns(&'static [i128]),
    Unwinds,
    Stops(fn(&Stop) -> bool),
}

use Expected::{Returns, Stops, Unwinds};

macro_rules! stops {
    ($($stop:tt)+) => {
        Stops(|stop| matches!(stop, $($stop)+))
    };
}

/// Runs an example, and gives back its body.
#[track_caller]
fn check(result: &str, insts: &str, expected: &Expected, numbers: Numbers) -> Body {
    let body = around(result, insts);
    let ty = body.signature(body.signature.expect("written above")).result.0;
    let is_right = |found: &std::result::Result<End, Failure>| match (found, expected) {
        (Ok(End::Returned(pieces)), Returns(expected)) => {
            let of = |n: usize| ty.part(n as u32).or(ty.lane().map(Type::scalar)).expect("a type with parts");
            let expected = expected.iter().enumerate().map(|(n, it)| number(*it, of(n)));
            pieces.iter().cloned().eq(expected)
        }
        (Ok(End::Unwound(exception)), Unwinds) => *exception == Piece::number(EXCEPTION), // ubs:ignore - no secret
        (Err(failure), Stops(is_right)) => is_right(&failure.stop),
        _ => false,
    };
    let found = run(&body, numbers);
    assert!(is_right(&found), "{insts}\ngives {found:?}");
    // The same without any operation on vectors. It does not have to notice everything that is undefined.
    if let Some(body) = by_lane(&body, |_, _| false).filter(|_| !matches!(expected, Stops(_))) {
        assert_eq!(left(&body), [], "{insts}");
        let found = run(&body, numbers);
        assert!(is_right(&found), "{insts}\nlane by lane is\n{}\nand gives {found:?}", print(&body, &Numbered));
    }
    body
}

const EXAMPLES: &[(&str, &str, Expected)] = &[
    // Where values come from.
    ("i32", "v7: i32 = const 5 return v7", Returns(&[5])),
    ("i32", "v7: i32 = undefined v8: i32 = select v3 v2 v7 return v8", Returns(&[-7])),
    ("i64+i32", "v7: i64+i32 = tuple (v1 v2) return v7", Returns(&[3, -7])),
    ("i32", "v7: i64+i32 = tuple (v1 v2) v8: i32 = part v7 1 return v8", Returns(&[-7])),
    // Addresses.
    (
        "i64",
        "v7: address = slot s0 +8 store v7 v1 a0 +0 v9: address = slot s0 +0 v10: i64 = load v9 +8 a0 - return v10",
        Returns(&[3]),
    ),
    ("i8", "v7: address = link l6 +2 v8: i8 = load v7 +0 a0 - return v8", Returns(&[3])),
    ("i8", "v7: address = thread_local l6 v8: i8 = load v7 +0 a0 - return v8", Returns(&[1])),
    ("i8", "v7: address = offset.in_bounds v6 +16 v8: i8 = load v7 -1 a0 - return v8", Returns(&[16])),
    ("i8", "v7: address = offset v6 +100 v8: address = offset v7 -99 v9: i8 = load v8 +0 a0 - return v9", Returns(&[2])),
    ("i8", "v7: address = index.in_bounds v6 v1 4 -4 v8: i8 = load v7 +0 a0 - return v8", Returns(&[9])),
    ("i64", "v7: address = offset v6 +5 v8: i64 = distance v6 v7 return v8", Returns(&[-5])),
    ("i64", "v7: address = const 9 v8: i64 = distance v7 v7 return v8", Returns(&[0])),
    (
        "i8",
        "v7: address = offset v6 +15 v8: i64 = const 18446744073709551612 v9: address = mask_address v7 v8
        v10: i8 = load v9 +0 a0 - return v10",
        Returns(&[13]),
    ),
    ("i64", "v7: address = link l9 +0 v8: i64 = entry v7 1 return v8", Returns(&[5])),
    ("i8", "v7: address = link l9 +0 v8: address = entry v7 2 v9: i8 = load v8 +0 a0 - return v9", Returns(&[1])),
    (
        "i64",
        "v7: address = offset v6 +3 v8: i64 = number v7 v9: i64 = number v6 v10: i64 = sub v8 v9 return v10",
        Returns(&[3]),
    ),
    (
        "i8",
        "v7: i64 = expose v6 v8: i64 = add v7 v1 v9: address = from_exposed v8 v10: i8 = load v9 +0 a0 - return v10",
        Returns(&[4]),
    ),
    // Integers. The number of bits to shift by has a type of its own.
    ("i32", "v7: i32 = add v2 v2 return v7", Returns(&[-14])),
    ("i32x4", "v7: i32x4 = add v5 v5 return v7", Returns(&[2, -4, 6, 8])),
    ("i32", "v7: i32 = const 3 v8: i32 = sub v2 v7 return v8", Returns(&[-10])),
    ("i32", "v7: i32 = mul v2 v2 return v7", Returns(&[49])),
    ("i32", "v7: i32 = const 2 v8: i32 = div.signed v2 v7 return v8", Returns(&[-3])),
    ("i32", "v7: i32 = const 2 v8: i32 = div v2 v7 return v8", Returns(&[0x7fff_fffc])),
    ("i32", "v7: i32 = const 2 v8: i32 = rem.signed v2 v7 return v8", Returns(&[-1])),
    ("i32", "v7: i32 = const 3 v8: i32 = and v2 v7 return v8", Returns(&[1])),
    ("i32", "v7: i32 = const 3 v8: i32 = or v2 v7 return v8", Returns(&[-5])),
    ("i32", "v7: i32 = const 3 v8: i32 = xor v2 v7 return v8", Returns(&[-6])),
    ("bool", "v7: bool = xor v3 v3 return v7", Returns(&[0])),
    ("i32", "v7: i32 = shl v2 v1 return v7", Returns(&[-56])),
    ("i32", "v7: i64 = const 35 v8: i32 = shl v2 v7 return v8", Returns(&[-56])),
    ("i32", "v7: i32 = shr.signed v2 v1 return v7", Returns(&[-1])),
    ("i32", "v7: i8 = const 3 v8: i32 = shr v2 v7 return v8", Returns(&[0x1fff_ffff])),
    ("i32", "v7: i32 = neg v2 return v7", Returns(&[7])),
    ("i32", "v7: i32 = not v2 return v7", Returns(&[6])),
    ("bool", "v7: bool = not v3 return v7", Returns(&[0])),
    ("i32+bool", "v7: i32+bool = add_over v2 v2 return v7", Returns(&[-14, 1])),
    ("i32+bool", "v7: i32+bool = sub_over.signed v2 v2 return v7", Returns(&[0, 0])),
    ("i32+bool", "v7: i32+bool = mul_over.signed v2 v2 return v7", Returns(&[49, 0])),
    ("i32", "v7: i32 = add_limited v2 v2 return v7", Returns(&[-1])),
    ("i32", "v7: i32 = const 5 v8: i32 = sub_limited v7 v2 return v8", Returns(&[0])),
    ("i32+i32", "v7: i32+i32 = mul_wide.signed v2 v2 v2 v2 return v7", Returns(&[35, 0])),
    ("i64", "v7: i64 = mul_carryless v1 v1 return v7", Returns(&[5])),
    ("i32", "v7: i32 = const 3 v8: i32 = min.signed v2 v7 return v8", Returns(&[-7])),
    ("i32", "v7: i32 = const 3 v8: i32 = max.signed v2 v7 return v8", Returns(&[3])),
    ("i32", "v7: i64 = const 36 v8: i32 = rotate_left v2 v7 return v8", Returns(&[-97])),
    ("i32", "v7: i64 = const 4 v8: i32 = rotate_right v2 v7 return v8", Returns(&[0x9fff_ffff])),
    ("i32", "v7: i32 = const 2147483648 v8: i8 = const 4 v9: i32 = funnel_left v2 v7 v8 return v9", Returns(&[-104])),
    (
        "i32",
        "v7: i32 = const 2147483648 v8: i8 = const 4 v9: i32 = funnel_right v2 v7 v8 return v9",
        Returns(&[0x9800_0000]),
    ),
    ("i32", "v7: i32 = count_ones v2 return v7", Returns(&[30])),
    ("i64", "v7: i64 = leading_zeros v1 return v7", Returns(&[62])),
    ("i32", "v7: i32 = const 0 v8: i32 = trailing_zeros v7 return v8", Returns(&[32])),
    ("i32", "v7: i32 = swap_bytes v2 return v7", Returns(&[0xf9ff_ffff])),
    ("i32", "v7: i32 = reverse_bits v2 return v7", Returns(&[0x9fff_ffff])),
    // Comparisons.
    ("bool", "v7: address = offset v0 +0 v8: bool = eq v0 v7 return v8", Returns(&[1])),
    ("i32x4", "v7: i32 = const 3 v8: i32x4 = splat v7 v9: i32x4 = eq v5 v8 return v9", Returns(&[0, 0, -1, 0])),
    ("bool", "v7: bool = ne v0 v6 return v7", Returns(&[1])),
    ("bool", "v7: i32 = const 3 v8: bool = lt.signed v2 v7 return v8", Returns(&[1])),
    ("bool", "v7: i32 = const 3 v8: bool = lt v2 v7 return v8", Returns(&[0])),
    ("bool", "v7: address = offset v6 +1 v8: bool = le v6 v7 return v8", Returns(&[1])),
    ("i8", "v7: i32 = const 3 v8: i8 = compare.signed v2 v7 return v8", Returns(&[-1])),
    ("i8", "v7: i8 = compare v3 v3 return v7", Returns(&[0])),
    ("bool", "v7: bool = float_eq v4 v4 return v7", Returns(&[1])),
    ("bool", "v7: f64 = const 9221120237041090560 v8: bool = float_eq v7 v7 return v8", Returns(&[0])),
    ("bool", "v7: f64 = const 9221120237041090560 v8: bool = float_ne v7 v7 return v8", Returns(&[1])),
    ("bool", "v7: f64 = float_neg v4 v8: bool = float_lt v7 v4 return v8", Returns(&[1])),
    ("bool", "v7: f64 = float_neg v4 v8: bool = float_le v4 v7 return v8", Returns(&[0])),
    ("i32x4", "v7: i32x4 = neg v5 v8: i32x4 = lt.signed v5 v7 v9: i32x4 = select v8 v5 v7 return v9", {
        Returns(&[-1, -2, -3, -4])
    }),
    // Floats.
    ("f64", "v7: f64 = float_add v4 v4 return v7", Returns(&[f(5.0)])),
    ("f64", "v7: f64 = float_sub v4 v4 return v7", Returns(&[0])),
    ("f64", "v7: f64 = float_mul v4 v4 return v7", Returns(&[f(6.25)])),
    ("f64", "v7: f64 = float_div v4 v4 return v7", Returns(&[f(1.0)])),
    ("f64", "v7: f64 = const 4611686018427387904 v8: f64 = float_rem v4 v7 return v8", Returns(&[f(0.5)])),
    ("f64", "v7: f64 = float_neg v4 return v7", Returns(&[f(-2.5)])),
    ("f64", "v7: f64 = float_neg v4 v8: f64 = float_abs v7 return v8", Returns(&[f(2.5)])),
    (
        "f64",
        "v7: f64 = const 4611686018427387904 v8: f64 = float_neg v4 v9: f64 = copy_sign v7 v8 return v9",
        Returns(&[f(-2.0)]),
    ),
    ("f64", "v7: f64 = float_mul v4 v4 v8: f64 = sqrt v7 return v8", Returns(&[f(2.5)])),
    ("f64", "v7: f64 = mul_add v4 v4 v4 return v7", Returns(&[f(8.75)])),
    ("f64", "v7: f64 = mul_add_relaxed v4 v4 v4 return v7", Returns(&[f(8.75)])),
    ("f64", "v7: f64 = const 9221120237041090560 v8: f64 = float_min v4 v7 return v8", Returns(&[f(2.5)])),
    ("f64", "v7: f64 = float_neg v4 v8: f64 = float_max v7 v4 return v8", Returns(&[f(2.5)])),
    ("f64", "v7: f64 = const 9221120237041090560 v8: f64 = float_minimum v4 v7 return v8", {
        Returns(&[0x7ff8_0000_0000_0000])
    }),
    ("f64", "v7: f64 = float_neg v4 v8: f64 = float_maximum v7 v4 return v8", Returns(&[f(2.5)])),
    ("f64", "v7: f64 = floor v4 return v7", Returns(&[f(2.0)])),
    ("f64", "v7: f64 = ceil v4 return v7", Returns(&[f(3.0)])),
    ("f64", "v7: f64 = trunc v4 return v7", Returns(&[f(2.0)])),
    ("f64", "v7: f64 = round v4 return v7", Returns(&[f(3.0)])),
    ("f64", "v7: f64 = round_even v4 return v7", Returns(&[f(2.0)])),
    // From one type to another.
    ("i8", "v7: i8 = truncate v2 return v7", Returns(&[-7])),
    ("i64", "v7: i64 = extend.signed v2 return v7", Returns(&[-7])),
    ("i64", "v7: i64 = extend v2 return v7", Returns(&[0xffff_fff9])),
    ("f64", "v7: f64 = int_to_float.signed v2 return v7", Returns(&[f(-7.0)])),
    ("i32", "v7: i32 = float_to_int v4 return v7", Returns(&[2])),
    ("f32", "v7: f32 = float_to_float v4 return v7", Returns(&[0x4020_0000])),
    ("f32", "v7: f32 = bits v2 return v7", Returns(&[-7])),
    ("i64x2", "v7: i64x2 = bits v5 return v7", Returns(&[-0x1_ffff_ffff, 0x4_0000_0003])),
    ("i64", "v7: i64 = bits v6 v8: i64 = number v6 v9: i64 = sub v7 v8 return v9", Returns(&[0])),
    ("i8", "v7: addressx1 = bits v6 v8: address = lane v7 0 v9: i8 = load v8 +0 a0 - return v9", Returns(&[1])),
    // Memory.
    ("i8x4", "v7: i8x4 = load v6 +4 a0 - return v7", Returns(&[5, 6, 7, 8])),
    ("i32", "v7: i32 = load.align1 v6 +1 a0 - return v7", Returns(&[0x0504_0302])),
    ("i32", "v7: i32 = load v0 +0 a0 5..0 return v7", Returns(&[0])),
    ("address", "v7: address = load v0 +0 a0 - return v7", Returns(&[0])),
    (
        "i64",
        "v7: address = link l8 +0 v8: i64 = load.partial v7 +0 a0 - store v0 v8 a0 +0 v10: i64 = load v0 +8 a0 - return v10",
        Returns(&[0]),
    ),
    ("i64", "store v0 v1 a0 +8 v8: address = offset v0 +8 v9: i64 = load v8 +0 a0 - return v9", Returns(&[3])),
    ("i8", "v7: i64 = const 16 copy v0 v6 v7 a0 v9: i8 = load v0 +15 a0 - return v9", Returns(&[16])),
    (
        "i8",
        "v7: i64 = const 16 copy v0 v6 v7 a0 v9: address = offset v0 +1 v10: i64 = const 15 move v9 v0 v10 a0
        v12: i8 = load v0 +15 a0 - return v12",
        Returns(&[15]),
    ),
    ("i64", "v7: i8 = const 255 v8: i64 = const 4 fill v0 v7 v8 a0 v10: i64 = load v0 +0 a0 - return v10", {
        Returns(&[0xffff_ffff])
    }),
    ("i32", "v7: address = offset v6 +1 v8: i32 = compare_bytes v6 v7 v1 a0 return v8", Returns(&[-1])),
    ("i32", "v7: address = offset v6 +1 v8: i32 = compare_bytes v7 v6 v1 a0 return v8", Returns(&[1])),
    ("i32", "v7: address = const 0 v8: i64 = const 0 v9: i32 = compare_bytes v7 v6 v8 a0 return v9", Returns(&[0])),
    ("i32", "v7: address = const 0 prefetch v7 0 3 return v2", Returns(&[-7])),
    // Atomic operations, first of all those that need no number to begin with.
    ("i32", "v7: i32 = atomic_load.acquire v6 a0 return v7", Returns(&[0x0403_0201])),
    ("i32", "atomic_store.release v0 v2 a0 v8: i32 = load v0 +0 a0 - return v8", Returns(&[-7])),
    (
        "i32",
        "atomic_store.relaxed.volatile v0 v2 a0 v8: i32 = atomic_load.acquire.volatile v0 a0 return v8",
        Returns(&[-7]),
    ),
    (
        "i8",
        "v7: address = atomic_swap.relaxed v0 v6 a0 v8: address = atomic_load.relaxed v0 a0
        v9: i8 = load v8 +1 a0 - return v9",
        Returns(&[2]),
    ),
    (
        "i32+bool+i32",
        "v7: i32 = const 0 v8: i32+bool = atomic_compare_swap.sequential.or_relaxed v0 v7 v2 a0 v9: i32 = part v8 0
        v10: bool = part v8 1 v11: i32 = load v0 +0 a0 - v12: i32+bool+i32 = tuple (v9 v10 v11) return v12",
        Returns(&[0, 1, -7]),
    ),
    (
        "i32+bool+i32",
        "v7: i32 = const 1 v8: i32+bool = atomic_compare_swap.sequential.or_relaxed.weak v0 v7 v2 a0 v9: i32 = part v8 0
        v10: bool = part v8 1 v11: i32 = load v0 +0 a0 - v12: i32+bool+i32 = tuple (v9 v10 v11) return v12",
        Returns(&[0, 0, 0]),
    ),
    ("i32", "fence.sequential return v2", Returns(&[-7])),
    // An address stays one of its object if a number is added.
    (
        "i8",
        "store v0 v6 a0 +0 v8: address = const 2 v9: address = atomic_add.relaxed v0 v8 a0 v10: address = load v0 +0 a0 -
        v11: i8 = load v10 +0 a0 - return v11",
        Returns(&[3]),
    ),
    (
        "i64",
        "live s0 v8: address = slot s0 +0 store v8 v1 a0 +0 v10: i64 = load v8 +0 a0 - dead s0 return v10",
        Returns(&[3]),
    ),
    // Checks that pass.
    ("i32", "check.leaves v3 panic(l5 l6 0) - return v2", Returns(&[-7])),
    ("i32", "v7: bool = const 0 check.leaves.not v7 panic(l5 l6 0) - return v2", Returns(&[-7])),
    ("i32", "v7: i64 = const 4 check_index.leaves v1 v7 panic(l5 l6 0) - return v2", Returns(&[-7])),
    ("i32", "v7: i64 = const 16 check_aligned.leaves v6 v7 panic(l5 l6 0) - return v2", Returns(&[-7])),
    ("i32", "v7: i32 = check_add.signed.leaves v2 v2 panic(l5 l6 0) - return v7", Returns(&[-14])),
    ("i32", "v7: i32 = check_sub.leaves v2 v2 panic(l5 l6 0) - return v7", Returns(&[0])),
    ("i32", "v7: i32 = check_mul.signed.leaves v2 v2 panic(l5 l6 0) - return v7", Returns(&[49])),
    ("i32", "v7: i32 = check_shl.leaves v2 v1 panic(l5 l6 0) - return v7", Returns(&[-56])),
    ("i32", "v7: i32 = check_shr.signed.leaves v2 v1 panic(l5 l6 0) - return v7", Returns(&[-1])),
    // Calls.
    ("i32", "v7: i32 = call.leaves l0 (v2) rust(i32) -> i32 - return v7", Returns(&[-14])),
    ("i32", "v7: address = link l0 +0 v8: i32 = call_address.never v7 (v2) rust(i32) -> i32 - return v8", {
        Returns(&[-14])
    }),
    ("i32", "v7: i32 = assembly.never l4 (v2) - return v7", Returns(&[0])),
    ("i32", "v7: i32 = machine 1 (v2) return v7", Returns(&[-7])),
    ("bool", "v7: address = link l1 +0 v8: address = link l3 +0 v9: bool = catch v7 v0 v8 return v9", Returns(&[0])),
    ("bool", "v7: address = link l2 +0 v8: address = link l3 +0 v9: bool = catch v7 v0 v8 return v9", Returns(&[1])),
    // Hints.
    ("i32", "assume v3 return v2", Returns(&[-7])),
    ("i32x4", "v7: i32x4 = opaque v5 return v7", Returns(&NUMBERS)),
    ("i32", "pause return v2", Returns(&[-7])),
    ("nothing", "breakpoint return -", stops!(Stop::Breakpoint)),
    // Vectors.
    ("i32x3", "v7: i32x3 = splat v2 return v7", Returns(&[-7, -7, -7])),
    ("i32", "v7: i32 = lane v5 1 return v7", Returns(&[-2])),
    ("i32", "v7: i32 = lane_at v5 v1 return v7", Returns(&[4])),
    ("i32x4", "v7: i32x4 = set_lane v5 v2 2 return v7", Returns(&[1, -2, -7, 4])),
    ("i32x4", "v7: i32x4 = set_lane_at v5 v2 v1 return v7", Returns(&[1, -2, 3, -7])),
    ("i32x3", "v7: i32x4 = neg v5 v8: i32x3 = shuffle v5 v7 {0 5 3} return v8", Returns(&[1, 2, 4])),
    ("i8", "v7: i8 = lane_bits v5 return v7", Returns(&[0b0010])),
    ("i32x4", "v7: i8 = const 5 v8: i32x4 = lanes_of_bits v7 return v8", Returns(&[-1, 0, -1, 0])),
    ("i32", "v7: i32 = reduce_add v5 return v7", Returns(&[6])),
    ("i32", "v7: i32 = reduce_mul v5 return v7", Returns(&[-24])),
    ("i32", "v7: i32 = reduce_and v5 return v7", Returns(&[0])),
    ("i32", "v7: i32 = reduce_or v5 return v7", Returns(&[-1])),
    ("i32", "v7: i32 = reduce_xor v5 return v7", Returns(&[-8])),
    ("i32", "v7: i32 = reduce_min.signed v5 return v7", Returns(&[-2])),
    ("i32", "v7: i32 = reduce_max.signed v5 return v7", Returns(&[4])),
    ("i32", "v7: i32 = reduce_max v5 return v7", Returns(&[-2])),
    ("f64", "v7: f64x3 = splat v4 v8: f64 = reduce_float_add v4 v7 return v8", Returns(&[f(10.0)])),
    ("f64", "v7: f64x3 = splat v4 v8: f64 = reduce_float_mul v4 v7 return v8", Returns(&[f(39.0625)])),
    ("f64", "v7: f64x4 = int_to_float.signed v5 v8: f64 = reduce_float_min v7 return v8", Returns(&[f(-2.0)])),
    ("f64", "v7: f64x4 = int_to_float.signed v5 v8: f64 = reduce_float_max v7 return v8", Returns(&[f(4.0)])),
    (
        "i32x4",
        "v7: i8 = const 5 v8: i32x4 = lanes_of_bits v7 v9: i32x4 = load_lanes v6 v8 v5 a0 return v9",
        Returns(&[0x0403_0201, -2, 0x0c0b_0a09, 4]),
    ),
    // Without a lane, nobody looks at the address.
    (
        "i32x4",
        "v7: address = const 1 v8: i8 = const 0 v9: i32x4 = lanes_of_bits v8 v10: i32x4 = load_lanes v7 v9 v5 a0
        store_lanes v7 v5 v9 a0 return v10",
        Returns(&NUMBERS),
    ),
    (
        "i32x4",
        "v7: i8 = const 5 v8: i32x4 = lanes_of_bits v7 store_lanes v0 v5 v8 a0 v10: i32x4 = load v0 +0 a0 - return v10",
        Returns(&[1, 0, 3, 0]),
    ),
    (
        "i8x2",
        "v7: addressx2 = splat v6 v8: i64x2 = undefined v9: i64 = const 5 v10: i64x2 = set_lane v8 v9 0
        v11: i64x2 = set_lane v10 v1 1 v12: addressx2 = index v7 v11 1 +0 v13: i8 = const 3 v14: i8x2 = lanes_of_bits v13
        v15: i8x2 = undefined v16: i8x2 = gather v12 v14 v15 a0 return v16",
        Returns(&[6, 4]),
    ),
    (
        "i64",
        "v7: addressx2 = splat v0 v8: i64x2 = undefined v9: i64 = const 5 v10: i64x2 = set_lane v8 v9 0
        v11: i64x2 = set_lane v10 v1 1 v12: addressx2 = index v7 v11 1 +0 v13: i8 = const 1 v14: i8x2 = lanes_of_bits v13
        v15: i8x2 = splat v13 scatter v12 v15 v14 a0 v17: i64 = load v0 +0 a0 - return v17",
        Returns(&[1 << 40]),
    ),
    // Where the block ends.
    ("i32", "jump b1(v2) b1: v8: i32 = param 0 return v8", Returns(&[-7])),
    ("i32", "branch v3 b1() b2() b1: return v2 b2: unreachable", Returns(&[-7])),
    ("i32", "switch v2 [3 b1() 4294967289 b2()] b1() b1: unreachable b2: return v2", Returns(&[-7])),
    ("i32", "switch v2 [3 b1()] b2() b1: unreachable b2: return v2", Returns(&[-7])),
    ("nothing", "return -", Returns(&[])),
    ("i32", "tail_call l0 (v2) rust(i32) -> i32", Returns(&[-14])),
    ("i32", "v7: address = link l0 +0 tail_call_address v7 (v2) rust(i32) -> i32", Returns(&[-14])),
    ("nothing", "call.cleans l5 () rust() -> nothing b1() return - b1 cleanup: resume", Unwinds),
    ("nothing", "abort", stops!(Stop::Aborted)),
    ("nothing", "unreachable", stops!(Stop::Undefined(_))),
];

/// The same for what an atomic operation leaves behind if -7 was there, with a 3 or with another -7.
const UPDATES: &[(&str, i128)] = &[
    ("atomic_add.relaxed", -4),
    ("atomic_sub.acquire", -10),
    ("atomic_and.release", 1),
    ("atomic_nand.acquire_release", -2),
    ("atomic_or.sequential", -5),
    ("atomic_xor.sequential", -6),
    ("atomic_min.sequential", 3),
    ("atomic_min.signed.sequential", -7),
    ("atomic_max.sequential", -7),
    ("atomic_max.signed.sequential", 3),
];

/// A new operation has to come here as well.
#[test]
fn every_operation_gives_what_it_should() {
    let mut bodies = Vec::new();
    for (result, insts, expected) in EXAMPLES {
        bodies.push(check(result, insts, expected, Numbers::Visible));
    }
    for (update, new) in UPDATES {
        let insts = format!(
            "store v0 v2 a0 +0 v8: i32 = const 3 v9: i32 = {update} v0 v8 a0 v10: i32 = load v0 +0 a0 -
            v11: i32 = const {} v12: bool = eq v9 v2 v13: bool = eq v10 v11 v14: bool = and v12 v13 return v14",
            *new as u32
        );
        bodies.push(check("bool", &insts, &Returns(&[1]), Numbers::Visible));
    }
    let missing: Vec<_> = Op::ALL
        .iter()
        .filter(|op| op.row().at == Where::Both)
        .filter(|op| !bodies.iter().any(|body| body.insts.iter().any(|inst| inst.op == **op)))
        .collect();
    assert!(missing.is_empty(), "operations without an example: {missing:?}");
}

/// What must not give a value, beside the arithmetic in `numbers.rs`.
const FAILURES: &[(&str, Expected)] = &[
    // Addresses.
    ("v7: address = offset.in_bounds v6 +17 return -", stops!(Stop::Memory(Error::Outside { bytes: 17, .. }))),
    ("v7: address = offset.in_bounds v6 -1 return -", stops!(Stop::Memory(Error::Outside { bytes: -1, .. }))),
    ("v7: address = index.in_bounds v6 v1 6 +0 return -", stops!(Stop::Memory(Error::Outside { bytes: 18, .. }))),
    (
        "v7: i64 = const 4611686018427387904 v8: address = index.in_bounds v6 v7 2 +0 return -",
        stops!(Stop::Undefined(_)),
    ),
    ("v7: address = const 8 v8: address = offset.in_bounds v7 +1 return -", {
        stops!(Stop::Memory(Error::NoObject { number: 8 }))
    }),
    ("v7: i64 = distance v0 v6 return -", stops!(Stop::Memory(Error::Unrelated))),
    ("v7: address = offset v6 +17 v8: i64 = distance v7 v6 return -", stops!(Stop::Memory(Error::Unrelated))),
    ("v7: address = link l9 +4 v8: i64 = entry v7 0 return -", {
        stops!(Stop::Memory(Error::Misaligned { has: 4, needs: 8 }))
    }),
    ("v7: address = link l9 +0 v8: i64 = entry v7 3 return -", stops!(Stop::Memory(Error::Outside { .. }))),
    // Nobody exposed the object, or it is only a number.
    ("v7: i64 = number v6 v8: address = from_exposed v7 v9: i8 = load v8 +0 a0 - return -", {
        stops!(Stop::Memory(Error::NoObject { .. }))
    }),
    ("v7: i64 = expose v6 v8: address = bits v7 v9: i8 = load v8 +0 a0 - return -", {
        stops!(Stop::Memory(Error::NoObject { .. }))
    }),
    // Loads.
    ("v7: address = const 0 v8: i8 = load v7 +0 a0 - return -", {
        stops!(Stop::Memory(Error::NoObject { number: 0 }))
    }),
    ("v7: i8 = load v6 +16 a0 - return -", stops!(Stop::Memory(Error::Outside { offset: 16, bytes: 1, .. }))),
    ("v7: i8 = load v6 -1 a0 - return -", stops!(Stop::Memory(Error::Outside { offset: -1, .. }))),
    ("v7: i8x4 = load.align1 v6 +13 a0 - return -", stops!(Stop::Memory(Error::Outside { offset: 16, .. }))),
    ("v7: i32 = load v6 +2 a0 - return -", stops!(Stop::Memory(Error::Misaligned { has: 2, needs: 4 }))),
    ("v7: i32x4 = load v6 +4 a0 - return -", stops!(Stop::Memory(Error::Misaligned { has: 4, needs: 16 }))),
    ("v7: i8 = load.align32 v0 +16 a0 - return -", stops!(Stop::Memory(Error::Misaligned { .. }))),
    ("v7: address = link l8 +0 v8: i8 = load v7 +0 a0 - return -", stops!(Stop::Memory(Error::NoValue { .. }))),
    ("v7: address = link l0 +0 v8: i8 = load v7 +0 a0 - return -", stops!(Stop::Memory(Error::NotMemory(_)))),
    ("v7: bool = load v6 +1 a0 - return -", stops!(Stop::Undefined(_))),
    ("v7: boolx2 = load v6 +0 a0 - return -", stops!(Stop::Undefined(_))),
    ("v7: i8 = load v6 +4 a0 1..4 return -", stops!(Stop::Undefined(_))),
    ("v7: i8 = load v6 +4 a0 6..4 return -", stops!(Stop::Undefined(_))),
    ("v7: address = load v0 +0 a0 1..18446744073709551615 return -", stops!(Stop::Undefined(_))),
    // Stores.
    ("store v6 v2 a0 +0 return -", stops!(Stop::Memory(Error::ReadOnly(_)))),
    ("store v0 v2 a0 +62 return -", stops!(Stop::Memory(Error::Misaligned { .. }))),
    ("store.align1 v0 v2 a0 +62 return -", stops!(Stop::Memory(Error::Outside { offset: 62, bytes: 4, .. }))),
    ("v7: address = const 0 store v7 v2 a0 +0 return -", stops!(Stop::Memory(Error::NoObject { .. }))),
    // Whole pieces of memory.
    ("v7: address = offset v0 +2 copy v0 v7 v1 a0 return -", stops!(Stop::Memory(Error::Overlap))),
    ("copy.align32 v0 v6 v1 a0 return -", stops!(Stop::Memory(Error::Misaligned { .. }))),
    ("v7: i64 = const 17 copy v0 v6 v7 a0 return -", stops!(Stop::Memory(Error::Outside { size: 16, .. }))),
    ("v7: i64 = const 18446744073709551615 move v0 v6 v7 a0 return -", { stops!(Stop::Memory(Error::Outside { .. })) }),
    ("v7: i8 = const 1 fill v6 v7 v1 a0 return -", stops!(Stop::Memory(Error::ReadOnly(_)))),
    ("v7: i8 = const 1 v8: i64 = const 65 fill v0 v7 v8 a0 return -", stops!(Stop::Memory(Error::Outside { .. }))),
    ("v7: address = link l8 +0 v8: i32 = compare_bytes v6 v7 v1 a0 return -", {
        stops!(Stop::Memory(Error::NoValue { .. }))
    }),
    // Atomic operations.
    ("v7: address = offset v0 +2 v8: i32 = atomic_load.relaxed v7 a0 return -", {
        stops!(Stop::Memory(Error::Misaligned { has: 2, needs: 4 }))
    }),
    (
        "v7: address = offset v0 +2 atomic_store.relaxed v7 v2 a0 return -",
        stops!(Stop::Memory(Error::Misaligned { .. })),
    ),
    ("atomic_store.relaxed v6 v2 a0 return -", stops!(Stop::Memory(Error::ReadOnly(_)))),
    ("v7: i32 = atomic_add.relaxed v6 v2 a0 return -", stops!(Stop::Memory(Error::ReadOnly(_)))),
    ("v7: i32 = atomic_swap.relaxed v6 v2 a0 return -", stops!(Stop::Memory(Error::ReadOnly(_)))),
    ("v7: address = link l8 +0 v8: i32 = atomic_xor.relaxed v7 v2 a0 return -", {
        stops!(Stop::Memory(Error::NoValue { .. }))
    }),
    (
        "v7: address = link l8 +0 v8: i32+bool = atomic_compare_swap.relaxed.or_relaxed v7 v2 v2 a0 return -",
        stops!(Stop::Memory(Error::NoValue { .. })),
    ),
    // Slots: before they have room, after it, and without what was in there before.
    ("v7: address = slot s0 +0 store v7 v2 a0 +0 live s0 return -", stops!(Stop::Memory(Error::Freed(_)))),
    ("live s0 v8: address = slot s0 +0 store v8 v2 a0 +0 dead s0 v11: i32 = load v8 +0 a0 - return -", {
        stops!(Stop::Memory(Error::Freed(_)))
    }),
    (
        "live s0 v8: address = slot s0 +0 store v8 v2 a0 +0 dead s0 live s0 v12: i32 = load v8 +0 a0 - return -",
        stops!(Stop::Memory(Error::NoValue { .. })),
    ),
    ("v7: address = slot s1 +0 v8: i32 = load v7 +0 a0 - return -", stops!(Stop::Memory(Error::NoValue { .. }))),
    // Hints and lanes.
    ("v7: bool = const 0 assume v7 return -", stops!(Stop::Undefined(_))),
    ("v7: i64 = const 4 v8: i32 = lane_at v5 v7 return -", stops!(Stop::Undefined(_))),
    ("v7: i8 = const 255 v8: i32x4 = set_lane_at v5 v2 v7 return -", stops!(Stop::Undefined(_))),
    ("v7: i32x4 = select v5 v5 v5 return -", stops!(Stop::Undefined(_))),
    ("v7: i32x4 = load_lanes v6 v5 v5 a0 return -", stops!(Stop::Undefined(_))),
    ("store_lanes v0 v5 v5 a0 return -", stops!(Stop::Undefined(_))),
    (
        "v7: i8 = const 8 v8: i32x4 = lanes_of_bits v7 v9: address = offset v0 +56 store_lanes.align4 v9 v5 v8 a0 return -",
        stops!(Stop::Memory(Error::Outside { offset: 68, .. })),
    ),
    (
        "v7: i8 = const 1 v8: i32x4 = lanes_of_bits v7 v9: address = offset v0 +4 v10: i32x4 = load_lanes v9 v8 v5 a0 return -",
        stops!(Stop::Memory(Error::Misaligned { has: 4, needs: 16 })),
    ),
    (
        "v7: i8 = const 2 v8: i32x4 = lanes_of_bits v7 v9: address = const 4 v10: addressx4 = splat v9
        v11: i32x4 = gather v10 v8 v5 a0 return -",
        stops!(Stop::Memory(Error::NoObject { number: 4 })),
    ),
    (
        "v7: i8 = const 2 v8: i32x4 = lanes_of_bits v7 v9: address = offset v0 +2 v10: addressx4 = splat v9
        scatter v10 v5 v8 a0 return -",
        stops!(Stop::Memory(Error::Misaligned { has: 2, needs: 4 })),
    ),
    // Calls of something else than was said.
    ("v7: address = const 0 call_address.leaves v7 () rust() -> nothing - return -", stops!(Stop::Undefined(_))),
    ("call_address.leaves v6 () rust() -> nothing - return -", stops!(Stop::Undefined(_))),
    ("v7: address = link l0 +1 call_address.leaves v7 () rust() -> nothing - return -", stops!(Stop::Undefined(_))),
    ("v7: i32 = call.leaves l0 () rust() -> i32 - return -", stops!(Stop::Undefined(_))),
    ("v7: i32 = call.leaves l0 (v1) rust(i64) -> i32 - return -", stops!(Stop::Undefined(_))),
    ("v7: i64 = call.leaves l0 (v2) rust(i32) -> i64 - return -", stops!(Stop::Undefined(_))),
    ("v7: i32 = call.leaves l0 (v2) c(i32) -> i32 - return -", stops!(Stop::Undefined(_))),
    ("call.leaves.no_return l4 () rust() -> nothing - return -", stops!(Stop::Undefined(_))),
    ("call.never l5 () rust() -> nothing - return -", stops!(Stop::Undefined(_))),
    ("call.aborts l5 () rust() -> nothing - return -", stops!(Stop::Aborted)),
    // A failed check calls something that returns.
    ("v7: bool = const 0 check.leaves v7 panic(l4 l6 0) - return -", stops!(Stop::Undefined(_))),
    (
        "v7: address = link l2 +0 v8: address = link l5 +0 v9: bool = catch v7 v0 v8 return -",
        stops!(Stop::Undefined(_)),
    ),
];

#[test]
fn what_is_undefined_never_gives_a_value() {
    for (insts, expected) in FAILURES {
        check("nothing", insts, expected, Numbers::Visible);
    }
}

/// Whoever computes with a value, or decides something by it, needs one. Moving it around does not.
#[test]
fn nobody_computes_with_nothing() {
    for (ty, inst) in [
        ("i32", "v8: i32 = add v7 v2"),
        ("i32", "v8: i32 = shl v2 v7"),
        ("i32", "v8: i32 = and v2 v7"),
        ("i32", "v8: i32 = neg v7"),
        ("i32", "v8: i32 = count_ones v7"),
        ("i32", "v8: i32+bool = mul_over v7 v2"),
        ("i32", "v8: i32+i32 = mul_wide v2 v2 v2 v7"),
        ("i32", "v8: bool = eq v7 v7"),
        ("i32", "v8: i8 = compare v7 v2"),
        ("i32", "v8: i64 = extend v7"),
        ("i32", "v8: i8 = truncate v7"),
        ("i32", "v8: f32 = int_to_float v7"),
        ("i32", "v8: i32 = check_add.leaves v7 v2 panic(l5 l6 0) -"),
        ("i32", "v8: i32 = atomic_add.relaxed v0 v7 a0"),
        ("i32", "atomic_store.relaxed v0 v7 a0"),
        ("i32", "switch v7 [1 b1()] b1() b1:"),
        ("i64", "v8: address = index v0 v7 1 +0"),
        ("i64", "check_index.leaves v1 v7 panic(l5 l6 0) -"),
        ("i64", "copy v0 v6 v7 a0"),
        ("i64", "v8: i32 = lane_at v5 v7"),
        ("bool", "v8: i32 = select v7 v2 v2"),
        ("bool", "branch v7 b1() b1() b1:"),
        ("bool", "check.leaves v7 panic(l5 l6 0) -"),
        ("bool", "assume v7"),
        ("bool", "v8: bool = not v7"),
        ("f64", "v8: f64 = float_add v4 v7"),
        ("f64", "v8: f64 = float_neg v7"),
        ("f64", "v8: bool = float_lt v7 v4"),
        ("f64", "v8: i32 = float_to_int v7"),
        ("i32x4", "v8: i32x4 = mul v5 v7"),
        ("i32x4", "v8: i32 = reduce_add v7"),
        ("i32x4", "v8: i8 = lane_bits v7"),
        ("i32x4", "v8: i32x4 = select v7 v5 v5"),
        ("address", "v8: address = offset v7 +1"),
        ("address", "v8: i64 = number v7"),
        ("address", "v8: i32 = load v7 +0 a0 -"),
        ("address", "store v7 v2 a0 +0"),
        ("address", "call_address.leaves v7 () rust() -> nothing -"),
    ] {
        check("nothing", &format!("v7: {ty} = undefined {inst} return -"), &stops!(Stop::NoValue), Numbers::Visible);
    }
    for (result, insts, expected) in [
        ("i32", "v8: i32x2 = splat v7 v9: i32x2 = set_lane v8 v2 1 v10: i32 = lane v9 1 return v10", Returns(&[-7])),
        ("i32", "v8: i32 = opaque v7 store v0 v8 a0 +0 return v2", Returns(&[-7])),
        ("i32", "v8: i32 = call.leaves l0 (v2) rust(i32) -> i32 - jump b1(v7) b1: v10: i32 = param 0 return v8", {
            Returns(&[-14])
        }),
        ("i32", "v8: i32x4 = set_lane v5 v7 0 v9: i32x2 = shuffle v8 v8 {1 2} v10: i32 = reduce_add v9 return v10", {
            Returns(&[1])
        }),
        // The other half has a value.
        (
            "i32",
            "v8: i32x2 = splat v7 v9: i32x2 = set_lane v8 v2 0 v10: i64 = bits v9 v11: i32x2 = bits v10 v12: i32 = lane v11 0 return v12",
            { Returns(&[-7]) },
        ),
    ] {
        check(result, &format!("v7: i32 = undefined {insts}"), &expected, Numbers::Visible);
    }
}

/// While a constant is computed, addresses have no numbers.
#[test]
fn hidden_numbers_stay_hidden() {
    for (result, insts, expected) in [
        ("i64", "v7: i64 = number v6 return v7", stops!(Stop::Memory(Error::HiddenNumber))),
        ("i64", "v7: i64 = expose v6 return v7", stops!(Stop::Memory(Error::HiddenNumber))),
        ("i64", "v7: i64 = bits v6 return v7", stops!(Stop::Memory(Error::HiddenNumber))),
        ("bool", "v7: bool = lt v6 v0 return v7", stops!(Stop::Memory(Error::HiddenNumber))),
        ("i64", "store v0 v6 a0 +0 v8: i64 = load v0 +0 a0 - return v8", stops!(Stop::Memory(Error::HiddenNumber))),
        ("i64", "v7: i64 = const 15 v8: address = mask_address v6 v7 return v7", {
            stops!(Stop::Memory(Error::HiddenNumber))
        }),
        // What is known without them.
        ("bool", "v7: address = const 0 v8: bool = eq v6 v7 return v8", Returns(&[0])),
        ("bool", "v7: address = offset v6 +1 v8: bool = eq v6 v7 return v8", Returns(&[0])),
        ("i64", "v7: address = offset v6 +9 v8: i64 = distance v7 v6 return v8", Returns(&[9])),
        ("i32", "v7: i32 = load v6 +4 a0 - return v7", Returns(&[0x0807_0605])),
        ("i32", "v7: i64 = const 16 check_aligned.leaves v6 v7 panic(l5 l6 0) - return v2", Returns(&[-7])),
        (
            "i8",
            "store v0 v6 a0 +0 v8: address = load v0 +0 a0 1..18446744073709551615 v9: i8 = load v8 +0 a0 - return v9",
            { Returns(&[1]) },
        ),
    ] {
        check(result, insts, &expected, Numbers::Hidden);
    }
}
