//! Arithmetic against the processor's own: all pairs of numbers at 8 bits, and samples at all other widths.
//!
//! Whatever is defined is computed in vectors, many samples at once, and some of it once more as scalars. What is
//! undefined has to stop the program, one sample at a time.

use std::hint::black_box;

use frc_sinew::interpret::memory::{Numbers, Piece};
use frc_sinew::interpret::{End, Machine};
use frc_sinew::ops::{Flags, Op};
use frc_sinew::*;

use crate::support::{Random, seeds};
use crate::world::{Few, machine};

/// What the processor computes, or nothing if that is undefined. The second number is only used for tuples.
type Native = fn([u128; 4]) -> Option<[u128; 2]>;

struct Case {
    op: Op,
    flags: Flags,
    operands: Vec<Type>,
    result: Type,
    native: Native,
}

const LANES: usize = 256;

fn one(number: u128) -> Option<[u128; 2]> {
    Some([number, 0])
}

fn is_comparison(op: Op) -> bool {
    matches!(op, Op::Eq | Op::Ne | Op::Lt | Op::Le | Op::FloatEq | Op::FloatNe | Op::FloatLt | Op::FloatLe)
}

impl Case {
    fn name(&self) -> String {
        let operands: Vec<_> = self.operands.iter().map(Type::to_string).collect();
        format!("{} {:?} ({}) -> {}", self.op.row().name, self.flags, operands.join(" "), self.result)
    }

    /// Whether there is such an operation on vectors.
    fn has_lanes(&self) -> bool {
        // Only a scalar `bool` may be made from a byte, or become one.
        let is_bool = self.operands[0] == Type::BOOL || self.op == Op::Truncate && self.result == Type::BOOL;
        self.result.as_scalar().is_some() && self.op != Op::Compare && !is_bool
    }

    /// The operation alone, on scalars or on vectors.
    fn body(&self, lanes: Option<u32>) -> Body {
        let shape = |ty: Type| match (lanes, ty.as_scalar()) {
            (Some(lanes), Some(of)) => Type::vector(of, lanes),
            _ => ty,
        };
        let operands: Vec<_> = self.operands.iter().map(|ty| shape(*ty)).collect();
        let result = match operands[0].lane() {
            Some(of) if lanes.is_some() && is_comparison(self.op) => {
                operands[0].with_lane(Scalar::int(of.bytes()).expect("an integer of this size"))
            }
            _ => shape(self.result),
        };
        let mut builder = Builder::new(State::Concrete);
        let block = builder.block(false);
        builder.enter(block);
        let mut words = [0; 4];
        for (word, ty) in words.iter_mut().zip(&operands) {
            *word = builder.param(*ty).0;
        }
        let params = operands.iter().map(|ty| (*ty, Pass::Plain)).collect();
        let signature =
            SignatureData { convention: Convention::Rust, variadic: None, result: (result, Pass::Plain), params };
        builder.called_as(&signature, false);
        let value = builder.push(self.op, self.flags, result, words);
        builder.give_back(Some(value));
        builder.finish()
    }

    /// Compares all samples. Gives how many were defined, and how many were not.
    fn compare(&self, samples: impl Iterator<Item = [u128; 4]>) -> (usize, usize) {
        let mut bodies = vec![self.body(None)];
        if self.has_lanes() {
            bodies.push(self.body(Some(LANES as u32)));
            bodies.push(by_lane(&bodies[1], |_, _| false).expect("it works on vectors"));
        }
        let mut machine = machine(bodies, Numbers::Visible);
        let mut waiting = Vec::with_capacity(LANES);
        let (mut defined, mut undefined) = (0, 0);
        for sample in samples {
            let expected = (self.native)(black_box(sample));
            match expected {
                Some(expected) => {
                    // The scalar has a way of its own through the program, so some samples take both.
                    if !self.has_lanes() || defined % 61 == 0 {
                        self.compare_one(&mut machine, sample, Some(expected));
                    }
                    waiting.push((sample, expected[0]));
                    defined += 1;
                }
                None => {
                    self.compare_one(&mut machine, sample, None);
                    undefined += 1;
                }
            }
            if waiting.len() == LANES {
                self.compare_lanes(&mut machine, &waiting);
                waiting.clear();
            }
        }
        if let Some(last) = waiting.last().copied() {
            waiting.resize(LANES, last);
            self.compare_lanes(&mut machine, &waiting);
        }
        (defined, undefined)
    }

    fn compare_one(&self, machine: &mut Machine<Few>, sample: [u128; 4], expected: Option<[u128; 2]>) {
        let args: Vec<_> = sample[..self.operands.len()].iter().map(|number| Piece::number(*number)).collect();
        match (machine.run(0, &args), expected) {
            (Ok(End::Returned(pieces)), Some(expected)) => {
                let expected = expected.map(Piece::number);
                assert_eq!(pieces, expected[..pieces.len()], "{} of {:#x?}", self.name(), &sample[..args.len()]);
            }
            (Err(failure), None) if failure.stop.is_undefined() => {}
            (result, expected) => {
                panic!("{} of {:#x?} gives {result:?} instead of {expected:?}", self.name(), &sample[..args.len()])
            }
        }
    }

    fn compare_lanes(&self, machine: &mut Machine<Few>, samples: &[([u128; 4], u128)]) {
        if !self.has_lanes() {
            return;
        }
        let args: Vec<_> = (0..self.operands.len())
            .flat_map(|n| samples.iter().map(move |(sample, _)| Piece::number(sample[n])))
            .collect();
        // At once, and lane by lane.
        for body in [1, 2] {
            let Ok(End::Returned(pieces)) = machine.run(body, &args) else {
                panic!("{} on vectors does not return", self.name())
            };
            assert_eq!(pieces.len(), samples.len());
            let yes = if is_comparison(self.op) { u128::MAX >> (128 - 8 * self.size(0)) } else { 1 };
            for (piece, (sample, expected)) in pieces.iter().zip(samples) {
                let expected = if is_comparison(self.op) { expected * yes } else { *expected };
                let sample = &sample[..self.operands.len()];
                assert_eq!(*piece, Piece::number(expected), "{} of {sample:#x?} in a vector", self.name());
            }
        }
    }

    fn size(&self, operand: usize) -> u64 {
        self.operands[operand].bytes().expect("a scalar")
    }
}

// ---------------------------------------------------------------- samples

/// How many samples of each operation to compare.
fn count() -> usize {
    std::env::var("FRC_SAMPLES").map_or(4096, |count| count.parse().expect("FRC_SAMPLES is a number"))
}

/// Any 128 bits.
fn wide(random: &mut Random) -> u128 {
    (0..4).fold(0, |bits, _| bits << 32 | random.below(1 << 32) as u128)
}

/// An integer of one of the kinds that are likely to matter.
fn some_int(random: &mut Random, bits: u32) -> u128 {
    let number = match random.below(8) {
        0 => random.below(4) as u128,
        1 => (random.below(4) as u128).wrapping_neg(),
        // Around a power of two, which includes the limits of the type.
        2 => (1_u128 << random.below(bits as usize)).wrapping_add(random.below(3) as u128).wrapping_sub(1),
        3 => (1_u128 << (bits - 1)).wrapping_add(random.below(3) as u128).wrapping_sub(1),
        // The numbers by which one can shift, and some more.
        4 => random.below(bits as usize + 3) as u128,
        // Few or many bits.
        5 | 6 => wide(random) >> random.below(128),
        _ => wide(random),
    };
    number & u128::MAX >> (128 - bits)
}

/// The same for floats, whose fraction has so many bits.
fn some_float(random: &mut Random, bits: u32, fraction: u32) -> u128 {
    let sign = 1 << (bits - 1);
    let infinity = (sign - 1) >> fraction << fraction;
    let bias = infinity >> 1 >> fraction << fraction;
    let middle = 1 << (fraction - 1);
    let around = |random: &mut Random, middle: u128| middle + random.below(5) as u128 - 2;
    let float = match random.below(10) {
        0 => random.one(&[0, 1, middle, 1 << fraction, infinity, infinity | middle, infinity | 1, bias]),
        // Largest and smallest ones of both kinds.
        1 => {
            let edge = random.one(&[2, 1 << fraction, infinity - 2, infinity + 2]);
            around(random, edge)
        }
        // Integers and halves, small and around the size from which on there are no halves.
        2 => {
            let exponent = random.one(&[0, 1, 2, fraction - 2, fraction - 1, fraction, fraction + 1]);
            let half = (1_u128 << fraction) >> exponent.min(fraction) >> 1;
            bias + (u128::from(exponent) << fraction) + random.below(8) as u128 * half % (1 << fraction)
        }
        // Around one, so that sums cancel out and products need rounding.
        3..=6 => {
            let exponent = random.below(2 * fraction as usize + 8) as u128;
            let first = (bias >> fraction).saturating_sub(u128::from(fraction) + 4);
            let tail =
                if random.below(2) == 0 { wide(random) } else { wide(random) << random.below(fraction as usize) };
            ((first + exponent) << fraction | tail & ((1 << fraction) - 1)).min(infinity - 1)
        }
        // Tiny ones, whose first bit is not set.
        7 => wide(random) & ((1 << fraction) - 1) >> random.below(fraction as usize),
        _ => wide(random) & (sign - 1),
    };
    if random.below(2) == 0 { float } else { float | sign }
}

fn some(random: &mut Random, of: Scalar) -> u128 {
    match of {
        Scalar::Bool => random.below(2) as u128,
        Scalar::F16 => some_float(random, 16, 10),
        Scalar::F32 => some_float(random, 32, 23),
        Scalar::F64 => some_float(random, 64, 52),
        Scalar::F128 => some_float(random, 128, 112),
        _ => some_int(random, 8 * of.bytes() as u32),
    }
}

fn compare_samples(cases: &[Case]) {
    let (mut defined, mut undefined) = (0, 0);
    for (case, seed) in cases.iter().zip(seeds(cases.len() as u64)) {
        let mut random = Random(seed);
        let of: Vec<_> = case.operands.iter().map(|ty| ty.as_scalar().expect("a scalar")).collect();
        let samples = (0..count()).map(|_| {
            let mut sample = [0; 4];
            for (number, of) in sample.iter_mut().zip(&of) {
                *number = some(&mut random, *of);
            }
            // Numbers that are nearly the same are rare otherwise.
            if of.len() > 1 && of[0] == of[1] && random.below(8) == 0 {
                sample[1] = sample[0] ^ random.below(4) as u128 & mask(of[0]);
            }
            sample
        });
        let found = case.compare(samples);
        assert!(found.0 > 0, "no sample of {} is defined", case.name());
        (defined, undefined) = (defined + found.0, undefined + found.1);
    }
    println!("{} operations, {defined} defined samples and {undefined} undefined ones", cases.len());
}

// ---------------------------------------------------------------- integers

const NONE: Flags = Flags::NONE;
const SIGNED: Flags = Flags::SIGNED;
const NO_WRAP: Flags = Flags::NO_WRAP;

macro_rules! ints {
    ($u:ident $s:ident $of:ident) => {{
        let ty = Type::scalar(Scalar::$of);
        let over = Type::tuple(&[Scalar::$of, Scalar::Bool]);
        let both = Type::tuple(&[Scalar::$of, Scalar::$of]);
        const BITS: u128 = <$u>::BITS as u128;
        let mut cases = Vec::new();
        let mut case = |op, flags, operands, result, native: Native| {
            cases.push(Case { op, flags, operands: vec![ty; operands], result, native });
        };
        // With and without a sign.
        macro_rules! same {
            ($op:ident $flags:expr, $method:ident) => {
                case(Op::$op, $flags, 2, ty, |[a, b, ..]| one((a as $u).$method(b as $u) as u128));
                case(Op::$op, $flags | SIGNED, 2, ty, |[a, b, ..]| one((a as $s).$method(b as $s) as $u as u128));
            };
        }
        macro_rules! checked {
            ($op:ident $flags:expr, $method:ident) => {
                case(Op::$op, $flags, 2, ty, |[a, b, ..]| one((a as $u).$method(b as $u)? as u128));
                case(Op::$op, $flags | SIGNED, 2, ty, |[a, b, ..]| one((a as $s).$method(b as $s)? as $u as u128));
            };
        }
        macro_rules! over {
            ($op:ident $method:ident) => {
                case(Op::$op, NONE, 2, over, |[a, b, ..]| {
                    let (result, lost) = (a as $u).$method(b as $u);
                    Some([result as u128, lost.into()])
                });
                case(Op::$op, SIGNED, 2, over, |[a, b, ..]| {
                    let (result, lost) = (a as $s).$method(b as $s);
                    Some([result as $u as u128, lost.into()])
                });
            };
        }
        same!(Add NONE, wrapping_add);
        same!(Sub NONE, wrapping_sub);
        same!(Mul NONE, wrapping_mul);
        checked!(Add NO_WRAP, checked_add);
        checked!(Sub NO_WRAP, checked_sub);
        checked!(Mul NO_WRAP, checked_mul);
        checked!(Div NONE, checked_div);
        checked!(Rem NONE, checked_rem);
        over!(AddOver overflowing_add);
        over!(SubOver overflowing_sub);
        over!(MulOver overflowing_mul);
        same!(AddLimited NONE, saturating_add);
        same!(SubLimited NONE, saturating_sub);
        same!(Min NONE, min);
        same!(Max NONE, max);
        case(Op::Div, Flags::EXACT, 2, ty, |[a, b, ..]| {
            let (a, b) = (a as $u, b as $u);
            if a.checked_rem(b)? == 0 { one((a / b) as u128) } else { None }
        });
        case(Op::Div, Flags::EXACT | SIGNED, 2, ty, |[a, b, ..]| {
            let (a, b) = (a as $s, b as $s);
            if a.checked_rem(b)? == 0 { one((a / b) as $u as u128) } else { None }
        });
        case(Op::And, NONE, 2, ty, |[a, b, ..]| one((a as $u & b as $u) as u128));
        case(Op::Or, NONE, 2, ty, |[a, b, ..]| one((a as $u | b as $u) as u128));
        case(Op::Xor, NONE, 2, ty, |[a, b, ..]| one((a as $u ^ b as $u) as u128));
        case(Op::Not, NONE, 1, ty, |[a, ..]| one(!(a as $u) as u128));
        case(Op::Neg, NONE, 1, ty, |[a, ..]| one((a as $u).wrapping_neg() as u128));

        case(Op::Shl, NONE, 2, ty, |[a, b, ..]| one((a as $u).wrapping_shl(b as u32) as u128));
        case(Op::Shr, NONE, 2, ty, |[a, b, ..]| one((a as $u).wrapping_shr(b as u32) as u128));
        case(Op::Shr, SIGNED, 2, ty, |[a, b, ..]| one((a as $s).wrapping_shr(b as u32) as $u as u128));
        case(Op::Shl, NO_WRAP, 2, ty, |[a, b, ..]| if b < BITS { one(((a as $u) << b) as u128) } else { None });
        case(Op::Shr, NO_WRAP | SIGNED, 2, ty, |[a, b, ..]| {
            if b < BITS { one(((a as $s) >> b) as $u as u128) } else { None }
        });
        case(Op::Shr, NO_WRAP | Flags::EXACT, 2, ty, |[a, b, ..]| {
            let shifted = (a as $u).checked_shr(u32::try_from(b).ok()?)?;
            if shifted << b == a as $u { one(shifted as u128) } else { None }
        });
        case(Op::RotateLeft, NONE, 2, ty, |[a, b, ..]| one((a as $u).rotate_left((b % BITS) as u32) as u128));
        case(Op::RotateRight, NONE, 2, ty, |[a, b, ..]| one((a as $u).rotate_right((b % BITS) as u32) as u128));
        case(Op::FunnelLeft, NONE, 3, ty, |[a, b, c, _]| {
            if c < BITS { one((a as $u).funnel_shl(b as $u, c as u32) as u128) } else { None }
        });
        case(Op::FunnelRight, NONE, 3, ty, |[a, b, c, _]| {
            if c < BITS { one((a as $u).funnel_shr(b as $u, c as u32) as u128) } else { None }
        });

        case(Op::MulWide, NONE, 4, both, |[a, b, c, d]| {
            let (low, high) = (a as $u).carrying_mul_add(b as $u, c as $u, d as $u);
            Some([low as u128, high as u128])
        });
        case(Op::MulWide, SIGNED, 4, both, |[a, b, c, d]| {
            let (low, high) = (a as $s).carrying_mul_add(b as $s, c as $s, d as $s);
            Some([low as u128, high as $u as u128])
        });
        case(Op::MulCarryless, NONE, 2, ty, |[a, b, ..]| one((a as $u).carryless_mul(b as $u) as u128));

        case(Op::CountOnes, NONE, 1, ty, |[a, ..]| one((a as $u).count_ones().into()));
        case(Op::LeadingZeros, NONE, 1, ty, |[a, ..]| one((a as $u).leading_zeros().into()));
        case(Op::TrailingZeros, NONE, 1, ty, |[a, ..]| one((a as $u).trailing_zeros().into()));
        case(Op::LeadingZeros, NO_WRAP, 1, ty, |[a, ..]| {
            if a as $u == 0 { None } else { one((a as $u).leading_zeros().into()) }
        });
        case(Op::TrailingZeros, NO_WRAP, 1, ty, |[a, ..]| {
            if a as $u == 0 { None } else { one((a as $u).trailing_zeros().into()) }
        });
        case(Op::SwapBytes, NONE, 1, ty, |[a, ..]| one((a as $u).swap_bytes() as u128));
        case(Op::ReverseBits, NONE, 1, ty, |[a, ..]| one((a as $u).reverse_bits() as u128));

        case(Op::Eq, NONE, 2, Type::BOOL, |[a, b, ..]| one((a as $u == b as $u).into()));
        case(Op::Ne, NONE, 2, Type::BOOL, |[a, b, ..]| one((a as $u != b as $u).into()));
        case(Op::Lt, NONE, 2, Type::BOOL, |[a, b, ..]| one(((a as $u) < b as $u).into()));
        case(Op::Lt, SIGNED, 2, Type::BOOL, |[a, b, ..]| one(((a as $s) < b as $s).into()));
        case(Op::Le, NONE, 2, Type::BOOL, |[a, b, ..]| one((a as $u <= b as $u).into()));
        case(Op::Le, SIGNED, 2, Type::BOOL, |[a, b, ..]| one((a as $s <= b as $s).into()));
        case(Op::Compare, NONE, 2, Type::I8, |[a, b, ..]| one((a as $u).cmp(&(b as $u)) as i8 as u8 as u128));
        case(Op::Compare, SIGNED, 2, Type::I8, |[a, b, ..]| one((a as $s).cmp(&(b as $s)) as i8 as u8 as u128));
        cases
    }};
}

/// All numbers for one operand and all pairs for two. A third and a fourth one take what matters: how far to shift, or
/// the ends of the type.
#[test]
fn integers_of_8_bits_are_those_of_the_processor() {
    let (mut defined, mut undefined) = (0, 0);
    for case in ints!(u8 i8 I8) {
        let some: &[u128] = if case.op == Op::MulWide { &[0, 127, 128, 255] } else { &[0, 1, 2, 5, 7, 8, 255] };
        let rest = |n| if case.operands.len() > n { some } else { &some[..1] };
        let second = if case.operands.len() > 1 { 256 } else { 1 };
        let samples = (0..256).flat_map(|a| (0..second).map(move |b| (a, b)));
        let samples = samples.flat_map(|(a, b)| rest(2).iter().map(move |c| (a, b, *c)));
        let found = case.compare(samples.flat_map(|(a, b, c)| rest(3).iter().map(move |d| [a, b, c, *d])));
        (defined, undefined) = (defined + found.0, undefined + found.1);
    }
    println!("{defined} defined samples and {undefined} undefined ones");
}

#[test]
fn integers_of_16_bits_are_those_of_the_processor() {
    compare_samples(&ints!(u16 i16 I16));
}

#[test]
fn integers_of_32_bits_are_those_of_the_processor() {
    compare_samples(&ints!(u32 i32 I32));
}

#[test]
fn integers_of_64_bits_are_those_of_the_processor() {
    compare_samples(&ints!(u64 i64 I64));
}

#[test]
fn integers_of_128_bits_are_those_of_the_processor() {
    compare_samples(&ints!(u128 i128 I128));
}

#[test]
fn integers_become_larger_and_smaller_as_in_the_processor() {
    let mut cases = Vec::new();
    macro_rules! both_ways {
        ($(($u:ident $s:ident $small:ident) ($wide:ident $large:ident);)+) => {$(
            let (small, large) = (Type::scalar(Scalar::$small), Type::scalar(Scalar::$large));
            let mut case = |op, flags, from, result, native: Native| {
                cases.push(Case { op, flags, operands: vec![from], result, native });
            };
            case(Op::Truncate, NONE, large, small, |[a, ..]| one(a as $wide as $u as u128));
            case(Op::Extend, NONE, small, large, |[a, ..]| one(a as $u as $wide as u128));
            case(Op::Extend, SIGNED, small, large, |[a, ..]| one(a as $s as $wide as u128));
        )+};
    }
    both_ways! {
        (u8 i8 I8) (u16 I16); (u8 i8 I8) (u32 I32); (u8 i8 I8) (u64 I64); (u8 i8 I8) (u128 I128);
        (u16 i16 I16) (u32 I32); (u16 i16 I16) (u64 I64); (u16 i16 I16) (u128 I128);
        (u32 i32 I32) (u64 I64); (u32 i32 I32) (u128 I128);
        (u64 i64 I64) (u128 I128);
    }
    for of in [Type::I8, Type::I16, Type::I32, Type::I64, Type::I128] {
        // A `bool` has no sign, whatever the flag says.
        for flags in [NONE, SIGNED] {
            cases.push(Case {
                op: Op::Extend,
                flags,
                operands: vec![Type::BOOL],
                result: of,
                native: |[a, ..]| one(a),
            });
        }
        cases.push(Case {
            op: Op::Truncate,
            flags: NONE,
            operands: vec![of],
            result: Type::BOOL,
            native: |[a, ..]| one(a & 1),
        });
    }
    compare_samples(&cases);
}

// ---------------------------------------------------------------- floats

/// The bits of a result. The interpreter computes only one NaN. The processor has many, and may take any.
macro_rules! bits {
    ($f:ident $result:expr) => {{
        let result: $f = $result;
        let nan = <$f>::INFINITY.to_bits() as u128 | 1 << (<$f>::MANTISSA_DIGITS - 2);
        one(if result.is_nan() { nan } else { result.to_bits() as u128 })
    }};
}

macro_rules! floats {
    ($f:ident $of:ident) => {{
        let ty = Type::scalar(Scalar::$of);
        let mut cases = Vec::new();
        let mut case = |op, flags, operands, result, native: Native| {
            cases.push(Case { op, flags, operands: vec![ty; operands], result, native });
        };
        macro_rules! result {
            ($result:expr) => {
                bits!($f $result)
            };
        }
        macro_rules! of {
            ($a:ident) => {
                <$f>::from_bits($a as _)
            };
        }
        // Any order, also as if there were neither infinity nor NaN.
        macro_rules! with_flags {
            ($op:ident $operator:tt) => {
                case(Op::$op, NONE, 2, ty, |[a, b, ..]| result!(of!(a) $operator of!(b)));
                case(Op::$op, Flags::ALGEBRAIC, 2, ty, |[a, b, ..]| result!(of!(a) $operator of!(b)));
                case(Op::$op, Flags::FAST, 2, ty, |[a, b, ..]| {
                    let result = of!(a) $operator of!(b);
                    if [of!(a), of!(b), result].iter().all(|float| float.is_finite()) { result!(result) } else { None }
                });
            };
        }
        with_flags!(FloatAdd +);
        with_flags!(FloatSub -);
        with_flags!(FloatMul *);
        with_flags!(FloatDiv /);
        with_flags!(FloatRem %);
        case(Op::FloatNeg, NONE, 1, ty, |[a, ..]| one((-of!(a)).to_bits() as u128));
        case(Op::FloatAbs, NONE, 1, ty, |[a, ..]| one(of!(a).abs().to_bits() as u128));
        case(Op::CopySign, NONE, 2, ty, |[a, b, ..]| one(of!(a).copysign(of!(b)).to_bits() as u128));
        // The number, if one is NaN. Between zeros, the processor may take any, and the interpreter takes -0 as smaller.
        case(Op::FloatMin, NONE, 2, ty, |[a, b, ..]| {
            let (a, b) = (of!(a), of!(b));
            result!(if a.is_nan() { b } else if b.is_nan() { a } else { a.minimum(b) })
        });
        case(Op::FloatMax, NONE, 2, ty, |[a, b, ..]| {
            let (a, b) = (of!(a), of!(b));
            result!(if a.is_nan() { b } else if b.is_nan() { a } else { a.maximum(b) })
        });
        case(Op::FloatMinimum, NONE, 2, ty, |[a, b, ..]| result!(of!(a).minimum(of!(b))));
        case(Op::FloatMaximum, NONE, 2, ty, |[a, b, ..]| result!(of!(a).maximum(of!(b))));
        case(Op::FloatEq, NONE, 2, Type::BOOL, |[a, b, ..]| one((of!(a) == of!(b)).into()));
        case(Op::FloatNe, NONE, 2, Type::BOOL, |[a, b, ..]| one((of!(a) != of!(b)).into()));
        case(Op::FloatLt, NONE, 2, Type::BOOL, |[a, b, ..]| one((of!(a) < of!(b)).into()));
        case(Op::FloatLe, NONE, 2, Type::BOOL, |[a, b, ..]| one((of!(a) <= of!(b)).into()));

        // To integers and back.
        macro_rules! int {
            ($u:ident $s:ident $int:ident) => {
                let int = Type::scalar(Scalar::$int);
                let mut case = |op, flags, from, result, native: Native| {
                    cases.push(Case { op, flags, operands: vec![from], result, native });
                };
                case(Op::IntToFloat, NONE, int, ty, |[a, ..]| result!(a as $u as $f));
                case(Op::IntToFloat, SIGNED, int, ty, |[a, ..]| result!(a as $s as $f));
                case(Op::FloatToInt, NONE, ty, int, |[a, ..]| one(of!(a) as $u as u128));
                case(Op::FloatToInt, SIGNED, ty, int, |[a, ..]| one(of!(a) as $s as $u as u128));
                // One more than the largest number of the type is a power of two, or infinity if the float is too small.
                case(Op::FloatToInt, NO_WRAP, ty, int, |[a, ..]| {
                    let end = <$s>::MIN as $f * -2.0;
                    if of!(a) > -1.0 && of!(a) < end { one(of!(a) as $u as u128) } else { None }
                });
                case(Op::FloatToInt, NO_WRAP | SIGNED, ty, int, |[a, ..]| {
                    let first = <$s>::MIN as $f;
                    // Floats between the first number and the one before it are cut to the first one.
                    let fits = of!(a) >= first || of!(a) > first - 1.0;
                    if fits && of!(a) < -first && of!(a).is_finite() { one(of!(a) as $s as $u as u128) } else { None }
                });
            };
        }
        int!(u8 i8 I8);
        int!(u16 i16 I16);
        int!(u32 i32 I32);
        int!(u64 i64 I64);
        int!(u128 i128 I128);
        cases
    }};
}

/// What needs the library of the platform, which does not have all of it for every type.
macro_rules! library {
    ($f:ident $of:ident) => {{
        let ty = Type::scalar(Scalar::$of);
        let mut cases = Vec::new();
        let mut case = |op, flags, operands, native: Native| {
            cases.push(Case { op, flags, operands: vec![ty; operands], result: ty, native });
        };
        case(Op::Sqrt, NONE, 1, |[a, ..]| bits!($f <$f>::from_bits(a as _).sqrt()));
        for op in [Op::MulAdd, Op::MulAddRelaxed] {
            case(op, NONE, 3, |[a, b, c, _]| {
                bits!($f <$f>::from_bits(a as _).mul_add(<$f>::from_bits(b as _), <$f>::from_bits(c as _)))
            });
        }
        case(Op::Floor, NONE, 1, |[a, ..]| bits!($f <$f>::from_bits(a as _).floor()));
        case(Op::Ceil, NONE, 1, |[a, ..]| bits!($f <$f>::from_bits(a as _).ceil()));
        case(Op::Trunc, NONE, 1, |[a, ..]| bits!($f <$f>::from_bits(a as _).trunc()));
        case(Op::Round, NONE, 1, |[a, ..]| bits!($f <$f>::from_bits(a as _).round()));
        case(Op::RoundEven, NONE, 1, |[a, ..]| bits!($f <$f>::from_bits(a as _).round_ties_even()));
        cases
    }};
}

#[test]
fn floats_of_32_bits_are_those_of_the_processor() {
    compare_samples(&floats!(f32 F32));
    compare_samples(&library!(f32 F32));
}

#[test]
fn floats_of_64_bits_are_those_of_the_processor() {
    compare_samples(&floats!(f64 F64));
    compare_samples(&library!(f64 F64));
}

/// The processor computes these with `f32`, or the compiler's library does.
#[test]
fn floats_of_16_bits_are_those_of_the_library() {
    compare_samples(&floats!(f16 F16));
    compare_samples(&library!(f16 F16));
}

/// These are computed with integers by the libraries of the compiler and of Linux, which are other people's programs.
/// macOS has no functions for them.
#[test]
#[cfg(target_os = "linux")]
fn floats_of_128_bits_are_those_of_the_library() {
    compare_samples(&floats!(f128 F128));
    compare_samples(&library!(f128 F128));
}

#[test]
#[cfg(target_os = "linux")]
fn floats_become_larger_and_smaller_as_in_the_processor() {
    let mut cases = Vec::new();
    macro_rules! pairs {
        ($(($from:ident $a:ident) ($to:ident $b:ident);)+) => {$(
            cases.push(Case {
                op: Op::FloatToFloat,
                flags: NONE,
                operands: vec![Type::scalar(Scalar::$a)],
                result: Type::scalar(Scalar::$b),
                native: |[a, ..]| bits!($to <$from>::from_bits(a as _) as $to),
            });
        )+};
    }
    pairs! {
        (f16 F16) (f32 F32); (f16 F16) (f64 F64); (f16 F16) (f128 F128);
        (f32 F32) (f16 F16); (f32 F32) (f64 F64); (f32 F32) (f128 F128);
        (f64 F64) (f16 F16); (f64 F64) (f32 F32); (f64 F64) (f128 F128);
        (f128 F128) (f16 F16); (f128 F128) (f32 F32); (f128 F128) (f64 F64);
    }
    compare_samples(&cases);
}
