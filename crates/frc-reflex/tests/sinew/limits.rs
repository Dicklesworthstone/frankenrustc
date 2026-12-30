//! One operation at a time, at the limits of its types: with arguments, with a number in the code as the first or the
//! last operand, and with the same argument for several.

use frc_sinew::ops::{Flags, Op, Word};
use frc_sinew::*;

use crate::world::{FIXED, PANICS, ROOM};

/// A function that does nothing else, and what to call it with.
pub struct One {
    pub what: String,
    pub body: Body,
    pub signature: SignatureData,
    pub args: Vec<Vec<u128>>,
    /// The operation has no meaning for some of these.
    pub is_partial: bool,
}

const INTS: [Type; 4] = [Type::I8, Type::I16, Type::I32, Type::I64];
/// A NaN that no operation makes.
const NAN: [u128; 2] = [0x7fc0_1234, 0x7ff8_0000_1234_5678];

fn bits(ty: Type) -> u32 {
    8 * ty.bytes().expect("a type with a size") as u32
}

fn all(ty: Type) -> u128 {
    u128::MAX >> (128 - bits(ty))
}

/// Integers where something changes: around zero, around both limits, and around the number of bits.
fn ints(ty: Type) -> Vec<u128> {
    let (all, half, count) = (all(ty), 1 << (bits(ty) - 1), u128::from(bits(ty)));
    let pattern = 0x0123_4567_89ab_cdef_fedc_ba98_7654_3210;
    let mut values = vec![
        0,
        1,
        2,
        3,
        10,
        count - 1,
        count,
        count + 1,
        half - 1,
        half,
        half + 1,
        all - 9,
        all - 1,
        all,
        pattern & all,
        !pattern & all,
    ];
    values.sort_unstable();
    values.dedup();
    values
}

/// Each number of zeros on both sides.
fn runs(ty: Type) -> Vec<u128> {
    let mut values = ints(ty);
    for n in 0..bits(ty) {
        let one = 1 << n;
        values.extend([one, one - 1, all(ty) & !(one - 1), one | 1]);
    }
    values.sort_unstable();
    values.dedup();
    values
}

/// Integers that a float with so many bits can not hold: exactly between two of them, and next to that on both sides.
/// Only the last bit says to which side such a number goes.
fn between(ty: Type, float: Type) -> Vec<u128> {
    let digits = if float == Type::F32 { 24 } else { 53 };
    let mut values = Vec::new();
    for n in digits..bits(ty) {
        let half = 1 << (n - digits);
        for middle in [(1 << n) + half, (1 << n) + 3 * half] {
            for value in [middle - 1, middle, middle + 1] {
                values.extend([value & all(ty), value.wrapping_neg() & all(ty)]);
            }
        }
    }
    values.sort_unstable();
    values.dedup();
    values
}

/// Floats where something changes: zeros, halves, limits of integers and of the fraction, infinity, NaN, and both signs.
fn floats(ty: Type) -> Vec<u128> {
    let mut sizes = vec![0.0, 0.25, 0.5, 0.75, 1.0, 1.5, 2.0, 2.5, 3.5, 100.0, 1e10, 1e-10, 1e30];
    for power in [7, 8, 15, 16, 23, 24, 31, 32, 51, 52, 53, 62, 63, 64, 127] {
        let limit = 2.0_f64.powi(power);
        sizes.extend([limit, limit - 1.0, limit + 1.0, limit - 0.5, limit + 0.5]);
    }
    let mut values = Vec::new();
    for size in sizes {
        if ty == Type::F32 {
            let near = (size as f32).to_bits();
            values.extend([near, near + 1, near.saturating_sub(1)].map(u128::from));
        } else {
            let near = size.to_bits();
            values.extend([near, near + 1, near.saturating_sub(1)].map(u128::from));
        }
    }
    // The largest one, infinity, NaN of both kinds, and the smallest one with a whole fraction.
    values.extend(match ty {
        Type::F32 => [0x7f7f_ffff, 0x7f80_0000, 0x7fc0_0000, 0x7f80_0001, 0x0080_0000],
        _ => [0x7fef_ffff_ffff_ffff, 0x7ff0_0000_0000_0000, 0x7ff8_0000_0000_0000, 0x7ff0_0000_0000_0001, 1 << 52],
    });
    let sign = 1 << (bits(ty) - 1);
    let below: Vec<_> = values.iter().map(|value| value | sign).collect();
    values.extend(below);
    values.sort_unstable();
    values.dedup();
    values
}

/// Fewer of them, for operations that take two.
fn some_floats(ty: Type) -> Vec<u128> {
    let sizes = [0.0, 0.1, 0.5, 1.0, 1.5, 3.0, 1e10, 1e30, f64::INFINITY, f64::NAN];
    let sizes = sizes.into_iter().flat_map(|size: f64| [size, -size]);
    match ty {
        Type::F32 => sizes.map(|size| (size as f32).to_bits().into()).chain([1, 0x7f7f_ffff, 0x7f80_0001]).collect(),
        _ => sizes.map(|size| size.to_bits().into()).chain([1, 0x7fef_ffff_ffff_ffff, 0x7ff0_0000_0000_0001]).collect(),
    }
}

/// Where the operands come from.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Given {
    /// Each one is an argument.
    Arguments,
    /// So is each but the last one, which is this number.
    Number(u128),
    /// So is each but the first one.
    First(u128),
    /// Each one is what the operand with that number is, so some of them are the same.
    Same([usize; 4]),
}

/// All ways in which some of these operands can be the same.
fn same(types: &[Type]) -> Vec<Given> {
    let own = [0, 1, 2, 3];
    let mut all = vec![own];
    for (n, ty) in types.iter().enumerate().skip(1) {
        let with = |of: &[usize; 4], other: usize| {
            let mut of = *of;
            of[n] = other;
            of
        };
        let others = |of: &[usize; 4]| {
            (0..=n).filter(|other| of[*other] == *other && types[*other] == *ty).map(|other| with(of, other)).collect()
        };
        all = all.iter().flat_map(|of| -> Vec<_> { others(of) }).collect();
    }
    all.into_iter().filter(|of| *of != own).map(Given::Same).collect()
}

impl Given {
    /// Fills in the operands that are no arguments of their own.
    fn complete(self, b: &mut Builder, operands: &[Type], words: &mut [u32; 4]) {
        let last = operands.len() - 1;
        match self {
            Given::Arguments => {}
            Given::Number(number) => words[last] = b.number(operands[last], number).0,
            Given::First(number) => words[0] = b.number(operands[0], number).0,
            Given::Same(of) => (0..=last).for_each(|n| words[n] = words[of[n]]),
        }
    }

    fn name(self, count: usize) -> String {
        match self {
            Given::Arguments => String::new(),
            Given::Number(number) => format!(", the last one {number:#x}"),
            Given::First(number) => format!(", the first one {number:#x}"),
            Given::Same(of) => format!(", the same as {:?}", &of[..count]),
        }
    }
}

/// All ways to hand over operands that can have these values.
fn ways(operands: &[(Type, &[u128])]) -> Vec<Given> {
    let mut all = same(&operands.iter().map(|(ty, _)| *ty).collect::<Vec<_>>());
    all.push(Given::Arguments);
    if let [(_, first), .., (_, last)] = operands {
        all.extend(last.iter().map(|number| Given::Number(*number)));
        all.extend(first.iter().map(|number| Given::First(*number)));
    }
    all
}

/// Each value of an operand that is an argument, with each one of all others.
fn rows(operands: &[(Type, &[u128])], given: Given) -> Vec<Vec<u128>> {
    arguments(operands.len(), given).iter().fold(vec![Vec::new()], |rows, n| {
        let values = operands[*n].1;
        rows.iter().flat_map(|row| values.iter().map(move |value| [&row[..], &[*value]].concat())).collect()
    })
}

/// What a float goes through, since the machine and the interpreter may differ where Rust leaves something open.
#[derive(Clone, Copy, PartialEq, Eq)]
enum After {
    /// It is compared bit by bit.
    Nothing,
    /// Every NaN is as good as another.
    AnyNan,
    /// Of two zeros, either one may be the smaller one.
    AnyZero,
    /// Only this part of it counts. Four registers are too many for a result.
    Part(u32),
}

/// Which operands are arguments of their own.
fn arguments(count: usize, given: Given) -> Vec<usize> {
    let is_one = |n: &usize| match given {
        Given::Arguments => true,
        Given::Number(_) => n + 1 < count,
        Given::First(_) => *n > 0,
        Given::Same(of) => of[*n] == *n,
    };
    (0..count).filter(is_one).collect()
}

fn single(op: Op, flags: Flags, operands: &[Type], result: Type, given: Given, after: After) -> (Body, SignatureData) {
    let mut b = Builder::new(State::Concrete);
    let own = arguments(operands.len(), given);
    let params = own.iter().map(|n| (operands[*n], Pass::Plain)).collect();
    let pass = if result == Type::BOOL { Pass::Zeros } else { Pass::Plain };
    let given_back = if let After::Part(_) = after { operands[0] } else { result };
    let signature = SignatureData { convention: Convention::Rust, variadic: None, result: (given_back, pass), params };
    b.called_as(&signature, false);
    let start = b.block(false);
    b.enter(start);
    let mut words = [0; 4];
    for n in own {
        words[n] = b.param(operands[n]).0;
    }
    given.complete(&mut b, operands, &mut words);
    let mut value = b.push(op, flags, result, words);
    if after == After::AnyZero {
        let zero = b.number(result, 0);
        value = b.two(Op::FloatAdd, Flags::NONE, result, value, zero);
    }
    if let After::Part(n) = after {
        value = b.push(Op::Part, Flags::NONE, given_back, [value.0, n, 0, 0]);
    } else if after != After::Nothing {
        let nan = b.number(result, NAN[usize::from(result == Type::F64)]);
        let is_number = b.two(Op::FloatEq, Flags::NONE, Type::BOOL, value, value);
        value = b.push(Op::Select, Flags::NONE, result, [is_number.0, value.0, nan.0, 0]);
    }
    b.give_back(Some(value));
    (b.finish(), signature)
}

struct List {
    all: Vec<One>,
}

impl List {
    /// An operation with these values for each operand: all of them with each other.
    fn add(&mut self, op: Op, flags: Flags, operands: &[(Type, &[u128])], result: Type, after: After) {
        let types: Vec<_> = operands.iter().map(|(ty, _)| *ty).collect();
        for given in ways(operands) {
            let is_partial = match op {
                Op::Div | Op::Rem => true,
                // The distance is one of the numbers that are shifted, so it may be too large.
                Op::FunnelLeft | Op::FunnelRight => matches!(given, Given::Same(_)),
                Op::FloatToInt => flags.has(Flags::NO_WRAP),
                _ => false,
            };
            let (body, signature) = single(op, flags, &types, result, given, after);
            let sign = if flags.has(Flags::SIGNED) { " signed" } else { "" };
            let what = format!("{}{sign} on {types:?}{}", op.row().name, given.name(operands.len()));
            self.all.push(One { what, body, signature, args: rows(operands, given), is_partial });
        }
    }
}

const SIGNS: [Flags; 2] = [Flags::NONE, Flags::SIGNED];

fn with_bool(ty: Type) -> Type {
    Type::tuple(&[ty.as_scalar().expect("a scalar"), Scalar::Bool])
}

/// Operations that take two integers of one type.
pub fn two_ints() -> Vec<One> {
    let mut list = List { all: Vec::new() };
    for ty in [Type::I8, Type::I16, Type::I32, Type::I64, Type::I128] {
        let values = ints(ty);
        let both = [(ty, &values[..]), (ty, &values[..])];
        for op in [Op::Add, Op::Sub, Op::And, Op::Or, Op::Xor] {
            list.add(op, Flags::NONE, &both, ty, After::Nothing);
        }
        for op in [Op::Mul, Op::Shl, Op::RotateLeft, Op::RotateRight] {
            list.add(op, Flags::NONE, &both, ty, After::Nothing);
        }
        for op in [Op::Eq, Op::Ne] {
            list.add(op, Flags::NONE, &both, Type::BOOL, After::Nothing);
        }
        for sign in SIGNS {
            for op in [Op::Shr, Op::AddLimited, Op::SubLimited, Op::Min, Op::Max] {
                list.add(op, sign, &both, ty, After::Nothing);
            }
            // Of 128 bits, a number and whether it fits do not go into the registers for a result, and what divides is a
            // routine that is not here. `tests/agree.rs` of Igor has programs with both.
            if ty != Type::I128 {
                for op in [Op::AddOver, Op::SubOver, Op::MulOver] {
                    list.add(op, sign, &both, with_bool(ty), After::Nothing);
                }
                for op in [Op::Div, Op::Rem] {
                    list.add(op, sign, &both, ty, After::Nothing);
                }
            }
            for op in [Op::Lt, Op::Le] {
                list.add(op, sign, &both, Type::BOOL, After::Nothing);
            }
            list.add(Op::Compare, sign, &both, Type::I8, After::Nothing);
        }
    }
    list.all
}

/// Those that take one, three or four.
pub fn other_ints() -> Vec<One> {
    let mut list = List { all: Vec::new() };
    for ty in INTS.into_iter().chain([Type::I128]) {
        let runs = runs(ty);
        for op in [Op::Neg, Op::Not, Op::CountOnes, Op::LeadingZeros, Op::TrailingZeros, Op::SwapBytes, Op::ReverseBits]
        {
            list.add(op, Flags::NONE, &[(ty, &runs)], ty, After::Nothing);
        }
        let values = ints(ty);
        let few = [values[1], values[values.len() / 2], values[values.len() - 1]];
        let by: Vec<_> = (0..u128::from(bits(ty))).collect();
        for op in [Op::FunnelLeft, Op::FunnelRight] {
            list.add(op, Flags::NONE, &[(ty, &values[..]), (ty, &few), (ty, &by)], ty, After::Nothing);
        }
        if ty == Type::I128 {
            // Each distance, since a half more or less changes the way.
            let by: Vec<_> = (0..=128).collect();
            for op in [Op::Shl, Op::Shr, Op::RotateLeft, Op::RotateRight] {
                list.add(op, Flags::NONE, &[(ty, &values), (ty, &by)], ty, After::Nothing);
            }
            list.add(Op::Shr, Flags::SIGNED, &[(ty, &values), (ty, &by)], ty, After::Nothing);
        }
        let half = 1 << (bits(ty) - 1);
        // The third to last one has something in both halves of 128 bits, and a sign in the lower one.
        let limits = [0, 1, half - 1, all(ty) / 3 * 2 - 1, half, all(ty)];
        let of = ty.as_scalar().expect("a scalar");
        let operands = [(ty, &limits[..]); 4];
        let whole: &[_] = if ty == Type::I128 { &[After::Part(0), After::Part(1)] } else { &[After::Nothing] };
        for sign in SIGNS {
            for after in whole {
                list.add(Op::MulWide, sign, &operands, Type::tuple(&[of, of]), *after);
            }
        }
        list.add(Op::MulCarryless, Flags::NONE, &[(ty, &values), (ty, &values)], ty, After::Nothing);
    }
    list.all
}

/// A check, and what it looks at.
#[derive(Clone, Copy)]
struct Checked {
    op: Op,
    flags: Flags,
    /// The bool comes from this comparison right before it, and the operands are those of the comparison.
    after: Option<Op>,
    /// The place in the source is the last argument of the function, not a constant.
    is_located: bool,
}

/// A function with one check. It returns what the check or the comparison computes, if anything, and an argument that
/// has nothing to do with it and has to survive.
fn checked(check: Checked, operands: &[Type], given: Given) -> (Body, SignatureData) {
    let Checked { op, flags, after, is_located } = check;
    let mut b = Builder::new(State::Concrete);
    let own = arguments(operands.len(), given);
    let mut params: Vec<_> = own.iter().map(|n| (operands[*n], Pass::Plain)).collect();
    params.push((Type::I64, Pass::Plain));
    if is_located {
        params.push((Type::ADDRESS, Pass::Plain));
    }
    let ty = match op {
        Op::Check if after.is_some() => Type::BOOL,
        Op::Check | Op::CheckIndex | Op::CheckAligned => Type::NOTHING,
        _ => operands[0],
    };
    // Beside 128 bits, nothing else fits into the registers for a result.
    let is_wide = ty == Type::I128;
    let result = match ty.as_scalar() {
        _ if is_wide => ty,
        Some(of) => Type::tuple(&[of, Scalar::I64]),
        None => Type::I64,
    };
    let signature =
        SignatureData { convention: Convention::Rust, variadic: None, result: (result, Pass::Plain), params };
    b.called_as(&signature, is_located);
    let start = b.block(false);
    b.enter(start);
    let mut words = [0; 4];
    for n in own {
        words[n] = b.param(operands[n]).0;
    }
    let other = b.param(Type::I64);
    if is_located {
        b.param(Type::ADDRESS);
    }
    given.complete(&mut b, operands, &mut words);
    let mut value = None;
    if let Some(after) = after {
        let holds = b.push(after, flags.only(Flags::SIGNED), Type::BOOL, words);
        words = [holds.0, 0, 0, 0];
        value = Some(holds);
    }
    let function = b.link(PANICS);
    let place = if is_located { None } else { Some(b.link(FIXED)) };
    let panic = b.panic(PanicData { function, place, offset: if is_located { 0 } else { 5 } });
    let at = op.row().words.iter().position(|word| *word == Word::Panic).expect("a check has a panic");
    words[at] = panic.0;
    words[3] = NONE;
    let own = if after.is_some() { Type::NOTHING } else { ty };
    let flags = if after.is_some() { flags.only(Flags::NOT) } else { flags };
    let made = b.push(op, flags | Flags::LEAVES, own, words);
    if own != Type::NOTHING {
        value = Some(made);
    }
    let result = match value {
        Some(value) if is_wide => value,
        Some(value) => {
            let list = b.list(&[value, other]);
            b.push(Op::Tuple, Flags::NONE, result, [list.0, 0, 0, 0])
        }
        None => other,
    };
    b.give_back(Some(result));
    (b.finish(), signature)
}

/// What a caller hands on as its place in the source, and the argument that has nothing to do with the check.
const PLACE: u128 = 0x1234_5678_9abc;
const OTHER: u128 = 0x0fed_cba9_8765_4321;

pub fn checks() -> Vec<One> {
    let mut all = Vec::new();
    let mut add = |op: Op, flags: Flags, after: Option<Op>, operands: &[(Type, &[u128])]| {
        let types: Vec<_> = operands.iter().map(|(ty, _)| *ty).collect();
        for (n, given) in ways(operands).into_iter().enumerate() {
            // How far an address has to be a multiple is always a number.
            if op == Op::CheckAligned && !matches!(given, Given::Number(_)) {
                continue;
            }
            for is_located in [false, true] {
                // There are many numbers, so they take turns.
                if matches!(given, Given::Number(_) | Given::First(_)) && is_located == (n % 2 == 0) {
                    continue;
                }
                let (body, signature) = checked(Checked { op, flags, after, is_located }, &types, given);
                let mut args = rows(operands, given);
                for args in &mut args {
                    args.push(OTHER);
                    args.extend(is_located.then_some(PLACE));
                }
                let given = given.name(operands.len());
                let after = after.map_or(String::new(), |after| format!(" after {}", after.row().name));
                let what = format!("{}{after} {flags:?} on {types:?}{given}, located: {is_located}", op.row().name);
                all.push(One { what, body, signature, args, is_partial: false });
            }
        }
    };
    for is_not in [Flags::NONE, Flags::NOT] {
        add(Op::Check, is_not, None, &[(Type::BOOL, &[0, 1])]);
        for ty in INTS.into_iter().chain([Type::I128]) {
            let values = ints(ty);
            let both = [(ty, &values[..]), (ty, &values[..])];
            add(Op::Check, is_not, Some(Op::Eq), &both);
            for sign in SIGNS {
                add(Op::Check, is_not | sign, Some(Op::Lt), &both);
            }
        }
        for ty in [Type::F32, Type::F64] {
            let values = some_floats(ty);
            for op in [Op::FloatEq, Op::FloatNe, Op::FloatLe] {
                add(Op::Check, is_not, Some(op), &[(ty, &values[..]), (ty, &values[..])]);
            }
        }
    }
    let values = ints(Type::I64);
    add(Op::CheckIndex, Flags::NONE, None, &[(Type::I64, &values), (Type::I64, &values)]);
    let powers: Vec<u128> = [0, 1, 2, 3, 4, 7, 8, 12, 29].map(|n| 1 << n).to_vec();
    add(Op::CheckAligned, Flags::NONE, None, &[(Type::ADDRESS, &runs(Type::I64)), (Type::I64, &powers)]);
    let values = ints(Type::I128);
    for sign in SIGNS {
        for op in [Op::CheckAdd, Op::CheckSub] {
            add(op, sign, None, &[(Type::I128, &values), (Type::I128, &values)]);
        }
        for by in INTS {
            let distances = ints(by);
            for op in [Op::CheckShl, Op::CheckShr] {
                add(op, sign, None, &[(Type::I128, &values), (by, &distances)]);
            }
        }
    }
    for ty in INTS {
        let values = ints(ty);
        for sign in SIGNS {
            for op in [Op::CheckAdd, Op::CheckSub, Op::CheckMul] {
                add(op, sign, None, &[(ty, &values), (ty, &values)]);
            }
            for by in INTS {
                let distances = ints(by);
                for op in [Op::CheckShl, Op::CheckShr] {
                    add(op, sign, None, &[(ty, &values), (by, &distances)]);
                }
            }
        }
    }
    all
}

/// Where the memory of an atomic operation lies.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum There {
    /// In the frame.
    Slot,
    /// At the address of a link.
    Static,
    /// The same for a variable that each thread has for itself.
    Thread,
    /// At an address that takes two registers to make.
    Indexed,
}

/// An atomic operation on memory that holds the first operand, with the others. Returns what the operation gives if
/// anybody `asks` for it, and a number that depends on all bytes there and around it afterwards, and on whether an
/// exchange took place. The last argument is always 1.
fn atomic(
    (op, flags): (Op, Flags),
    operands: &[Type],
    given: Given,
    there: There,
    asks: bool,
) -> (Body, SignatureData) {
    let mut b = Builder::new(State::Concrete);
    let own = arguments(operands.len(), given);
    let mut params: Vec<_> = own.iter().map(|n| (operands[*n], Pass::Plain)).collect();
    params.push((Type::I64, Pass::Plain));
    let ty = operands[0];
    let of = ty.as_scalar().expect("a scalar");
    let result = Type::tuple(&[of, Scalar::I64]);
    let signature =
        SignatureData { convention: Convention::Rust, variadic: None, result: (result, Pass::Plain), params };
    b.called_as(&signature, false);
    let start = b.block(false);
    b.enter(start);
    let mut operand = [0; 4];
    for n in own {
        operand[n] = b.param(operands[n]).0;
    }
    let one = b.param(Type::I64);
    given.complete(&mut b, operands, &mut operand);

    let room = if let There::Static | There::Thread = there {
        let link = b.link(ROOM);
        let op = if there == There::Static { Op::Link } else { Op::ThreadLocal };
        b.push(op, Flags::NONE, Type::ADDRESS, [link.0, 0, 0, 0])
    } else {
        let slot = b.slot(SlotData { ty: Type::NOTHING, size: 24, align: 8 });
        b.push(Op::Slot, Flags::NONE, Type::ADDRESS, [slot.0, 0, 0, 0])
    };
    for n in 0..3 {
        let bytes = b.number(Type::I64, 0x8765_4321_0fed_cba9 + n);
        b.push(Op::Store, Flags::align(8), Type::NOTHING, [room.0, bytes.0, 0, 8 * n as u32]);
    }
    let at = if there == There::Indexed {
        let slot = b.slot(SlotData { ty: Type::ADDRESS, size: 8, align: 8 });
        let place = b.push(Op::Slot, Flags::NONE, Type::ADDRESS, [slot.0, 0, 0, 0]);
        b.push(Op::Store, Flags::align(8), Type::NOTHING, [place.0, room.0, 0, 0]);
        let base = b.push(Op::Load, Flags::align(8), Type::ADDRESS, [place.0, 0, 0, NONE]);
        b.push(Op::Index, Flags::NONE, Type::ADDRESS, [base.0, one.0, 8, 0])
    } else {
        b.push(Op::Offset, Flags::NONE, Type::ADDRESS, [room.0, 8, 0, 0])
    };
    let align = Flags::align(ty.bytes().expect("a type with a size"));
    b.push(Op::Store, align, Type::NOTHING, [at.0, operand[0], 0, 0]);

    let [_, second, third, _] = operand;
    let mut done = None;
    let given_back = match op {
        Op::AtomicLoad => Some(b.push(op, flags, ty, [at.0, 0, 0, 0])),
        Op::AtomicStore => {
            b.push(op, flags, Type::NOTHING, [at.0, second, 0, 0]);
            None
        }
        Op::AtomicCompareSwap => {
            let both = b.push(op, flags, with_bool(ty), [at.0, second, third, 0]);
            done = Some(b.push(Op::Part, Flags::NONE, Type::BOOL, [both.0, 1, 0, 0]));
            asks.then(|| b.push(Op::Part, Flags::NONE, ty, [both.0, 0, 0, 0]))
        }
        _ => Some(b.push(op, flags, ty, [at.0, second, 0, 0])),
    };
    let mut sum = match done {
        // Right from the flags, or by way of a register.
        Some(done) if asks => {
            let [yes, no] = [77, 5].map(|number| b.number(Type::I64, number));
            b.push(Op::Select, Flags::NONE, Type::I64, [done.0, yes.0, no.0, 0])
        }
        Some(done) => b.one(Op::Extend, Flags::NONE, Type::I64, done),
        None => one,
    };
    // The address that a thread has for its variable leads to this place. If it were a bit off, all of the above would be so
    // too, and nobody would notice.
    let room = if there == There::Thread {
        let link = b.link(ROOM);
        b.push(Op::Link, Flags::NONE, Type::ADDRESS, [link.0, 0, 0, 0])
    } else {
        room
    };
    for n in 0..3 {
        let bytes = b.push(Op::Load, Flags::align(8), Type::I64, [room.0, 8 * n, 0, NONE]);
        let factor = b.number(Type::I64, 0x9e37_79b9_7f4a_7c15);
        sum = b.two(Op::Mul, Flags::NONE, Type::I64, sum, factor);
        sum = b.two(Op::Xor, Flags::NONE, Type::I64, sum, bytes);
    }
    let first = given_back.filter(|_| asks).unwrap_or_else(|| b.number(ty, 0));
    let list = b.list(&[first, sum]);
    let both = b.push(Op::Tuple, Flags::NONE, result, [list.0, 0, 0, 0]);
    b.give_back(Some(both));
    (b.finish(), signature)
}

pub fn atomics(types: &[Type]) -> Vec<One> {
    let mut all = Vec::new();
    let failed = |order: Flags| Flags(order.0 << 3);
    for &ty in types {
        let bits = bits(ty);
        let half = 1 << (bits - 1);
        let pattern = 0x0123_4567_89ab_cdef & self::all(ty);
        let values = [0, 1, half - 1, half, self::all(ty), pattern];
        let operand = (ty, &values[..]);
        let mut add = |op: Op, flags: Flags, operands: &[(Type, &[u128])]| {
            let types: Vec<_> = operands.iter().map(|(ty, _)| *ty).collect();
            for given in ways(operands) {
                for there in [There::Slot, There::Static, There::Thread, There::Indexed] {
                    for asks in [true, false] {
                        let (body, signature) = atomic((op, flags), &types, given, there, asks);
                        let mut args = rows(operands, given);
                        args.iter_mut().for_each(|args| args.push(1));
                        let name = given.name(operands.len());
                        let what = format!("{} {flags:?} on {types:?} in {there:?}, asks: {asks}{name}", op.row().name);
                        all.push(One { what, body, signature, args, is_partial: false });
                    }
                }
            }
        };
        for order in [Flags::RELAXED, Flags::ACQUIRE, Flags::SEQUENTIAL] {
            add(Op::AtomicLoad, order, &[operand]);
        }
        for order in [Flags::RELAXED, Flags::RELEASE, Flags::SEQUENTIAL] {
            add(Op::AtomicStore, order, &[operand; 2]);
        }
        add(Op::AtomicSwap, Flags::RELAXED, &[operand; 2]);
        add(Op::AtomicCompareSwap, Flags::SEQUENTIAL | failed(Flags::SEQUENTIAL), &[operand; 3]);
        add(Op::AtomicCompareSwap, Flags::RELAXED | failed(Flags::RELAXED) | Flags::WEAK, &[operand; 3]);
        for op in [Op::AtomicAdd, Op::AtomicSub, Op::AtomicAnd, Op::AtomicNand, Op::AtomicOr, Op::AtomicXor] {
            add(op, Flags::SEQUENTIAL, &[operand; 2]);
        }
        if ty != Type::ADDRESS {
            for op in [Op::AtomicMin, Op::AtomicMax] {
                add(op, Flags::ACQUIRE_RELEASE, &[operand; 2]);
                add(op, Flags::ACQUIRE_RELEASE | Flags::SIGNED, &[operand; 2]);
            }
        }
    }
    all
}

/// Which lanes of a vector equal those of another one, as a number with a bit for each. A register has more lanes than a
/// small vector, and those are equal as well.
pub fn bits_of_lanes() -> Vec<One> {
    let mut all = Vec::new();
    for (of, lanes) in INTS.into_iter().flat_map(|of| [1, 2, 3, 4, 7, 8, 16, 32, 64].map(|lanes| (of, lanes))) {
        for number in INTS.into_iter().chain([Type::I128]).filter(|number| bits(*number) >= lanes) {
            let mut b = Builder::new(State::Concrete);
            let params = vec![(of, Pass::Plain); 2];
            let result = (number, Pass::Plain);
            let signature = SignatureData { convention: Convention::Rust, variadic: None, result, params };
            b.called_as(&signature, false);
            let start = b.block(false);
            b.enter(start);
            let ty = Type::vector(of.as_scalar().expect("a scalar"), lanes);
            let [one, other] = [(); 2].map(|()| b.param(of)).map(|lane| b.one(Op::Splat, Flags::NONE, ty, lane));
            let equal = b.two(Op::Eq, Flags::NONE, ty, one, other);
            let answer = b.one(Op::LaneBits, Flags::NONE, number, equal);
            b.give_back(Some(answer));
            let what = format!("which of {lanes} lanes of {of:?} are equal, in {number:?}");
            all.push(One { what, body: b.finish(), signature, args: vec![vec![1, 1], vec![1, 2]], is_partial: false });
        }
    }
    all
}

pub fn all_floats() -> Vec<One> {
    let mut list = List { all: Vec::new() };
    for (ty, other) in [(Type::F32, Type::F64), (Type::F64, Type::F32)] {
        let values = floats(ty);
        let one = [(ty, &values[..])];
        list.add(Op::FloatNeg, Flags::NONE, &one, ty, After::Nothing);
        list.add(Op::FloatAbs, Flags::NONE, &one, ty, After::Nothing);
        for op in [Op::Sqrt, Op::Floor, Op::Ceil, Op::Trunc, Op::Round, Op::RoundEven] {
            list.add(op, Flags::NONE, &one, ty, After::AnyNan);
        }
        list.add(Op::FloatToFloat, Flags::NONE, &one, other, After::AnyNan);
        for int in INTS {
            for sign in SIGNS {
                list.add(Op::FloatToInt, sign, &one, int, After::Nothing);
                list.add(Op::FloatToInt, sign | Flags::NO_WRAP, &one, int, After::Nothing);
                // All numbers of bits, since a float has to round the larger ones.
                let ints = [runs(int), between(int, ty)].concat();
                list.add(Op::IntToFloat, sign, &[(int, &ints)], ty, After::Nothing);
            }
        }
        let some = some_floats(ty);
        let two = [(ty, &some[..]), (ty, &some[..])];
        list.add(Op::CopySign, Flags::NONE, &two, ty, After::Nothing);
        for op in [Op::FloatAdd, Op::FloatSub, Op::FloatMul, Op::FloatDiv, Op::FloatMinimum, Op::FloatMaximum] {
            list.add(op, Flags::NONE, &two, ty, After::AnyNan);
        }
        for op in [Op::FloatMin, Op::FloatMax] {
            list.add(op, Flags::NONE, &two, ty, After::AnyZero);
        }
        for op in [Op::FloatEq, Op::FloatNe, Op::FloatLt, Op::FloatLe] {
            list.add(op, Flags::NONE, &two, Type::BOOL, After::Nothing);
        }
        // How large the quotient is makes no difference, although nobody could write it down.
        list.add(Op::FloatRem, Flags::NONE, &two, ty, After::AnyNan);
        // Most of these round, and some of them only once: the product is not rounded for itself.
        let narrow = ty == Type::F32;
        let least = if narrow { f64::from(f32::EPSILON) } else { f64::EPSILON };
        let sizes = [0.0, 1.0 + least, 1.0 - least, 1.0 / 3.0, 3.0, 1e16, 1e-30, 1.0 + 2.0 * least, f64::INFINITY];
        let round: Vec<u128> = sizes
            .into_iter()
            .flat_map(|size| [size, -size])
            .map(|size| if narrow { u128::from((size as f32).to_bits()) } else { u128::from(size.to_bits()) })
            .collect();
        list.add(Op::MulAdd, Flags::NONE, &[(ty, &round[..]); 3], ty, After::AnyNan);
        // Whether this rounds once or twice is open, and with these numbers it does not round.
        let small: Vec<u128> = [0.0, 1.0, -3.0, 0.5, 1024.0]
            .map(|size: f64| if ty == Type::F32 { (size as f32).to_bits().into() } else { size.to_bits().into() })
            .to_vec();
        list.add(Op::MulAddRelaxed, Flags::NONE, &[(ty, &small[..]); 3], ty, After::AnyZero);
    }
    list.all
}
