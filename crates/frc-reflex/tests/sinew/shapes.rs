//! Functions of a certain shape, for what random ones do too seldom.

use frc_sinew::ops::{Flags, Op};
use frc_sinew::*;

use crate::assembly::{ASSEMBLY, Does, TEXTS};
use crate::world::{CALLED, FIXED, PANICS, THROWS};

const FACTOR: u128 = 0x9e37_79b9_7f4a_7c15;

/// A function that gets these and gives back 64 bits.
fn begin(params: &[Type]) -> (Builder, SignatureData, Vec<Value>) {
    let mut b = Builder::new(State::Concrete);
    let params = params.iter().map(|ty| (*ty, Pass::Plain)).collect();
    let signature =
        SignatureData { convention: Convention::Rust, variadic: None, result: (Type::I64, Pass::Plain), params };
    b.called_as(&signature, false);
    let start = b.block(false);
    b.enter(start);
    let params = signature.params.iter().map(|(ty, _)| b.param(*ty)).collect();
    (b, signature, params)
}

/// Calls the function whose signature is the first one in [`Few::called`](crate::world::Few::called).
fn call(b: &mut Builder, signature: &SignatureData, args: &[Value]) -> Value {
    let (link, list, how) = (b.link(CALLED), b.list(args), b.signature(signature));
    b.push(Op::Call, Flags::LEAVES, signature.result.0, [link.0, list.0, how.0, NONE])
}

fn plain(types: &[Type]) -> Vec<(Type, Pass)> {
    types.iter().map(|ty| (*ty, Pass::Plain)).collect()
}

/// Hands on a copy of so many bytes behind `ahead` integers, with others behind it. The bytes come from the argument if
/// there is one, or else from a slot, where each one differs from its neighbours. Also says what it calls.
pub fn copy(size: u32, align: u32, ahead: usize, from_argument: bool) -> (Body, SignatureData, SignatureData) {
    let (mut b, signature, args) = begin(if from_argument { &[Type::ADDRESS] } else { &[] });
    let from = if from_argument {
        args[0]
    } else {
        b.slot(SlotData { ty: Type::NOTHING, size: size.into(), align: 16 });
        let slot = b.push(Op::Slot, Flags::NONE, Type::ADDRESS, [0; 4]);
        for at in 0..size {
            let byte = b.number(Type::I8, u128::from(at * 37 % 251 + 1));
            b.push(Op::Store, Flags::align(1), Type::NOTHING, [slot.0, byte.0, 0, at]);
        }
        slot
    };
    let mut params = plain(&vec![Type::I64; ahead]);
    params.extend([(Type::ADDRESS, Pass::Stack { size, align }), (Type::I16, Pass::Sign), (Type::F64, Pass::Plain)]);
    params.extend(plain(&[Type::I64; 7]));
    let called = SignatureData { convention: Convention::C, variadic: None, result: (Type::I64, Pass::Plain), params };
    let number =
        |b: &mut Builder, n: usize| b.number(Type::I64, FACTOR.wrapping_mul(n as u128 + 1) & mask(Scalar::I64));
    let mut args: Vec<_> = (0..ahead).map(|n| number(&mut b, n)).collect();
    args.extend([from, b.number(Type::I16, 0x8765), b.number(Type::F64, 0x4009_21fb_5444_2d18)]);
    args.extend((0..7).map(|n| number(&mut b, ahead + n)));
    let answer = call(&mut b, &called, &args);
    b.give_back(Some(answer));
    (b.finish(), signature, called)
}

/// A C function whose first argument is the address of its result. It gives that back on both ways out, although so many
/// others are needed as well. Also says what it calls.
///
/// The arguments are that address, a number, and which way to take.
pub fn result_in_memory(busy: usize) -> (Body, SignatureData, SignatureData) {
    let mut b = Builder::new(State::Concrete);
    let mut params = plain(&[Type::ADDRESS, Type::I64, Type::BOOL]);
    params[0].1 = Pass::Result;
    let nothing = (Type::NOTHING, Pass::Plain);
    let signature = SignatureData { convention: Convention::C, variadic: None, result: nothing, params };
    let called = SignatureData {
        convention: Convention::C,
        variadic: None,
        result: (Type::I64, Pass::Plain),
        params: plain(&vec![Type::I64; busy]),
    };
    b.called_as(&signature, false);
    let [start, one, other] = [false; 3].map(|cleanup| b.block(cleanup));
    b.enter(start);
    let args = [Type::ADDRESS, Type::I64, Type::BOOL].map(|ty| b.param(ty));
    let made = products(&mut b, args[1], busy);
    choose(&mut b, args[2], (one, &[]), (other, &[]));
    b.enter(one);
    b.give_back(None);
    b.enter(other);
    call(&mut b, &called, &made);
    call(&mut b, &called, &made);
    b.give_back(None);
    (b.finish(), signature, called)
}

/// A function with a slot of so many bytes, that writes to a few places in it and reads them again. They are so far from
/// each other, and the first one is where the slot begins, at the lowest address.
pub fn large_frame(size: u32, step: u32) -> (Body, SignatureData) {
    let (mut b, signature, args) = begin(&[Type::I64]);
    b.slot(SlotData { ty: Type::NOTHING, size: size.into(), align: 16 });
    let slot = b.push(Op::Slot, Flags::NONE, Type::ADDRESS, [0; 4]);
    let made = products(&mut b, args[0], 9);
    let at = |n: usize| step * n as u32;
    for (n, value) in made.iter().enumerate() {
        b.push(Op::Store, Flags::align(1), Type::NOTHING, [slot.0, value.0, 0, at(n)]);
    }
    let mut sum = args[0];
    for n in 0..made.len() {
        let value = b.push(Op::Load, Flags::align(1), Type::I64, [slot.0, at(n), 0, NONE]);
        sum = add(&mut b, sum, value);
    }
    b.give_back(Some(sum));
    (b.finish(), signature)
}

/// A function with a slot of so many bytes between two others, which is at a multiple of `align`. Gives back what the
/// first and the last bytes of all three hold after each of them was written, and how far the slot is from such a multiple.
pub fn aligned_slot(size: u32, align: u32) -> (Body, SignatureData) {
    let (mut b, signature, args) = begin(&[Type::I64]);
    for (size, align) in [(24, 8), (size, align), (24, 16)] {
        b.slot(SlotData { ty: Type::NOTHING, size: size.into(), align: align.into() });
    }
    // Each time as if nobody had asked before.
    let address = |b: &mut Builder, slot, at| b.push(Op::Slot, Flags::NONE, Type::ADDRESS, [slot, at, 0, 0]);
    let places = [(0, 0), (0, 16), (1, 0), (1, size - 8), (2, 0), (2, 16)];
    let made = products(&mut b, args[0], places.len());
    for ((slot, at), value) in places.into_iter().zip(made) {
        let to = address(&mut b, slot, at);
        b.push(Op::Store, Flags::align(8), Type::NOTHING, [to.0, value.0, 0, 0]);
    }
    let mut sum = args[0];
    for (slot, at) in places {
        let from = address(&mut b, slot, at);
        let value = b.push(Op::Load, Flags::align(8), Type::I64, [from.0, 0, 0, NONE]);
        sum = add(&mut b, sum, value);
    }
    let slot = address(&mut b, 1, 0);
    let (number, mask) = (b.one(Op::Expose, Flags::NONE, Type::I64, slot), b.number(Type::I64, u128::from(align - 1)));
    let beside = b.two(Op::And, Flags::NONE, Type::I64, number, mask);
    sum = add(&mut b, sum, beside);
    b.give_back(Some(sum));
    (b.finish(), signature)
}

/// How an operation on memory is tried out.
#[derive(Clone, Copy, Debug)]
pub struct Bytes {
    pub op: Op,
    pub size: u32,
    /// Whether the function knows the size, and does not get it as its argument.
    pub is_known: bool,
    pub to: u32,
    /// For [`Op::Fill`] the byte.
    pub from: u32,
    /// A byte that is one more than what stands there otherwise.
    pub changed: Option<u32>,
}

/// Copies, fills or compares bytes in a slot where each byte differs from its neighbours, but is the same as the one 251
/// bytes further on. Gives back a number that depends on every byte of the slot, or on how the two compare.
pub fn memory(Bytes { op, size, is_known, to, from, changed }: Bytes) -> (Body, SignatureData) {
    let (mut b, signature, args) = begin(&[Type::I64]);
    let room = size + if op == Op::Fill { to } else { to.max(from) } + 3;
    b.slot(SlotData { ty: Type::NOTHING, size: room.into(), align: 16 });
    let slot = b.push(Op::Slot, Flags::NONE, Type::ADDRESS, [0; 4]);
    for at in 0..room {
        let byte = at % 251 * 37 % 251 + 1 + u32::from(changed == Some(at));
        let byte = b.number(Type::I8, byte.into());
        b.push(Op::Store, Flags::align(1), Type::NOTHING, [slot.0, byte.0, 0, at]);
    }
    let size = if is_known { b.number(Type::I64, size.into()) } else { args[0] };
    let to = b.push(Op::Slot, Flags::NONE, Type::ADDRESS, [0, to, 0, 0]);
    let from = match op {
        Op::Fill => b.number(Type::I8, from.into()),
        _ => b.push(Op::Slot, Flags::NONE, Type::ADDRESS, [0, from, 0, 0]),
    };
    let ty = if op == Op::CompareBytes { Type::I32 } else { Type::NOTHING };
    let order = b.push(op, Flags::align(1), ty, [to.0, from.0, size.0, 0]);
    let mut sum = args[0];
    if op == Op::CompareBytes {
        // Only the sign means something.
        let zero = b.number(Type::I32, 0);
        let order = b.two(Op::Compare, Flags::SIGNED, Type::I8, order, zero);
        let order = b.one(Op::Extend, Flags::SIGNED, Type::I64, order);
        sum = add(&mut b, sum, order);
    }
    for at in 0..room {
        let byte = b.push(Op::Load, Flags::align(1), Type::I8, [slot.0, at, 0, NONE]);
        let byte = b.one(Op::Extend, Flags::NONE, Type::I64, byte);
        sum = add(&mut b, sum, byte);
    }
    b.give_back(Some(sum));
    (b.finish(), signature)
}

/// Copies so many bytes from an argument to a slot or, if it `writes`, the other way, or fills those at the argument.
pub fn memory_there(op: Op, size: u32, writes: bool) -> (Body, SignatureData) {
    let (mut b, signature, args) = begin(&[Type::ADDRESS]);
    b.slot(SlotData { ty: Type::NOTHING, size: size.into(), align: 1 });
    let slot = b.push(Op::Slot, Flags::NONE, Type::ADDRESS, [0; 4]);
    let zero = b.number(Type::I64, 0);
    let count = b.number(Type::I64, size.into());
    let byte = b.number(Type::I8, 0);
    let (to, from) = match (op, writes) {
        (Op::Fill, _) => (args[0], byte),
        (_, true) => (args[0], slot),
        _ => (slot, args[0]),
    };
    b.push(op, Flags::align(1), Type::NOTHING, [to.0, from.0, count.0, 0]);
    b.give_back(Some(zero));
    (b.finish(), signature)
}

/// Calls something that may panic, so many times, while `busy` values of different types are needed. Each call has the
/// same cleanup, which hands all values on to somebody, with the number of the call and what the calls before have given.
/// Also says what is called: the first one panics, the second one gets the values.
pub fn panics(busy: usize, calls: usize) -> (Body, SignatureData, Vec<SignatureData>) {
    let (mut b, signature, args) = begin(&[Type::I64]);
    let types = [Type::I64, Type::F64, Type::I32, Type::I128, Type::F32, Type::I8];
    let made: Vec<_> = (0..)
        .zip(products(&mut b, args[0], busy))
        .map(|(n, value): (usize, _)| {
            let small = |b: &mut Builder| b.one(Op::Truncate, Flags::NONE, Type::I32, value);
            match types[n % types.len()] {
                Type::I64 => value,
                ty @ Type::F64 => b.one(Op::Bits, Flags::NONE, ty, value),
                Type::F32 => {
                    let bits = small(&mut b);
                    b.one(Op::Bits, Flags::NONE, Type::F32, bits)
                }
                ty @ Type::I128 => b.one(Op::Extend, Flags::SIGNED, ty, value),
                ty => b.one(Op::Truncate, Flags::NONE, ty, value),
            }
        })
        .collect();
    let convention = Convention::Rust;
    let result = (Type::I64, Pass::Plain);
    let thrower = SignatureData { convention, variadic: None, result, params: plain(&[Type::I64]) };
    let handed = [Type::I64, Type::I32].into_iter().chain(made.iter().map(|value| b.body().inst(*value).ty));
    let handed = plain(&handed.collect::<Vec<_>>());
    let hearer = SignatureData { convention, variadic: None, result: (Type::NOTHING, Pass::Plain), params: handed };

    let cleanup = b.block(true);
    let mut sum = args[0];
    for n in 0..calls {
        let number = b.number(Type::I32, n as u128);
        let edge = b.edge(cleanup, &[sum, number]);
        let (link, list, how) = (b.link(THROWS), b.list(&[sum]), b.signature(&thrower));
        let answer = b.push(Op::Call, Flags::CLEANS, Type::I64, [link.0, list.0, how.0, edge.0]);
        sum = add(&mut b, sum, answer);
    }
    for value in &made {
        if b.body().inst(*value).ty == Type::I64 {
            sum = add(&mut b, sum, *value);
        }
    }
    b.give_back(Some(sum));

    b.enter(cleanup);
    let own = [b.param(Type::I64), b.param(Type::I32)];
    let all: Vec<_> = own.iter().chain(&made).copied().collect();
    let (link, list, how) = (b.link(CALLED + 1), b.list(&all), b.signature(&hearer));
    b.push(Op::Call, Flags::ABORTS, Type::NOTHING, [link.0, list.0, how.0, NONE]);
    b.push(Op::Resume, Flags::NONE, Type::NOTHING, [0; 4]);
    (b.finish(), signature, vec![thrower, hearer])
}

/// What panics in [`last_use`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Panics {
    /// A sum of the two values that does not fit.
    Check,
    Call,
    /// Somebody catches it.
    Caught,
}

/// Has two values and an address that takes two registers to make, and nobody needs them after this instruction but the
/// cleanup or the handler, unless the address is needed `again`. `busy` other values are needed if there is no panic. The
/// arguments are two numbers and where the address begins. Also says what is called: what panics gets a number or an
/// address, and who hears of it gets the values and the address, or the address and the exception.
pub fn last_use(panics: Panics, busy: usize, again: bool) -> (Body, SignatureData, Vec<SignatureData>) {
    let (mut b, signature, args) = begin(&[Type::I64, Type::I64, Type::ADDRESS]);
    let of = |types: &[Type], result| SignatureData {
        convention: Convention::Rust,
        variadic: None,
        result: (result, Pass::Plain),
        params: plain(types),
    };
    let called = vec![
        of(&[Type::I64], Type::I64),
        of(&[Type::ADDRESS], Type::NOTHING),
        of(&[Type::I64, Type::I64, Type::ADDRESS], Type::NOTHING),
        of(&[Type::ADDRESS, Type::ADDRESS], Type::NOTHING),
    ];
    let others = products(&mut b, args[0], busy);
    let own = products(&mut b, args[1], 2);
    let at = b.push(Op::Index, Flags::NONE, Type::ADDRESS, [args[2].0, args[1].0, 8, 16]);
    // Where the handler is comes from memory, so that nobody can make it again.
    let slot = b.slot(SlotData { ty: Type::ADDRESS, size: 8, align: 8 });
    let place = b.push(Op::Slot, Flags::NONE, Type::ADDRESS, [slot.0, 0, 0, 0]);
    let handler = b.link(CALLED + 3);
    let handler = b.push(Op::Link, Flags::NONE, Type::ADDRESS, [handler.0, 0, 0, 0]);
    b.push(Op::Store, Flags::align(8), Type::NOTHING, [place.0, handler.0, 0, 0]);
    let handler = b.push(Op::Load, Flags::align(8), Type::ADDRESS, [place.0, 0, 0, NONE]);

    let cleanup = (panics != Panics::Caught).then(|| b.block(true));
    let mut sum = match cleanup {
        None => {
            let function = b.link(THROWS + 1);
            let function = b.push(Op::Link, Flags::NONE, Type::ADDRESS, [function.0, 0, 0, 0]);
            let is_caught = b.push(Op::Catch, Flags::NONE, Type::BOOL, [function.0, at.0, handler.0, 0]);
            b.one(Op::Extend, Flags::NONE, Type::I64, is_caught)
        }
        Some(cleanup) => {
            let edge = b.edge(cleanup, &[own[0], own[1], at]);
            if panics == Panics::Check {
                let (function, place) = (b.link(PANICS), Some(b.link(FIXED)));
                let panic = b.panic(PanicData { function, place, offset: 3 });
                let words = [own[0].0, own[1].0, panic.0, edge.0];
                b.push(Op::CheckAdd, Flags::SIGNED | Flags::CLEANS, Type::I64, words)
            } else {
                let (link, list, how) = (b.link(THROWS), b.list(&own[..1]), b.signature(&called[0]));
                b.push(Op::Call, Flags::CLEANS, Type::I64, [link.0, list.0, how.0, edge.0])
            }
        }
    };
    if again {
        let at = b.one(Op::Bits, Flags::NONE, Type::I64, at);
        sum = add(&mut b, sum, at);
    }
    for value in others {
        sum = add(&mut b, sum, value);
    }
    b.give_back(Some(sum));
    if let Some(cleanup) = cleanup {
        b.enter(cleanup);
        let all = [b.param(Type::I64), b.param(Type::I64), b.param(Type::ADDRESS)];
        let (link, list, how) = (b.link(CALLED + 2), b.list(&all), b.signature(&called[2]));
        b.push(Op::Call, Flags::ABORTS, Type::NOTHING, [link.0, list.0, how.0, NONE]);
        b.push(Op::Resume, Flags::NONE, Type::NOTHING, [0; 4]);
    }
    (b.finish(), signature, called)
}

/// Calls in all ways that there are for a panic in them: it goes on to the caller, somebody catches it, none may come, it
/// has a cleanup, and one that only ends the program. In the cleanup is a call whose panic ends the program as well.
pub fn all_kinds() -> Body {
    let (mut b, _, args) = begin(&[Type::I64]);
    let nothing = (Type::NOTHING, Pass::Plain);
    let signature = |b: &mut Builder, count| {
        let params = plain(&vec![Type::I64; count]);
        b.signature(&SignatureData { convention: Convention::Rust, variadic: None, result: nothing, params })
    };
    let [cleans, ends] = [true; 2].map(|cleanup| b.block(cleanup));
    let call = |b: &mut Builder, how: Flags, args: &[Value], cold: u32| {
        let (link, list, called) = (b.link(CALLED), b.list(args), signature(b, args.len()));
        b.push(Op::Call, how, Type::NOTHING, [link.0, list.0, called.0, cold]);
    };
    call(&mut b, Flags::LEAVES, &args, NONE);
    let link = b.link(CALLED);
    let function = b.push(Op::Link, Flags::NONE, Type::ADDRESS, [link.0, 0, 0, 0]);
    b.push(Op::Catch, Flags::NONE, Type::BOOL, [function.0, function.0, function.0, 0]);
    call(&mut b, Flags::NEVER, &args, NONE);
    for to in [cleans, ends] {
        let edge = b.edge(to, &[]);
        call(&mut b, Flags::CLEANS, &args, edge.0);
    }
    b.give_back(Some(args[0]));
    b.enter(cleans);
    call(&mut b, Flags::ABORTS, &args, NONE);
    b.push(Op::Resume, Flags::NONE, Type::NOTHING, [0; 4]);
    b.enter(ends);
    call(&mut b, Flags::NEVER | Flags::NO_RETURN, &[], NONE);
    b.push(Op::Unreachable, Flags::NONE, Type::NOTHING, [0; 4]);
    b.finish()
}

/// Adds a value to a sum, so that the order matters.
fn add(b: &mut Builder, sum: Value, value: Value) -> Value {
    let factor = b.number(Type::I64, FACTOR);
    let sum = b.two(Op::Mul, Flags::NONE, Type::I64, sum, factor);
    b.two(Op::Xor, Flags::NONE, Type::I64, sum, value)
}

/// So many different numbers that are all needed at the same time.
fn products(b: &mut Builder, from: Value, count: usize) -> Vec<Value> {
    let product = |n: usize| {
        let factor = b.number(Type::I64, 2 * n as u128 + 3);
        b.two(Op::Mul, Flags::NONE, Type::I64, from, factor)
    };
    (0..count).map(product).collect()
}

/// Gives some [assembly](crate::assembly::TEXTS) its arguments while so many other values are known, and adds up all of
/// them. What lies in memory is read before that and after it. If asked, all arguments of a type are the same value.
pub fn assembly(n: usize, busy: usize, is_same: bool) -> (Body, SignatureData) {
    let text = &TEXTS[n];
    let is_memory = matches!(text.does, Does::Memory(_));
    let params: Vec<Type> = text.takes.iter().map(|ty| if is_memory { Type::I64 } else { *ty }).collect();
    let (mut b, signature, params) = begin(&[&params[..], &[Type::I64]].concat());
    let (args, seed) = params.split_at(params.len() - 1);
    let mut sum = seed[0];
    let others = products(&mut b, seed[0], busy);

    let mut args = args.to_vec();
    if is_same {
        let first = |ty: &Type| text.takes.iter().position(|other| other == ty).expect("one of them");
        args = text.takes.iter().map(|ty| args[first(ty)]).collect();
    }
    let mut places: Vec<(Type, Value)> = Vec::new();
    let mut place = |b: &mut Builder, ty: Type| {
        let slot = b.slot(SlotData { ty: Type::I64, size: 8, align: 8 });
        let at = b.push(Op::Slot, Flags::NONE, Type::ADDRESS, [slot.0, 0, 0, 0]);
        places.push((ty, at));
        at
    };
    let load = |b: &mut Builder, ty: Type, at: Value| b.push(Op::Load, Flags::align(8), ty, [at.0, 0, 0, NONE]);
    if is_memory {
        let at = place(&mut b, Type::I64);
        b.push(Op::Store, Flags::align(8), Type::NOTHING, [at.0, args[0].0, 0, 0]);
        let before = load(&mut b, Type::I64, at);
        sum = add(&mut b, sum, before);
        args = vec![at];
    }
    for ty in text.the.operands.iter().filter_map(|operand| operand.gives) {
        let at = place(&mut b, ty);
        args.push(at);
    }
    let (link, list) = (b.link(ASSEMBLY + n as u32), b.list(&args));
    b.push(Op::Assembly, Flags::NEVER, Type::NOTHING, [link.0, list.0, 0, NONE]);
    for (ty, at) in places {
        let value = load(&mut b, ty, at);
        let value = match ty {
            Type::F32 => b.one(Op::Bits, Flags::NONE, Type::I32, value),
            Type::F64 => b.one(Op::Bits, Flags::NONE, Type::I64, value),
            _ => value,
        };
        let is_whole = matches!(ty, Type::I64 | Type::F64);
        let value = if is_whole { value } else { b.one(Op::Extend, Flags::NONE, Type::I64, value) };
        sum = add(&mut b, sum, value);
    }
    for other in others {
        sum = add(&mut b, sum, other);
    }
    b.give_back(Some(sum));
    (b.finish(), signature)
}

fn choose(b: &mut Builder, whether: Value, yes: (Block, &[Value]), no: (Block, &[Value])) {
    let edges = [b.edge(yes.0, yes.1), b.edge(no.0, no.1)];
    b.push(Op::Branch, Flags::NONE, Type::NOTHING, [whether.0, edges[0].0, edges[1].0, 0]);
}

/// One round less, and whether there is another one.
fn count_down(b: &mut Builder, left: Value) -> (Value, Value) {
    let (one, zero) = (b.number(Type::I64, 1), b.number(Type::I64, 0));
    let left = b.two(Op::Sub, Flags::NONE, Type::I64, left, one);
    (left, b.two(Op::Ne, Flags::NONE, Type::BOOL, left, zero))
}

/// A loop that hands its values on in another order each time, so all of them have to move at once. The result tells all
/// orders apart. The last argument is the number of rounds.
pub fn circle(types: &[Type], order: &[usize]) -> (Body, SignatureData) {
    let params: Vec<_> = types.iter().copied().chain([Type::I64]).collect();
    let (mut b, signature, first) = begin(&params);
    let [again, done] = [false; 2].map(|cleanup| b.block(cleanup));
    b.jump(again, &first);

    b.enter(again);
    let own: Vec<_> = params.iter().map(|ty| b.param(*ty)).collect();
    let (values, rounds) = own.split_at(types.len());
    let (left, goes) = count_down(&mut b, rounds[0]);
    let next: Vec<_> = order.iter().map(|from| values[*from]).chain([left]).collect();
    choose(&mut b, goes, (again, &next), (done, &[]));

    b.enter(done);
    let mut sum = b.number(Type::I64, 0);
    for value in values {
        let ty = b.body().inst(*value).ty;
        let part = match ty.as_scalar() {
            Some(Scalar::F64) => b.one(Op::Bits, Flags::NONE, Type::I64, *value),
            Some(Scalar::I128) => b.one(Op::Truncate, Flags::NONE, Type::I64, *value),
            Some(Scalar::I64) => *value,
            _ => b.one(Op::Extend, Flags::NONE, Type::I64, *value),
        };
        sum = add(&mut b, sum, part);
    }
    b.give_back(Some(sum));
    (b.finish(), signature)
}

/// Tells which of these numbers the first argument is, or that it is none of them. The result depends on the second
/// argument as well. Every other number has a block of its own, and the rest hand something on to a common one.
pub fn which(ty: Type, numbers: &[u128]) -> (Body, SignatureData) {
    let (mut b, signature, args) = begin(&[ty, Type::I64]);
    let own: Vec<_> = numbers.iter().step_by(2).map(|_| b.block(false)).collect();
    let common = b.block(false);
    let results = products(&mut b, args[1], numbers.len() + 1);
    let mut cases = Vec::new();
    for (n, number) in numbers.iter().enumerate() {
        let edge = if n % 2 == 0 { b.edge(own[n / 2], &[]) } else { b.edge(common, &[results[n]]) };
        cases.push((*number, edge));
    }
    let (cases, other) = (b.cases(&cases), b.edge(common, &[results[numbers.len()]]));
    b.push(Op::Switch, Flags::NONE, Type::NOTHING, [args[0].0, cases.0, other.0, 0]);
    for (n, block) in own.into_iter().enumerate() {
        b.enter(block);
        b.give_back(Some(results[2 * n]));
    }
    b.enter(common);
    let result = b.param(Type::I64);
    b.give_back(Some(result));
    (b.finish(), signature)
}

/// A loop with two ways in, like those of coroutines. `kept` values are needed in all rounds. On the first way they have
/// already been in the frame, on the second one they have only been in registers, and `busy` others drive them out.
///
/// The arguments are a number, which way to take, and the number of rounds.
pub fn two_ways_in(kept: usize, busy: usize) -> (Body, SignatureData) {
    let (mut b, signature, args) = begin(&[Type::I64, Type::BOOL, Type::I64]);
    let [first, top, middle, done] = [false; 4].map(|cleanup| b.block(cleanup));
    let kept = products(&mut b, args[0], kept);
    choose(&mut b, args[1], (first, &[]), (middle, &[args[2], args[0]]));

    let use_all = |b: &mut Builder, sum: Value| {
        let others = products(b, sum, busy);
        others.iter().chain(&kept).fold(sum, |sum, value| add(b, sum, *value))
    };
    b.enter(first);
    let sum = use_all(&mut b, args[0]);
    b.jump(top, &[args[2], sum]);

    b.enter(top);
    let (left, sum) = (b.param(Type::I64), b.param(Type::I64));
    let sum = use_all(&mut b, sum);
    b.jump(middle, &[left, sum]);

    b.enter(middle);
    let (left, sum) = (b.param(Type::I64), b.param(Type::I64));
    let (left, goes) = count_down(&mut b, left);
    choose(&mut b, goes, (top, &[left, sum]), (done, &[]));

    b.enter(done);
    b.give_back(Some(sum));
    (b.finish(), signature)
}

/// Addresses that take registers to make and go to other blocks more than once, on several ways.
///
/// The arguments are a number, which way to take, and an index below 8 for each address.
pub fn addresses(count: usize, busy: usize) -> (Body, SignatureData) {
    let params: Vec<_> = [Type::I64, Type::BOOL].into_iter().chain(vec![Type::I64; count]).collect();
    let (mut b, signature, args) = begin(&params);
    let [one, other, last] = [false; 3].map(|cleanup| b.block(cleanup));
    b.slot(SlotData { ty: Type::NOTHING, size: 64, align: 16 });
    let slot = b.push(Op::Slot, Flags::NONE, Type::ADDRESS, [0; 4]);
    for (n, value) in products(&mut b, args[0], 8).into_iter().enumerate() {
        b.push(Op::Store, Flags::align(8), Type::NOTHING, [slot.0, value.0, 0, 8 * n as u32]);
    }
    let made: Vec<_> =
        args[2..].iter().map(|index| b.push(Op::Index, Flags::NONE, Type::ADDRESS, [slot.0, index.0, 8, 0])).collect();
    choose(&mut b, args[1], (one, &made), (other, &made));

    let load_all = |b: &mut Builder, sum: Value, busy: usize, from: &[Value]| {
        let others = products(b, sum, busy);
        let sum = others.iter().fold(sum, |sum, value| add(b, sum, *value));
        from.iter().fold(sum, |sum, at| {
            let value = b.push(Op::Load, Flags::align(8), Type::I64, [at.0, 0, 0, NONE]);
            add(b, sum, value)
        })
    };
    for (block, busy) in [(one, busy), (other, busy + 1)] {
        b.enter(block);
        let own: Vec<_> = made.iter().map(|_| b.param(Type::ADDRESS)).collect();
        let sum = load_all(&mut b, args[0], busy, &own);
        let next: Vec<_> = [sum].iter().chain(&made).copied().collect();
        b.jump(last, &next);
    }
    b.enter(last);
    let sum = b.param(Type::I64);
    let own: Vec<_> = made.iter().map(|_| b.param(Type::ADDRESS)).collect();
    let sum = load_all(&mut b, sum, busy, &own);
    b.give_back(Some(sum));
    (b.finish(), signature)
}
