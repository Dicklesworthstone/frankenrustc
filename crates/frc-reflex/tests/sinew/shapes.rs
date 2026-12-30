//! Functions of a certain shape, for what random ones do too seldom.

use frc_sinew::ops::{Flags, Op};
use frc_sinew::*;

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
