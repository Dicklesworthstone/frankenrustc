//! Random functions with any flow of control: blocks that several others lead to with different arguments, loops that
//! overlap or have more than one way in, and values that live through all of them.
//!
//! They come to an end, because every way back takes one from a number in memory. They have no undefined behaviour, and
//! their results do not depend on where memory is.

use std::collections::HashMap;

use frc_sinew::ops::{Flags, Op};
use frc_sinew::*;

use crate::support::Random;

const INTS: [Type; 4] = [Type::I8, Type::I16, Type::I32, Type::I64];
const TYPES: [Type; 11] = [
    Type::I8,
    Type::I16,
    Type::I32,
    Type::I32,
    Type::I64,
    Type::I64,
    Type::I128,
    Type::BOOL,
    Type::ADDRESS,
    Type::F32,
    Type::F64,
];

/// The size of a slot, and the largest distance from its beginning where 16 bytes still fit.
const ROOM: u64 = 64;
const LAST: u32 = 48;
/// The slots with numbers. Behind them are one with addresses and one that ends all loops.
const NUMBERS: u32 = 3;

struct Writer {
    random: Random,
    builder: Builder,
    /// What the present block can use.
    known: Vec<Value>,
    /// The slot of an address, if that is known, and how far it is from the beginning at most.
    places: HashMap<Value, (Option<u32>, u32)>,
}

/// Where a block goes on: forward, and perhaps back.
struct Ends {
    forward: Vec<usize>,
    back: Option<usize>,
}

/// A function with its signature, whose parameters are scalars.
pub fn function(seed: u64) -> (Body, SignatureData) {
    let mut random = Random(seed);
    let count = 2 + random.below(11);
    let ends = flow(&mut random, count);
    let above = dominators(&ends);

    let pass = |random: &mut Random, ty: Type| match ty.as_scalar() {
        Some(Scalar::Bool) => random.one(&[Pass::Plain, Pass::Zeros]),
        Some(of) if of.is_int() && of.bytes() < 8 => random.one(&[Pass::Plain, Pass::Zeros, Pass::Sign]),
        _ => Pass::Plain,
    };
    let params = (0..random.below(11))
        .map(|_| {
            let ty = random.one(&TYPES);
            (ty, pass(&mut random, ty))
        })
        .filter(|(ty, _)| *ty != Type::ADDRESS)
        .collect::<Vec<_>>();
    let ty = random.one(&[
        Type::NOTHING,
        Type::I8,
        Type::I32,
        Type::I64,
        Type::I64,
        Type::I128,
        Type::F64,
        Type::tuple(&[Scalar::I64, Scalar::I32]),
        Type::tuple(&[Scalar::F64, Scalar::I64]),
    ]);
    let result = (ty, pass(&mut random, ty));
    let signature = SignatureData { convention: Convention::Rust, variadic: None, result, params };

    let mut builder = Builder::new(State::Concrete);
    for _ in 0..=NUMBERS {
        builder.slot(SlotData { ty: Type::NOTHING, size: ROOM, align: 16 });
    }
    builder.slot(SlotData { ty: Type::I32, size: 4, align: 4 });
    builder.called_as(&signature, false);
    let blocks: Vec<Block> = (0..count).map(|_| builder.block(false)).collect();
    let mut w = Writer { random, builder, known: Vec::new(), places: HashMap::new() };

    // What an edge to each block hands on.
    let args: Vec<Vec<Type>> =
        (0..count).map(|_| (0..w.random.below(6)).map(|_| w.random.one(&TYPES)).collect()).collect();
    let mut own: Vec<Vec<Value>> = Vec::new();
    let mut params_of: Vec<Vec<Value>> = Vec::new();
    for n in 0..count {
        w.builder.enter(blocks[n]);
        w.known = (0..n).filter(|other| above[n] & 1 << other != 0).flat_map(|other| own[other].clone()).collect();
        let before = w.known.len();
        let types = if n == 0 { signature.params.iter().map(|(ty, _)| *ty).collect() } else { args[n].clone() };
        for ty in types {
            let value = w.builder.param(ty);
            w.known.push(value);
            w.places.insert(value, (None, LAST));
        }
        params_of.push(w.known[before..].to_vec());
        if n == 0 {
            w.begin();
        }
        for _ in 0..w.random.below(9) {
            w.anything();
        }
        if n + 1 == count {
            w.give_back(ty);
        } else {
            w.end(&ends[n], |to| (blocks[to], &args[to], params_of.get(to).map_or(&[][..], |params| params)));
        }
        own.push(w.known[before..].to_vec());
    }
    (w.builder.finish(), signature)
}

fn flow(random: &mut Random, count: usize) -> Vec<Ends> {
    let mut ends: Vec<Ends> = (1..count).map(|_| Ends { forward: Vec::new(), back: None }).collect();
    // One of the blocks before leads to each.
    for n in 1..count {
        let from = if random.below(2) == 0 { n - 1 } else { random.below(n) };
        ends[from].forward.push(n);
    }
    for (n, ends) in ends.iter_mut().enumerate() {
        if ends.forward.is_empty() || random.below(3) == 0 {
            ends.forward.push(n + 1 + random.below(count - n - 1));
        }
        if n > 0 && random.below(2) == 0 {
            ends.back = Some(1 + random.below(n));
        }
    }
    ends
}

/// All bits that it takes to choose one of these edges.
fn most(edges: &[Edge]) -> u128 {
    edges.len().next_power_of_two() as u128 - 1
}

/// The blocks that control has passed whenever it is in a block, one bit for each.
fn dominators(ends: &[Ends]) -> Vec<u32> {
    let mut above = vec![u32::MAX; ends.len() + 1];
    above[0] = 1;
    loop {
        let before = above.clone();
        for n in 1..above.len() {
            let leads = |ends: &Ends| ends.forward.iter().chain(&ends.back).any(|to| *to == n);
            let through =
                (0..ends.len()).filter(|from| leads(&ends[*from])).fold(u32::MAX, |all, from| all & above[from]);
            above[n] = through | 1 << n;
        }
        if above == before {
            return above;
        }
    }
}

impl Writer {
    fn ty(&self, value: Value) -> Type {
        self.builder.body().inst(value).ty
    }

    fn push(&mut self, op: Op, flags: Flags, ty: Type, words: [u32; 4]) -> Value {
        let value = self.builder.push(op, flags, ty, words);
        if !ty.is_nothing() && ty.as_scalar().is_some() {
            self.known.push(value);
        }
        value
    }

    fn number(&mut self, ty: Type) -> Value {
        let of = ty.as_scalar().expect("a scalar");
        let all = mask(of);
        let wide = u128::from(self.random.0) << 64 | u128::from(self.random.0.rotate_left(23));
        let bits = match self.random.below(6) {
            0 => 0,
            1 => 1,
            2 => all,
            3 => all >> 1,
            4 => (all >> 1) + 1,
            _ => wide,
        };
        let value = self.builder.number(ty, bits & all);
        self.known.push(value);
        value
    }

    fn address(&mut self, slot: u32, offset: u32) -> Value {
        let value = self.push(Op::Slot, Flags::NONE, Type::ADDRESS, [slot, offset, 0, 0]);
        self.places.insert(value, (Some(slot), offset));
        value
    }

    /// A value of this type that is known here, or a new one.
    fn some(&mut self, ty: Type) -> Value {
        let fitting: Vec<_> = self.known.iter().copied().filter(|value| self.ty(*value) == ty).collect();
        if !fitting.is_empty() && self.random.below(8) != 0 {
            return self.random.one(&fitting);
        }
        if ty == Type::ADDRESS {
            let (slot, offset) = (self.random.below(NUMBERS as usize), self.random.below(LAST as usize + 1));
            return self.address(slot as u32, offset as u32);
        }
        self.number(ty)
    }

    /// Gives all memory a value.
    fn begin(&mut self) {
        for slot in 0..NUMBERS {
            for n in 0..4 {
                let (at, value) = (self.address(slot, 0), self.some(Type::I128));
                self.store(at, value, 16 * n);
            }
        }
        for n in 0..8 {
            let value = self.some(Type::ADDRESS);
            // Nobody else may know this slot, or an address would be loaded as a number.
            let at = self.builder.push(Op::Slot, Flags::NONE, Type::ADDRESS, [NUMBERS, 8 * n, 0, 0]);
            self.store(at, value, 0);
        }
        let rounds = self.random.below(30) as u128;
        let rounds = self.builder.number(Type::I32, rounds);
        let at = self.builder.push(Op::Slot, Flags::NONE, Type::ADDRESS, [NUMBERS + 1, 0, 0, 0]);
        self.store(at, rounds, 0);
    }

    fn store(&mut self, at: Value, value: Value, offset: u32) {
        self.builder.push(Op::Store, Flags::align(1), Type::NOTHING, [at.0, value.0, 0, offset]);
    }

    fn load(&mut self, ty: Type, at: Value, offset: u32) -> Value {
        self.push(Op::Load, Flags::align(1), ty, [at.0, offset, 0, NONE])
    }

    fn anything(&mut self) {
        let int = self.random.one(&INTS);
        let any_int = self.random.one(&[Type::I8, Type::I16, Type::I32, Type::I64, Type::I128]);
        let signed = self.random.one(&[Flags::NONE, Flags::SIGNED]);
        match self.random.below(20) {
            0..=2 => {
                let (a, b) = (self.some(any_int), self.some(any_int));
                let op = self.random.one(&[Op::Add, Op::Sub, Op::And, Op::Or, Op::Xor]);
                self.push(op, Flags::NONE, any_int, [a.0, b.0, 0, 0]);
            }
            3 => {
                let (a, b) = (self.some(int), self.some(int));
                self.push(Op::Mul, Flags::NONE, int, [a.0, b.0, 0, 0]);
            }
            4 | 5 => {
                let (a, by) = (self.some(int), self.random.one(&INTS));
                let b = if self.random.below(6) == 0 && by == int { a } else { self.some(by) };
                if self.random.below(2) == 0 {
                    self.push(Op::Shl, Flags::NONE, int, [a.0, b.0, 0, 0]);
                } else {
                    self.push(Op::Shr, signed, int, [a.0, b.0, 0, 0]);
                }
            }
            6 => {
                let ty = self.random.one(&[any_int, Type::BOOL]);
                let a = self.some(ty);
                self.push(Op::Not, Flags::NONE, ty, [a.0, 0, 0, 0]);
                let a = self.some(int);
                self.push(Op::Neg, Flags::NONE, int, [a.0, 0, 0, 0]);
            }
            7 | 8 => {
                let (a, b) = (self.some(any_int), self.some(any_int));
                let of = any_int.as_scalar().expect("a scalar");
                let op = self.random.one(&[Op::AddOver, Op::SubOver]);
                let both = self.push(op, signed, Type::tuple(&[of, Scalar::Bool]), [a.0, b.0, 0, 0]);
                self.push(Op::Part, Flags::NONE, Type::BOOL, [both.0, 1, 0, 0]);
                if self.random.below(3) != 0 {
                    self.push(Op::Part, Flags::NONE, any_int, [both.0, 0, 0, 0]);
                }
            }
            9 | 10 => {
                let ty = self.random.one(&[Type::I8, Type::I16, Type::I32, Type::I64, Type::BOOL]);
                self.compare(ty);
            }
            11 | 12 => {
                let ty = self.random.one(&TYPES);
                let (a, b) = (self.some(ty), self.some(ty));
                let whether = if self.random.below(2) == 0 { self.compare(int) } else { self.some(Type::BOOL) };
                let value = self.push(Op::Select, Flags::NONE, ty, [whether.0, a.0, b.0, 0]);
                self.places.insert(value, (None, LAST));
            }
            13 => {
                let wide = self.random.one(&[Type::I16, Type::I32, Type::I64, Type::I128]);
                let narrow = self.random.one(&[Type::BOOL, Type::I8, Type::I16, Type::I32, Type::I64]);
                if narrow.bytes() < wide.bytes() {
                    let a = self.some(narrow);
                    self.push(Op::Extend, signed, wide, [a.0, 0, 0, 0]);
                    let a = self.some(wide);
                    self.push(Op::Truncate, Flags::NONE, narrow, [a.0, 0, 0, 0]);
                }
            }
            14 => {
                let (int, float) = self.random.one(&[(Type::I32, Type::F32), (Type::I64, Type::F64)]);
                let (a, b) = (self.some(int), self.some(float));
                self.push(Op::Bits, Flags::NONE, float, [a.0, 0, 0, 0]);
                self.push(Op::Bits, Flags::NONE, int, [b.0, 0, 0, 0]);
            }
            15 => {
                let ty =
                    self.random.one(&[Type::I8, Type::I16, Type::I32, Type::I64, Type::I128, Type::F32, Type::F64]);
                let at = self.some(Type::ADDRESS);
                self.load(ty, at, 0);
            }
            16 => {
                let ty = self.random.one(&TYPES);
                let at = self.some(Type::ADDRESS);
                if ty != Type::ADDRESS {
                    let value = self.some(ty);
                    self.store(at, value, 0);
                }
            }
            17 => {
                let (n, value) = (self.random.below(8) as u32, self.some(Type::ADDRESS));
                let at = self.builder.push(Op::Slot, Flags::NONE, Type::ADDRESS, [NUMBERS, 0, 0, 0]);
                self.store(at, value, 8 * n);
                let n = self.random.below(8) as u32;
                let value = self.load(Type::ADDRESS, at, 8 * n);
                self.places.insert(value, (None, LAST));
            }
            _ => self.further(),
        }
    }

    fn compare(&mut self, ty: Type) -> Value {
        let (a, b) = (self.some(ty), self.some(ty));
        let (op, flags) = self.random.one(&[
            (Op::Eq, Flags::NONE),
            (Op::Ne, Flags::NONE),
            (Op::Lt, Flags::NONE),
            (Op::Lt, Flags::SIGNED),
            (Op::Le, Flags::NONE),
            (Op::Le, Flags::SIGNED),
        ]);
        let flags = if ty == Type::BOOL { Flags::NONE } else { flags };
        self.push(op, flags, Type::BOOL, [a.0, b.0, 0, 0])
    }

    /// An address that is made from another one.
    fn further(&mut self) {
        let base = self.some(Type::ADDRESS);
        let (slot, at) = self.places[&base];
        let left = LAST - at;
        if self.random.below(3) == 0 {
            let more = self.random.below(left as usize + 1) as u32;
            let value = self.push(Op::Offset, Flags::NONE, Type::ADDRESS, [base.0, more, 0, 0]);
            self.places.insert(value, (slot, at + more));
            return;
        }
        // The index is one of 0 to 3, or of 0 and 1.
        let times = self.random.one(&[1, 2, 3, 4, 5, 8]);
        let most = if 3 * times <= left { 3 } else { 1 };
        if most * times > left {
            return;
        }
        let (any, limit) = (self.some(Type::I64), self.builder.number(Type::I64, most.into()));
        let index = self.push(Op::And, Flags::NONE, Type::I64, [any.0, limit.0, 0, 0]);
        let more = self.random.below((left - most * times) as usize + 1) as u32;
        let value = self.push(Op::Index, Flags::NONE, Type::ADDRESS, [base.0, index.0, times, more]);
        self.places.insert(value, (slot, at + most * times + more));
    }

    /// Ends a block that does not return. `about` says which block that is, and what it gets.
    fn end<'a>(&mut self, ends: &Ends, about: impl Fn(usize) -> (Block, &'a [Type], &'a [Value])) {
        let edge = |w: &mut Self, to: usize| {
            let (block, types, params) = about(to);
            let args: Vec<_> = types
                .iter()
                .map(|ty| {
                    // Back to a loop, its own arguments go around, each one often to the place of another.
                    let around: Vec<_> =
                        params.iter().copied().filter(|value| w.known.contains(value) && w.ty(*value) == *ty).collect();
                    if !around.is_empty() && w.random.below(2) == 0 { w.random.one(&around) } else { w.some(*ty) }
                })
                .collect();
            w.builder.edge(block, &args)
        };
        let forward: Vec<Edge> = ends.forward.iter().map(|to| edge(self, *to)).collect();
        let back = ends.back.map(|to| edge(self, to));
        let whether = match self.random.below(3) {
            0 => self.some(Type::BOOL),
            _ => {
                let ty = self.random.one(&INTS);
                self.compare(ty)
            }
        };
        let Some(back) = back else {
            match forward[..] {
                [to] => self.builder.push(Op::Jump, Flags::NONE, Type::NOTHING, [to.0, 0, 0, 0]),
                [to, other] if self.random.below(3) != 0 => {
                    self.builder.push(Op::Branch, Flags::NONE, Type::NOTHING, [whether.0, to.0, other.0, 0])
                }
                _ => {
                    let ty = self.random.one(&INTS);
                    let on = self.some(ty);
                    let limit = self.builder.number(ty, most(&forward));
                    let on = self.push(Op::And, Flags::NONE, ty, [on.0, limit.0, 0, 0]);
                    self.switch(on, &forward, None)
                }
            };
            return;
        };
        // Only so many rounds.
        let at = self.builder.push(Op::Slot, Flags::NONE, Type::ADDRESS, [NUMBERS + 1, 0, 0, 0]);
        let left = self.builder.push(Op::Load, Flags::align(4), Type::I32, [at.0, 0, 0, NONE]);
        let (one, zero) = (self.builder.number(Type::I32, 1), self.builder.number(Type::I32, 0));
        let left = self.builder.two(Op::Sub, Flags::NONE, Type::I32, left, one);
        self.store(at, left, 0);
        let goes = self.builder.two(Op::Lt, Flags::SIGNED, Type::BOOL, zero, left);
        if let [to] = forward[..] {
            let whether = self.builder.two(Op::And, Flags::NONE, Type::BOOL, goes, whether);
            if self.random.below(2) == 0 {
                self.builder.push(Op::Branch, Flags::NONE, Type::NOTHING, [whether.0, back.0, to.0, 0]);
            } else {
                let not = self.builder.one(Op::Not, Flags::NONE, Type::BOOL, whether);
                self.builder.push(Op::Branch, Flags::NONE, Type::NOTHING, [not.0, to.0, back.0, 0]);
            }
            return;
        }
        let ty = self.random.one(&INTS);
        let on = self.some(ty);
        let limit = self.builder.number(ty, most(&forward));
        let again = self.builder.number(ty, mask(ty.as_scalar().expect("a scalar")));
        let on = self.push(Op::And, Flags::NONE, ty, [on.0, limit.0, 0, 0]);
        let words = [whether.0, again.0, on.0, 0];
        let on = self.builder.push(Op::Select, Flags::NONE, ty, words);
        let words = [goes.0, on.0, limit.0, 0];
        let on = self.builder.push(Op::Select, Flags::NONE, ty, words);
        self.switch(on, &forward, Some(back));
    }

    /// `on` is not more than [`most`], or has all bits set to go back.
    fn switch(&mut self, on: Value, forward: &[Edge], back: Option<Edge>) -> Value {
        let all = mask(self.ty(on).as_scalar().expect("a scalar"));
        let (last, first) = forward.split_last().expect("there is always a way forward");
        let mut cases: Vec<_> = (0..).zip(first.iter().copied()).collect();
        let way_back = back.map(|back| (all, back));
        if self.random.below(2) == 0 {
            cases.extend(way_back)
        } else {
            cases.splice(0..0, way_back).for_each(drop)
        }
        let cases = self.builder.cases(&cases);
        self.builder.push(Op::Switch, Flags::NONE, Type::NOTHING, [on.0, cases.0, last.0, 0])
    }

    /// The bits of a value in 64 bits.
    fn whole(&mut self, value: Value) -> Value {
        let ty = self.ty(value);
        match ty.as_scalar().expect("a scalar") {
            Scalar::I64 => value,
            Scalar::F64 => self.builder.one(Op::Bits, Flags::NONE, Type::I64, value),
            Scalar::F32 => {
                let bits = self.builder.one(Op::Bits, Flags::NONE, Type::I32, value);
                self.builder.one(Op::Extend, Flags::NONE, Type::I64, bits)
            }
            Scalar::I128 => {
                let at = self.builder.push(Op::Slot, Flags::NONE, Type::ADDRESS, [0, 0, 0, 0]);
                let load = |w: &mut Self, offset| {
                    w.builder.push(Op::Load, Flags::align(1), Type::I64, [at.0, offset, 0, NONE])
                };
                let below = [load(self, 0), load(self, 8)];
                self.store(at, value, 0);
                let halves = [load(self, 0), load(self, 8)];
                self.store(at, below[0], 0);
                self.store(at, below[1], 8);
                self.builder.two(Op::Sub, Flags::NONE, Type::I64, halves[0], halves[1])
            }
            _ => self.builder.one(Op::Extend, Flags::SIGNED, Type::I64, value),
        }
    }

    /// Puts what is known and what is in memory into the result.
    fn give_back(&mut self, ty: Type) {
        let mut sums = [self.some(Type::I64), self.some(Type::I64)];
        let mut add = |w: &mut Self, value: Value| {
            let factor = w.builder.number(Type::I64, 0x9e37_79b9_7f4a_7c15);
            let sum = w.builder.two(Op::Mul, Flags::NONE, Type::I64, sums[0], factor);
            sums[0] = w.builder.two(Op::Xor, Flags::NONE, Type::I64, sum, value);
            sums.swap(0, 1);
        };
        for _ in 0..self.random.below(12) {
            let of = self.random.one(&TYPES);
            if of != Type::ADDRESS {
                let value = self.some(of);
                let value = self.whole(value);
                add(self, value);
            }
        }
        for slot in 0..NUMBERS {
            let at = self.builder.push(Op::Slot, Flags::NONE, Type::ADDRESS, [slot, 0, 0, 0]);
            for n in 0..8 {
                let value = self.builder.push(Op::Load, Flags::align(8), Type::I64, [at.0, 8 * n, 0, NONE]);
                add(self, value);
            }
        }
        let parts: Vec<Value> = match ty.kind() {
            Kind::Nothing => return self.builder.give_back(None),
            Kind::Scalar(of) => vec![self.part(sums, of)],
            Kind::Tuple { parts } => {
                let of: Vec<_> = (0..parts).map(|n| ty.part(n).and_then(Type::as_scalar).expect("a scalar")).collect();
                of.into_iter()
                    .map(|of| {
                        sums.swap(0, 1);
                        self.part(sums, of)
                    })
                    .collect()
            }
            _ => unreachable!("no result here has another type"),
        };
        let value = match parts[..] {
            [one] => one,
            _ => {
                let list = self.builder.list(&parts);
                self.builder.push(Op::Tuple, Flags::NONE, ty, [list.0, 0, 0, 0])
            }
        };
        self.builder.give_back(Some(value));
    }

    fn part(&mut self, sums: [Value; 2], of: Scalar) -> Value {
        match of {
            Scalar::I64 => sums[0],
            Scalar::F64 => self.builder.one(Op::Bits, Flags::NONE, Type::F64, sums[0]),
            Scalar::I128 => {
                let halves = sums.map(|sum| self.builder.one(Op::Extend, Flags::SIGNED, Type::I128, sum));
                self.builder.two(Op::Xor, Flags::NONE, Type::I128, halves[0], halves[1])
            }
            of => self.builder.one(Op::Truncate, Flags::NONE, Type::scalar(of), sums[0]),
        }
    }
}
