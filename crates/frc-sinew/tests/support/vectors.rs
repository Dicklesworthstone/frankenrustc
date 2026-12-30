//! Random functions that compute with vectors, for the interpreter and for generators.
//!
//! Each takes a number and makes bytes of it. What it gives back depends on all of these bytes, which it has changed by
//! then, and on its last values. In the middle there are two ways, and a loop around both. All of it is defined.

use frc_sinew::ops::{Flags, Op};
use frc_sinew::*;

use crate::support::Random;

const LANES: [u32; 9] = [1, 2, 3, 4, 7, 8, 16, 32, 64];
const INTS: [Scalar; 4] = [Scalar::I8, Scalar::I16, Scalar::I32, Scalar::I64];
/// The size of the memory, and that of the largest vector.
const ROOM: u32 = 256;
const MOST: u64 = 128;

pub fn signature() -> SignatureData {
    let number = (Type::I64, Pass::Plain);
    SignatureData { convention: Convention::Rust, variadic: None, result: number, params: vec![number] }
}

pub fn vectors(seed: u64) -> Body {
    let mut random = Random(seed);
    let mut b = Builder::new(State::Concrete);
    b.called_as(&signature(), false);
    let [entry, head, left, right, join, end] = [(); 6].map(|()| b.block(false));
    let room = b.slot(SlotData { ty: Type::NOTHING, size: ROOM.into(), align: 16 });
    let out = b.slot(SlotData { ty: Type::NOTHING, size: MOST, align: 16 });
    let steps = 1 + random.below(5);
    let mut the = Make { random: &mut random, b, room, values: Vec::new() };

    the.b.enter(entry);
    let seed = the.b.param(Type::I64);
    for n in 0..ROOM / 8 {
        let factor = the.number(Type::I64, 0x9e37_79b9_7f4a_7c15 ^ u64::from(n) << 40 | 1);
        let word = the.two(Op::Mul, seed, factor);
        let by = the.number(Type::I64, u64::from(n % 64));
        let word = the.two(Op::RotateLeft, word, by);
        the.store(word, room, 8 * n);
    }
    the.steps(steps);
    let zero = the.b.number(Type::I32, 0);
    let first = the.like_or_new();
    the.b.jump(head, &[zero, first]);

    the.b.enter(head);
    let count = the.b.param(Type::I32);
    let carried = the.b.param(the.ty(first));
    the.values.push(carried);
    the.steps(steps);
    let on = the.bool();
    let ways = [left, right].map(|way| the.b.edge(way, &[]).0);
    the.b.push(Op::Branch, Flags::NONE, Type::NOTHING, [on.0, ways[0], ways[1], 0]);

    let (known, joined) = (the.values.len(), the.any());
    for way in [left, right] {
        the.b.enter(way);
        the.steps(steps);
        let value = the.like(joined);
        the.b.jump(join, &[value]);
        the.values.truncate(known);
    }

    the.b.enter(join);
    let value = the.b.param(the.ty(joined));
    the.values.push(value);
    the.steps(steps);
    let one = the.b.number(Type::I32, 1);
    let count = the.two(Op::Add, count, one);
    let last = the.b.number(Type::I32, 3);
    let on = the.b.two(Op::Lt, Flags::NONE, Type::BOOL, count, last);
    let next = the.like(carried);
    let ways = [the.b.edge(head, &[count, next]).0, the.b.edge(end, &[]).0];
    the.b.push(Op::Branch, Flags::NONE, Type::NOTHING, [on.0, ways[0], ways[1], 0]);

    the.b.enter(end);
    the.steps(steps);
    let mut sum = seed;
    for n in the.values.len().saturating_sub(6)..the.values.len() {
        let value = the.values[n];
        let bytes = the.bytes(value);
        the.store(value, out, 0);
        sum = the.sum(sum, out, bytes as u32);
    }
    let sum = the.sum(sum, room, ROOM);
    the.b.give_back(Some(sum));
    the.b.finish()
}

struct Make<'r> {
    random: &'r mut Random,
    b: Builder,
    room: Slot,
    /// The vectors that are there everywhere from here on. All have integers in their lanes.
    values: Vec<Value>,
}

impl Make<'_> {
    fn ty(&self, value: Value) -> Type {
        self.b.body().inst(value).ty
    }

    fn lane(&self, value: Value) -> Scalar {
        self.ty(value).lane().expect("a scalar or a vector")
    }

    fn lanes(&self, value: Value) -> u32 {
        self.ty(value).lanes().expect("a vector")
    }

    fn bytes(&self, value: Value) -> u64 {
        self.ty(value).bytes().expect("a scalar or a vector")
    }

    fn number(&mut self, ty: Type, number: u64) -> Value {
        self.b.number(ty, number.into())
    }

    /// An operation on two values that gives a third one of their type.
    fn two(&mut self, op: Op, one: Value, other: Value) -> Value {
        self.b.two(op, Flags::NONE, self.ty(one), one, other)
    }

    fn signs(&mut self) -> Flags {
        self.random.one(&[Flags::NONE, Flags::SIGNED])
    }

    fn address(&mut self, slot: Slot, offset: u32) -> Value {
        self.b.push(Op::Slot, Flags::NONE, Type::ADDRESS, [slot.0, offset, 0, 0])
    }

    fn store(&mut self, value: Value, slot: Slot, offset: u32) {
        let at = self.address(slot, 0);
        self.b.push(Op::Store, Flags::align(1), Type::NOTHING, [at.0, value.0, 0, offset]);
    }

    fn load(&mut self, ty: Type, slot: Slot, offset: u32) -> Value {
        let at = self.address(slot, 0);
        self.b.push(Op::Load, Flags::align(1), ty, [at.0, offset, 0, NONE])
    }

    /// A number that depends on another one and on the first bytes of a slot.
    fn sum(&mut self, mut sum: Value, slot: Slot, bytes: u32) -> Value {
        let mut at = 0;
        while at < bytes {
            let of = INTS.into_iter().rfind(|of| at + of.bytes() as u32 <= bytes).expect("a byte is left");
            let mut word = self.load(Type::scalar(of), slot, at);
            if of != Scalar::I64 {
                word = self.b.one(Op::Extend, Flags::NONE, Type::I64, word);
            }
            let factor = self.number(Type::I64, 0x0000_0100_0000_01b3);
            sum = self.two(Op::Mul, sum, factor);
            sum = self.two(Op::Xor, sum, word);
            at += of.bytes() as u32;
        }
        sum
    }

    // -------------------------------------------------------------------------------- operands

    /// A type with these lanes, or with any number of them.
    fn some_type(&mut self, lanes: Option<u32>) -> Type {
        loop {
            let ty = Type::vector(self.random.one(&INTS), lanes.unwrap_or(self.random.one(&LANES)));
            if ty.bytes().is_some_and(|bytes| bytes <= MOST) {
                return ty;
            }
        }
    }

    fn loaded(&mut self, ty: Type) -> Value {
        let bytes = ty.bytes().expect("a vector") as u32;
        let offset = self.random.below((ROOM - bytes) as usize + 1) as u32;
        self.load(ty, self.room, offset)
    }

    fn any(&mut self) -> Value {
        let known = self.values.len();
        // Those that were made last are the most interesting ones.
        let from = if self.random.below(3) == 0 { 0 } else { known.saturating_sub(4) };
        self.values[from + self.random.below(known - from)]
    }

    fn like_or_new(&mut self) -> Value {
        if self.values.is_empty() {
            let ty = self.some_type(None);
            return self.loaded(ty);
        }
        self.any()
    }

    /// A value of the same type.
    fn like(&mut self, other: Value) -> Value {
        let ty = self.ty(other);
        let same: Vec<Value> = self.values.iter().copied().filter(|value| self.ty(*value) == ty).collect();
        if same.is_empty() || self.random.below(8) == 0 { self.loaded(ty) } else { self.random.one(&same) }
    }

    /// One of the lanes of a vector.
    fn some_lane(&mut self, of: Value) -> Value {
        let n = self.random.below(self.lanes(of) as usize) as u32;
        self.b.push(Op::Lane, Flags::NONE, Type::scalar(self.lane(of)), [of.0, n, 0, 0])
    }

    /// The number of a lane that a vector of this type has.
    fn some_number(&mut self, of: Value) -> Value {
        let from = self.any();
        let one = self.some_lane(from);
        let lanes = self.number(self.ty(one), self.lanes(of).into());
        self.two(Op::Rem, one, lanes)
    }

    fn bool(&mut self) -> Value {
        let from = self.any();
        let [one, other] = [(); 2].map(|()| self.some_lane(from));
        self.b.two(Op::Lt, Flags::NONE, Type::BOOL, one, other)
    }

    /// Which lanes to take, in the type of these values.
    fn mask(&mut self, of: Value) -> Value {
        let (one, other, signs) = (self.like(of), self.like(of), self.signs());
        let op = self.random.one(&[Op::Eq, Op::Ne, Op::Lt, Op::Le]);
        let flags = if matches!(op, Op::Lt | Op::Le) { signs } else { Flags::NONE };
        self.b.two(op, flags, self.ty(of), one, other)
    }

    fn splat(&mut self, value: Value, lanes: u32) -> Value {
        self.b.one(Op::Splat, Flags::NONE, Type::vector(self.lane(value), lanes), value)
    }

    // -------------------------------------------------------------------------------- steps

    fn steps(&mut self, count: usize) {
        for _ in 0..count {
            if self.values.is_empty() || self.random.below(12) == 0 {
                let ty = self.some_type(None);
                let new = self.loaded(ty);
                self.values.push(new);
            }
            let a = self.any();
            if let Some(value) = self.step(a) {
                self.values.push(value);
            }
        }
    }

    fn step(&mut self, a: Value) -> Option<Value> {
        let (ty, of, lanes) = (self.ty(a), self.lane(a), self.lanes(a));
        Some(match self.random.below(19) {
            0 | 1 => {
                let op = self.random.one(&[Op::Add, Op::Sub, Op::Mul, Op::And, Op::Or, Op::Xor]);
                let b = self.like(a);
                self.two(op, a, b)
            }
            2 => {
                let op = self.random.one(&[Op::Min, Op::Max, Op::AddLimited, Op::SubLimited]);
                let (b, signs) = (self.like(a), self.signs());
                self.b.two(op, signs, ty, a, b)
            }
            3 => {
                let op = self.random.one(&[Op::Shl, Op::Shr, Op::RotateLeft, Op::RotateRight]);
                let (b, signs) = (self.like(a), self.signs());
                let most = self.number(Type::scalar(of), 8 * of.bytes() - 1);
                let most = self.splat(most, lanes);
                let by = self.two(Op::And, b, most);
                self.b.two(op, if op == Op::Shr { signs } else { Flags::NONE }, ty, a, by)
            }
            4 => {
                let ops = [Op::Neg, Op::Not, Op::CountOnes, Op::LeadingZeros, Op::TrailingZeros, Op::ReverseBits];
                let op = self.random.one(&ops);
                self.b.one(op, Flags::NONE, ty, a)
            }
            5 => self.mask(a),
            6 => {
                let (mask, b) = (self.mask(a), self.like(a));
                self.b.push(Op::Select, Flags::NONE, ty, [mask.0, a.0, b.0, 0])
            }
            7 => {
                let (on, b) = (self.bool(), self.like(a));
                self.b.push(Op::Select, Flags::NONE, ty, [on.0, a.0, b.0, 0])
            }
            8 => {
                let (one, to) = (self.some_lane(a), self.some_type(None));
                self.splat(one, to.lanes().filter(|lanes| u64::from(*lanes) * of.bytes() <= MOST).unwrap_or(lanes))
            }
            9 => {
                let b = self.like(a);
                let (one, n) = (self.some_lane(b), self.random.below(lanes as usize) as u32);
                self.b.push(Op::SetLane, Flags::NONE, ty, [a.0, one.0, n, 0])
            }
            10 => {
                let (from, to, b) = (self.some_number(a), self.some_number(a), self.like(a));
                let one = self.b.two(Op::LaneAt, Flags::NONE, Type::scalar(of), a, from);
                self.b.push(Op::SetLaneAt, Flags::NONE, ty, [b.0, one.0, to.0, 0])
            }
            11 => {
                let b = self.like(a);
                let count = self.random.one(&LANES).min((MOST / of.bytes()) as u32);
                let numbers: Vec<u32> = (0..count).map(|_| self.random.below(2 * lanes as usize) as u32).collect();
                let numbers = self.b.numbers(&numbers);
                self.b.push(Op::Shuffle, Flags::NONE, Type::vector(of, count), [a.0, b.0, numbers.0, 0])
            }
            12 => {
                let has_room = |int: &Scalar| 8 * int.bytes() >= lanes.into();
                let all: Vec<Scalar> = INTS.into_iter().chain([Scalar::I128]).filter(has_room).collect();
                let number = self.random.one(&all);
                let from = if self.random.below(2) == 0 { self.mask(a) } else { a };
                let bits = self.b.one(Op::LaneBits, Flags::NONE, Type::scalar(number), from);
                if number != Scalar::I128 && self.random.below(2) == 0 {
                    // There is nothing above the bit of the last lane.
                    return Some(self.splat(bits, lanes.min((MOST / number.bytes()) as u32)));
                }
                let to = self.some_type(Some(lanes));
                self.b.one(Op::LanesOfBits, Flags::NONE, to, bits)
            }
            13 => {
                let ops = [Op::ReduceAdd, Op::ReduceMul, Op::ReduceAnd, Op::ReduceOr, Op::ReduceXor];
                let (op, signs) = (self.random.one(&ops), self.signs());
                let one = if self.random.below(3) == 0 {
                    let op = self.random.one(&[Op::ReduceMin, Op::ReduceMax]);
                    self.b.one(op, signs, Type::scalar(of), a)
                } else {
                    self.b.one(op, Flags::NONE, Type::scalar(of), a)
                };
                self.splat(one, lanes)
            }
            14 => {
                let fits = |to: &Scalar| ty.bytes().is_some_and(|bytes| bytes.is_multiple_of(to.bytes()));
                let to = self.random.one(&INTS.into_iter().filter(fits).collect::<Vec<_>>());
                let lanes = ty.bytes().expect("a vector") / to.bytes();
                self.b.one(Op::Bits, Flags::NONE, Type::vector(to, lanes as u32), a)
            }
            15 => {
                let to = self.some_type(Some(lanes));
                let signs = self.signs();
                match to.bytes().cmp(&ty.bytes()) {
                    std::cmp::Ordering::Less => self.b.one(Op::Truncate, Flags::NONE, to, a),
                    std::cmp::Ordering::Equal => return None,
                    std::cmp::Ordering::Greater => self.b.one(Op::Extend, signs, to, a),
                }
            }
            16 => {
                // The numbers are so small that no result is infinite or no number.
                let float = match MOST / u64::from(lanes) {
                    8.. => Scalar::F64,
                    4.. => Scalar::F32,
                    _ => return None,
                };
                let (float, b, signs) = (ty.with_lane(float), self.like(a), self.signs());
                let [one, other] = [a, b].map(|value| self.b.one(Op::IntToFloat, signs, float, value));
                let op = self.random.one(&[Op::FloatAdd, Op::FloatSub, Op::FloatMul, Op::FloatMin, Op::FloatMax]);
                let all = self.b.two(op, Flags::NONE, float, one, other);
                if self.random.below(2) == 0 {
                    let op = self.random.one(&[Op::FloatEq, Op::FloatNe, Op::FloatLt, Op::FloatLe]);
                    let to = Scalar::int(self.lane(all).bytes()).expect("an integer of this size");
                    self.b.two(op, Flags::NONE, ty.with_lane(to), one, all)
                } else {
                    self.b.one(Op::FloatToInt, signs, ty, all)
                }
            }
            17 => {
                let offset = self.random.below((u64::from(ROOM) - self.bytes(a)) as usize + 1) as u32;
                if self.random.below(2) == 0 {
                    self.store(a, self.room, offset);
                    return None;
                }
                let (at, mask, b) = (self.address(self.room, offset), self.mask(a), self.like(a));
                if self.random.below(2) == 0 {
                    self.b.push(Op::StoreLanes, Flags::align(1), Type::NOTHING, [at.0, a.0, mask.0, 0]);
                    return None;
                }
                self.b.push(Op::LoadLanes, Flags::align(1), ty, [at.0, mask.0, b.0, 0])
            }
            _ => {
                if u64::from(lanes) * 8 > MOST {
                    return None;
                }
                // Behind the first byte there are at least 128 others, and no lane has more than 8.
                let mut numbers = a;
                if of != Scalar::I64 {
                    numbers = self.b.one(Op::Extend, Flags::NONE, ty.with_lane(Scalar::I64), a);
                }
                let most = self.number(Type::I64, 127);
                let most = self.splat(most, lanes);
                let numbers = self.two(Op::And, numbers, most);
                let start = self.address(self.room, 0);
                let start = self.splat(start, lanes);
                let at = self.b.push(Op::Index, Flags::NONE, self.ty(start), [start.0, numbers.0, 1, 3]);
                let (mask, b) = (self.mask(a), self.like(a));
                if self.random.below(2) == 0 {
                    self.b.push(Op::Scatter, Flags::align(1), Type::NOTHING, [at.0, a.0, mask.0, 0]);
                    return None;
                }
                self.b.push(Op::Gather, Flags::align(1), ty, [at.0, mask.0, b.0, 0])
            }
        })
    }
}
