//! Operations on vectors, made of operations on their lanes.
//!
//! No processor has every operation for vectors of every size, and most of them are rare. [`by_lane`] writes a body once
//! more without those that its target does not have. What is left does nothing with a vector but pass it on. The blocks
//! and edges stay as they are: where a mask decides whether memory is accessed, the access goes to a slot otherwise.

use crate::body::{Block, Body, Builder, Cases, Edge, Home, Inst, List, NONE, Slot, SlotData, Value};
use crate::ops::{Effect, Flags, Op, Word};
use crate::types::{Scalar, Type};

/// What is behind the first lanes of a slot needs no more than this.
const ALIGN: u64 = 16;

/// The same function without the operations on vectors that the target does not have. `keeps` says which ones it has.
/// Nothing if the body can stay as it is.
///
/// Every target has to pass vectors on: from block to block, to and from memory, and to other functions.
pub fn by_lane(body: &Body, keeps: impl Fn(&Body, &Inst) -> bool) -> Option<Body> {
    let is_vector = |value: Value| body.inst(value).ty.lanes().is_some();
    let splits = |inst: &Inst| {
        (inst.ty.lanes().is_some() || body.operands(inst).any(is_vector)) && !passes_on(inst.op) && !keeps(body, inst)
    };
    // Hardly any body has one.
    if !body.insts.iter().any(splits) {
        return None;
    }
    let splits: Vec<bool> = body.insts.iter().map(splits).collect();

    let mut is_whole = vec![false; body.insts.len()];
    for (inst, _) in body.insts.iter().zip(&splits).filter(|(_, splits)| !**splits) {
        body.operands(inst).for_each(|value| is_whole[value.index()] = true);
    }
    for variable in &body.variables {
        if let Home::Value(value) = variable.home {
            is_whole[value.index()] = true;
        }
    }

    let mut split = Split {
        old: body,
        new: Builder::again(body),
        is_whole,
        values: vec![NONE; body.insts.len()],
        lanes: vec![NONE; body.insts.len()],
        known: Vec::new(),
        placed: Vec::new(),
        rooms: Vec::new(),
    };
    let mut variables = body.variables.iter().peekable();
    let mut block = None;
    for (n, (inst, splits)) in body.insts.iter().zip(splits).enumerate() {
        if block != Some(inst.block) {
            block = Some(inst.block);
            split.enter(inst.block);
        }
        split.new.at = inst.at;
        let old = Value(n as u32);
        if splits {
            split.split(old, inst);
        } else {
            split.values[n] = split.copy(inst).0;
        }
        while let Some(variable) = variables.next_if(|variable| variable.from == old) {
            let home = match variable.home {
                Home::Value(value) => Home::Value(split.value(value)),
                home => home,
            };
            split.new.variable(variable.of, variable.part, home, body.numbers(variable.path));
        }
    }
    Some(split.new.finish())
}

/// Whether an operation takes a vector as it is, whatever is in it.
fn passes_on(op: Op) -> bool {
    matches!(op, Op::Param | Op::Undefined | Op::Opaque | Op::Load | Op::Store)
        || matches!(op.row().effect, Effect::Calls | Effect::Ends)
}

/// Slots of one size. Only the first `taken` hold something that the present block still needs.
struct Rooms {
    bytes: u64,
    slots: Vec<Slot>,
    taken: usize,
}

struct Split<'b> {
    old: &'b Body,
    new: Builder,
    /// Whether something that stays takes this value.
    is_whole: Vec<bool>,
    /// The new value for each old one. A vector that only its lanes are taken from has none.
    values: Vec<u32>,
    /// Where the lanes of a vector begin in `known`, for those that were computed one by one.
    lanes: Vec<u32>,
    known: Vec<Value>,
    /// The vectors that lie in a slot, and its address. That is only true until the block ends.
    placed: Vec<(Value, Value)>,
    rooms: Vec<Rooms>,
}

impl Split<'_> {
    fn enter(&mut self, block: Block) {
        self.new.enter(block);
        self.placed.clear();
        self.rooms.iter_mut().for_each(|rooms| rooms.taken = 0);
    }

    fn ty(&self, old: Value) -> Type {
        self.old.inst(old).ty
    }

    fn value(&self, old: Value) -> Value {
        let new = self.values[old.index()];
        assert!(new != NONE, "{old:?} was not needed as a whole");
        Value(new)
    }

    /// An instruction that stays, with the new values.
    fn copy(&mut self, inst: &Inst) -> Value {
        let mut words = inst.words;
        for (word, what) in words.iter_mut().zip(inst.op.row().words) {
            *word = match what {
                Word::Value => self.value(Value(*word)).0,
                Word::Maybe if *word != NONE => self.value(Value(*word)).0,
                Word::List => {
                    let values: Vec<Value> = self.old.list(List(*word)).map(|value| self.value(value)).collect();
                    self.new.list(&values).0
                }
                Word::Edge => self.edge(Edge(*word)).0,
                Word::Cold if *word != NONE => self.edge(Edge(*word)).0,
                Word::Cases => {
                    let old = self.old;
                    let cases: Vec<_> = old.cases(Cases(*word)).map(|(on, edge)| (on, self.edge(edge))).collect();
                    self.new.cases(&cases).0
                }
                _ => *word,
            };
        }
        self.new.push(inst.op, inst.flags, inst.ty, words)
    }

    fn edge(&mut self, edge: Edge) -> Edge {
        let (to, args) = self.old.edge(edge);
        let args: Vec<Value> = args.map(|value| self.value(value)).collect();
        self.new.edge(to, &args)
    }

    // -------------------------------------------------------------------------------- memory

    /// The address of a slot that nothing else needs in this block.
    fn room(&mut self, bytes: u64) -> Value {
        let at = self.rooms.iter().position(|rooms| rooms.bytes == bytes).unwrap_or_else(|| {
            self.rooms.push(Rooms { bytes, slots: Vec::new(), taken: 0 });
            self.rooms.len() - 1
        });
        let rooms = &mut self.rooms[at];
        if rooms.taken == rooms.slots.len() {
            let align = bytes.next_power_of_two().min(ALIGN);
            rooms.slots.push(self.new.slot(SlotData { ty: Type::NOTHING, size: bytes, align }));
        }
        let slot = rooms.slots[rooms.taken];
        rooms.taken += 1;
        self.new.push(Op::Slot, Flags::NONE, Type::ADDRESS, [slot.0, 0, 0, 0])
    }

    /// Lanes may have no value, so none of these accesses says that there is one.
    fn load(&mut self, ty: Type, at: Value, offset: u64, flags: Flags) -> Value {
        self.new.push(Op::Load, flags | Flags::PARTIAL, ty, [at.0, offset as u32, 0, NONE])
    }

    fn store(&mut self, value: Value, at: Value, offset: u64, flags: Flags) {
        self.new.push(Op::Store, flags, Type::NOTHING, [at.0, value.0, 0, offset as u32]);
    }

    /// Writes a value to an address in a slot.
    fn write(&mut self, old: Value, at: Value) {
        let ty = self.ty(old);
        let first = self.lanes[old.index()];
        if first == NONE {
            let align = Flags::align(ty.bytes().expect("a scalar or a vector").next_power_of_two().min(ALIGN));
            return self.store(self.value(old), at, 0, align);
        }
        let size = lane(ty).bytes();
        for n in 0..ty.lanes().expect("a vector") {
            self.store(self.known[(first + n) as usize], at, u64::from(n) * size, Flags::align(size.min(ALIGN)));
        }
    }

    /// The address of a slot that holds a value, until the block ends. Nobody may change it.
    fn place(&mut self, old: Value) -> Value {
        if let Some((_, at)) = self.placed.iter().find(|(value, _)| *value == old) {
            return *at;
        }
        let at = self.room(self.ty(old).bytes().expect("a scalar or a vector"));
        self.write(old, at);
        self.placed.push((old, at));
        at
    }

    // -------------------------------------------------------------------------------- lanes

    /// Lane `n` of a vector, or a scalar.
    fn lane(&mut self, old: Value, n: u32) -> Value {
        let ty = self.ty(old);
        if ty.lanes().is_none() {
            return self.value(old);
        }
        let first = self.lanes[old.index()];
        if first != NONE {
            return self.known[(first + n) as usize];
        }
        let (of, at) = (lane(ty), self.place(old));
        self.load(Type::scalar(of), at, u64::from(n) * of.bytes(), Flags::align(of.bytes().min(ALIGN)))
    }

    /// The result of an operation, lane by lane.
    fn give(&mut self, old: Value, lanes: impl IntoIterator<Item = Value>) {
        self.lanes[old.index()] = self.known.len() as u32;
        self.known.extend(lanes);
        self.give_whole(old);
    }

    /// The result of an operation, in a slot.
    fn give_from(&mut self, old: Value, at: Value) {
        self.placed.push((old, at));
        if !self.is_whole[old.index()] {
            // The slot may hold something else when somebody asks for a lane.
            let lanes: Vec<Value> = (0..self.count(old)).map(|n| self.lane(old, n)).collect();
            self.lanes[old.index()] = self.known.len() as u32;
            self.known.extend(lanes);
        }
        self.give_whole(old);
    }

    fn give_whole(&mut self, old: Value) {
        if self.is_whole[old.index()] {
            let (ty, at) = (self.ty(old), self.place(old));
            let align = Flags::align(ty.bytes().expect("a vector").next_power_of_two().min(ALIGN));
            self.values[old.index()] = self.load(ty, at, 0, align).0;
        }
    }

    fn count(&self, old: Value) -> u32 {
        self.ty(old).lanes().expect("a vector")
    }

    fn number(&mut self, of: Scalar, number: u32) -> Value {
        self.new.number(Type::scalar(of), number.into())
    }

    /// The lowest bits of an integer, or the same number with zeros above.
    fn resize(&mut self, value: Value, from: Scalar, to: Scalar) -> Value {
        match from.bytes().cmp(&to.bytes()) {
            std::cmp::Ordering::Less => self.new.one(Op::Extend, Flags::NONE, Type::scalar(to), value),
            std::cmp::Ordering::Equal => value,
            std::cmp::Ordering::Greater => self.new.one(Op::Truncate, Flags::NONE, Type::scalar(to), value),
        }
    }

    /// Whether lane `n` of a mask is set.
    fn is_set(&mut self, mask: Value, n: u32) -> Value {
        let (of, one) = (lane(self.ty(mask)), self.lane(mask, n));
        let zero = self.number(of, 0);
        self.new.two(Op::Ne, Flags::NONE, Type::BOOL, one, zero)
    }

    /// The address of lane `n` in memory if the mask has it, and otherwise the other one, which can always be accessed.
    fn guarded(&mut self, mask: Value, n: u32, at: Value, other: Value) -> Value {
        let is_set = self.is_set(mask, n);
        self.new.push(Op::Select, Flags::NONE, Type::ADDRESS, [is_set.0, at.0, other.0, 0])
    }

    fn offset(&mut self, at: Value, by: u64) -> Value {
        if by == 0 { at } else { self.new.push(Op::Offset, Flags::NONE, Type::ADDRESS, [at.0, by as u32, 0, 0]) }
    }

    /// The address of a lane whose number is computed.
    fn chosen(&mut self, at: Value, number: Value, of: Scalar) -> Value {
        let from = lane(self.ty(number));
        let number = self.resize(self.value(number), from, Scalar::I64);
        self.new.push(Op::Index, Flags::NONE, Type::ADDRESS, [at.0, number.0, of.bytes() as u32, 0])
    }

    /// All lanes of a vector put together, behind `first` if there is one.
    fn fold(&mut self, inst: &Inst, op: Op, first: Option<Value>, all: Value) -> Value {
        let count = self.count(all);
        let mut lanes = 0..count;
        let mut sum = first.unwrap_or_else(|| self.lane(all, lanes.next().expect("a vector has a lane")));
        for n in lanes {
            let next = self.lane(all, n);
            sum = self.new.two(op, inst.flags, inst.ty, sum, next);
        }
        sum
    }

    fn split(&mut self, old: Value, inst: &Inst) {
        let [a, b, c, _] = inst.words;
        let [first, second, third] = [a, b, c].map(Value);
        let scalar = match inst.op {
            Op::Splat => {
                let lanes = vec![self.value(first); self.count(old) as usize];
                return self.give(old, lanes);
            }
            Op::Lane => self.lane(first, b),
            Op::LaneAt => {
                let of = lane(inst.ty);
                let at = self.place(first);
                let at = self.chosen(at, second, of);
                self.load(inst.ty, at, 0, Flags::align(of.bytes().min(ALIGN)))
            }
            Op::SetLane => {
                let new = self.value(second);
                let lanes: Vec<Value> =
                    (0..self.count(old)).map(|n| if n == c { new } else { self.lane(first, n) }).collect();
                return self.give(old, lanes);
            }
            Op::SetLaneAt => {
                let of = lane(inst.ty);
                let room = self.room(inst.ty.bytes().expect("a vector"));
                self.write(first, room);
                let at = self.chosen(room, third, of);
                self.store(self.value(second), at, 0, Flags::align(of.bytes().min(ALIGN)));
                return self.give_from(old, room);
            }
            Op::Shuffle => {
                let (body, count) = (self.old, self.count(first));
                let take = |&n: &u32| if n < count { self.lane(first, n) } else { self.lane(second, n - count) };
                let lanes: Vec<Value> = body.numbers(List(c)).iter().map(take).collect();
                return self.give(old, lanes);
            }
            Op::Bits => {
                let at = self.place(first);
                if inst.ty.lanes().is_some() {
                    return self.give_from(old, at);
                }
                let align = inst.ty.bytes().expect("as many as the vector").next_power_of_two().min(ALIGN);
                self.load(inst.ty, at, 0, Flags::align(align))
            }
            Op::LaneBits => {
                let (from, to) = (lane(self.ty(first)), lane(inst.ty));
                let mut all = None;
                for n in 0..self.count(first) {
                    let one = self.lane(first, n);
                    let top = self.number(from, 8 * from.bytes() as u32 - 1);
                    let bit = self.new.two(Op::Shr, Flags::NONE, Type::scalar(from), one, top);
                    let mut bit = self.resize(bit, from, to);
                    if n != 0 {
                        let by = self.number(to, n);
                        bit = self.new.two(Op::Shl, Flags::NONE, inst.ty, bit, by);
                    }
                    all = Some(all.map_or(bit, |all| self.new.two(Op::Or, Flags::NONE, inst.ty, all, bit)));
                }
                all.expect("a vector has a lane")
            }
            Op::LanesOfBits => {
                let (from, to) = (lane(self.ty(first)), lane(inst.ty));
                let bits = self.value(first);
                let mut lanes = Vec::new();
                for n in 0..self.count(old) {
                    let by = self.number(from, n);
                    let bit = self.new.two(Op::Shr, Flags::NONE, Type::scalar(from), bits, by);
                    let one = self.number(from, 1);
                    let bit = self.new.two(Op::And, Flags::NONE, Type::scalar(from), bit, one);
                    let bit = self.resize(bit, from, to);
                    lanes.push(self.new.one(Op::Neg, Flags::NONE, Type::scalar(to), bit));
                }
                return self.give(old, lanes);
            }
            Op::ReduceAdd => self.fold(inst, Op::Add, None, first),
            Op::ReduceMul => self.fold(inst, Op::Mul, None, first),
            Op::ReduceAnd => self.fold(inst, Op::And, None, first),
            Op::ReduceOr => self.fold(inst, Op::Or, None, first),
            Op::ReduceXor => self.fold(inst, Op::Xor, None, first),
            Op::ReduceMin => self.fold(inst, Op::Min, None, first),
            Op::ReduceMax => self.fold(inst, Op::Max, None, first),
            Op::ReduceFloatAdd => self.fold(inst, Op::FloatAdd, Some(self.value(first)), second),
            Op::ReduceFloatMul => self.fold(inst, Op::FloatMul, Some(self.value(first)), second),
            Op::ReduceFloatMin => self.fold(inst, Op::FloatMin, None, first),
            Op::ReduceFloatMax => self.fold(inst, Op::FloatMax, None, first),
            Op::LoadLanes | Op::Gather => {
                let of = lane(inst.ty);
                let others = self.place(third);
                let flags = accesses(inst, inst.ty);
                let mut lanes = Vec::new();
                for n in 0..self.count(old) {
                    let by = u64::from(n) * of.bytes();
                    let from = self.lane(first, n);
                    let from = if inst.op == Op::Gather { from } else { self.offset(from, by) };
                    let other = self.offset(others, by);
                    let from = self.guarded(second, n, from, other);
                    lanes.push(self.load(Type::scalar(of), from, 0, flags));
                }
                return self.give(old, lanes);
            }
            Op::StoreLanes | Op::Scatter => {
                let ty = self.ty(second);
                let of = lane(ty);
                let nowhere = self.room(of.bytes());
                let flags = accesses(inst, ty);
                for n in 0..self.count(second) {
                    let to = self.lane(first, n);
                    let to = if inst.op == Op::Scatter { to } else { self.offset(to, u64::from(n) * of.bytes()) };
                    let to = self.guarded(third, n, to, nowhere);
                    let one = self.lane(second, n);
                    self.store(one, to, 0, flags);
                }
                return;
            }
            _ => {
                let ty = Type::scalar(lane(inst.ty));
                let compares = matches!(
                    inst.op,
                    Op::Eq | Op::Ne | Op::Lt | Op::Le | Op::FloatEq | Op::FloatNe | Op::FloatLt | Op::FloatLe
                );
                let mut lanes = Vec::new();
                for n in 0..self.count(old) {
                    let mut words = inst.words;
                    for (at, what) in inst.op.row().words.into_iter().enumerate() {
                        // What decides is a bool for scalars, and a mask for vectors.
                        let decides = inst.op == Op::Select && at == 0 && self.ty(first).lanes().is_some();
                        words[at] = match what {
                            Word::Value if decides => self.is_set(first, n).0,
                            Word::Value => self.lane(Value(words[at]), n).0,
                            _ => words[at],
                        };
                    }
                    lanes.push(if compares {
                        let holds = self.new.push(inst.op, inst.flags, Type::BOOL, words);
                        let one = self.new.one(Op::Extend, Flags::NONE, ty, holds);
                        self.new.one(Op::Neg, Flags::NONE, ty, one)
                    } else {
                        self.new.push(inst.op, inst.flags, ty, words)
                    });
                }
                return self.give(old, lanes);
            }
        };
        self.values[old.index()] = scalar.0;
    }
}

fn lane(ty: Type) -> Scalar {
    ty.lane().expect("a scalar or a vector")
}

/// The flags for an access to one lane of a type, from those of the access to all of them.
fn accesses(inst: &Inst, ty: Type) -> Flags {
    let size = lane(ty).bytes();
    let whole = if matches!(inst.op, Op::Gather | Op::Scatter) { size } else { ty.bytes().expect("a vector") };
    let align = inst.flags.aligned().unwrap_or(whole.next_power_of_two()).min(size);
    inst.flags.only(Flags::VOLATILE | Flags::NONTEMPORAL) | Flags::align(align)
}
