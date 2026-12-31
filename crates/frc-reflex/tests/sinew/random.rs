//! Random functions with any flow of control: blocks that several others lead to with different arguments, loops that
//! overlap or have more than one way in, and values that live through all of them.
//!
//! They come to an end, because every way back takes one from a number in memory. They have no undefined behaviour, and
//! their results do not depend on where memory is.
//!
//! What may panic often has a cleanup, which does whatever the rest of a function does, with all values that are known on
//! each way to it.

use std::collections::HashMap;

use frc_sinew::ops::{Flags, Op};
use frc_sinew::*;

use crate::assembly::{ASSEMBLY, TEXTS};
use crate::support::Random;
use crate::world::{ALWAYS, CALLED, ENDS, FIXED, PANICS, THROWS};

const INTS: [Type; 4] = [Type::I8, Type::I16, Type::I32, Type::I64];
const ALL_INTS: [Type; 5] = [Type::I8, Type::I16, Type::I32, Type::I64, Type::I128];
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
/// The slots with numbers. Behind them are one with addresses, one that ends all loops, and one for the results of assembly.
const NUMBERS: u32 = 3;
/// How many blocks clean up after panics at most.
const CLEANUPS: usize = 6;

/// The copies on the stack that a function may get.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Copies {
    None,
    /// As large as a slot, so that a function can do with them what it does with its own.
    Rooms,
    /// Of any size.
    Any,
}

/// Something to call.
struct Callee {
    /// Its number in the world of the interpreter.
    number: u32,
    signature: SignatureData,
    /// Whether the last argument says where the caller stands in the source.
    is_located: bool,
}

/// Everything that a function can call.
#[derive(Default)]
struct Others {
    callees: Vec<Callee>,
    /// Functions for [`Op::Catch`], and one that it can give a panic to.
    tries: Vec<u32>,
    handler: u32,
    /// One that takes an address and always panics.
    always: u32,
}

/// A block that some panics lead to.
struct Cleanup {
    block: Block,
    args: Vec<Type>,
    /// What is known on each way here, and the cleanups that each of them has passed.
    known: Vec<Value>,
    above: Vec<usize>,
    params: Vec<Value>,
}

struct Writer<'c> {
    random: Random,
    builder: Builder,
    others: &'c Others,
    /// How many ways back a call of this function takes at most.
    rounds: usize,
    /// What the present block can use.
    known: Vec<Value>,
    /// The slot of an address, if that is known, and how far it is from the beginning at most.
    places: HashMap<Value, (Option<u32>, u32)>,
    /// Whether this function has something to clean up, all blocks for that so far, and which of them is written now.
    cleans: bool,
    cleanups: Vec<Cleanup>,
    present: Option<usize>,
}

/// Where a block goes on: forward, and perhaps back.
struct Ends {
    forward: Vec<usize>,
    back: Option<usize>,
}

/// Functions that call each other by their places here, and those of the world whose signatures are in `called`.
pub struct Program {
    pub bodies: Vec<(Body, SignatureData)>,
    pub called: Vec<SignatureData>,
    /// Which calls of those panic.
    pub throws: u64,
}

pub fn program(seed: u64) -> Program {
    let mut random = Random(seed);
    let mut called: Vec<_> = (0..1 + random.below(4)).map(|_| signature(&mut random, 15, Copies::Any).0).collect();
    let mut others = Others::default();
    for (number, signature) in (0..).zip(&called) {
        let number = number + random.one(&[CALLED, THROWS, THROWS]);
        others.callees.push(Callee { number, signature: signature.clone(), is_located: false });
    }
    // What gets one address, and what gets a panic as well.
    let [tried, handler] = [1, 2].map(|count| {
        let params = vec![(Type::ADDRESS, Pass::Plain); count];
        let result = (Type::NOTHING, Pass::Plain);
        called.push(SignatureData { convention: Convention::Rust, variadic: None, result, params });
        called.len() as u32 - 1
    });
    others.tries = [CALLED, THROWS, THROWS, ALWAYS].map(|first| first + tried).to_vec();
    others.handler = CALLED + handler;
    others.always = ALWAYS + tried;
    let count = 1 + random.below(3);
    let mut bodies = Vec::new();
    // The last one first, so that each one calls only others that are there already, and the calls come to an end.
    for number in (0..count as u32).rev() {
        // How the first one is called says the test, which has no copies to hand on.
        let copies = if number == 0 { Copies::None } else { Copies::Rooms };
        let rounds = if number == 0 { 12 } else { 3 };
        let mut next = Random(random.below(1 << 40) as u64 | 1);
        // Some can be tried. Their only argument says where they were called.
        let is_tried = number != 0 && random.below(3) == 0;
        let (signature, is_located) =
            if is_tried { (called[tried as usize].clone(), true) } else { signature(&mut next, 11, copies) };
        let body = body(next, &others, &signature, is_located, rounds);
        others.tries.extend(is_tried.then_some(number));
        others.callees.push(Callee { number, signature: signature.clone(), is_located });
        bodies.insert(0, (body, signature));
    }
    let mut word = || random.below(1 << 32) as u64 | (random.below(1 << 32) as u64) << 32;
    let words = [word(), word(), word()];
    let throws = random.one(&[0, words[0], words[0] & words[1], words[0] & words[1] & words[2]]);
    Program { bodies, called, throws }
}

/// A function that calls nobody, with its signature, whose parameters are scalars.
pub fn function(seed: u64) -> (Body, SignatureData) {
    let mut random = Random(seed);
    let (signature, is_located) = signature(&mut random, 11, Copies::None);
    (body(random, &Others::default(), &signature, is_located, 30), signature)
}

/// A signature, and whether its last argument says where the caller stands in the source.
fn signature(random: &mut Random, most: usize, copies: Copies) -> (SignatureData, bool) {
    let pass = |random: &mut Random, ty: Type| match ty.as_scalar() {
        Some(Scalar::Bool) => random.one(&[Pass::Plain, Pass::Zeros]),
        Some(of) if of.is_int() && of.bytes() < 8 => random.one(&[Pass::Plain, Pass::Zeros, Pass::Sign]),
        _ => Pass::Plain,
    };
    let mut params = (0..random.below(most))
        .map(|_| {
            let ty = random.one(&TYPES);
            let pass = match copies {
                Copies::Rooms if ty == Type::ADDRESS => Pass::Stack { size: ROOM as u32, align: 16 },
                Copies::Any if ty == Type::ADDRESS => {
                    Pass::Stack { size: 1 + random.below(ROOM as usize) as u32, align: random.one(&[1, 8, 16]) }
                }
                _ => pass(random, ty),
            };
            (ty, pass)
        })
        .filter(|(ty, pass)| *ty != Type::ADDRESS || *pass != Pass::Plain)
        .collect::<Vec<_>>();
    if copies != Copies::None && random.below(3) == 0 && !params.is_empty() {
        // Parts of a struct, which travel together. Some of them no longer find registers.
        let at = random.below(params.len());
        let parts = [Type::I64, random.one(&[Type::I64, Type::F64, Type::I128]), Type::I32];
        let count = 2 + random.below(2);
        let last = |n| if n + 1 == count { Pass::Plain } else { Pass::WithNext };
        // Not between the parts of another one, since there is only this one.
        params.splice(at..at, parts.into_iter().take(count).enumerate().map(|(n, ty)| (ty, last(n))));
    }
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
    let result = (ty, pass(random, ty));
    // Where its caller stands in the source. Only checks look at it.
    let is_located = copies != Copies::Any && random.below(2) == 0;
    let mut signature = SignatureData { convention: Convention::Rust, variadic: None, result, params };
    match copies {
        Copies::None => {}
        Copies::Rooms => signature.convention = random.one(&[Convention::Rust, Convention::C]),
        Copies::Any => {
            signature.convention = random.one(&[Convention::Rust, Convention::RustCold, Convention::C, Convention::C]);
            let is_c = signature.convention == Convention::C; // ubs:ignore - of a function, no secret
            if is_c && random.below(2) == 0 {
                signature.variadic = Some(random.below(signature.params.len() + 1) as u32);
            }
        }
    }
    signature.params.extend(is_located.then_some((Type::ADDRESS, Pass::Plain)));
    (signature, is_located)
}

/// A function that may call others. If it `is_located`, its last argument says where its caller stands.
fn body(mut random: Random, others: &Others, signature: &SignatureData, is_located: bool, rounds: usize) -> Body {
    let count = 2 + random.below(11);
    let ends = flow(&mut random, count);
    let above = dominators(&ends);
    let ty = signature.result.0;

    let mut builder = Builder::new(State::Concrete);
    for _ in 0..=NUMBERS {
        builder.slot(SlotData { ty: Type::NOTHING, size: ROOM, align: 16 });
    }
    builder.slot(SlotData { ty: Type::I32, size: 4, align: 4 });
    builder.slot(SlotData { ty: Type::NOTHING, size: 16, align: 8 });
    builder.called_as(signature, is_located);
    let blocks: Vec<Block> = (0..count).map(|_| builder.block(false)).collect();
    let cleans = random.below(3) != 0;
    let (known, places, cleanups) = (Vec::new(), HashMap::new(), Vec::new());
    let mut w = Writer { random, builder, others, rounds, known, places, cleans, cleanups, present: None };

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
        for (at, ty) in types.into_iter().enumerate() {
            let value = w.builder.param(ty);
            // The arguments of the function are no addresses, but for copies on the stack and for the last one, where
            // nothing can be loaded from.
            if n > 0 || at + usize::from(is_located) < signature.params.len() {
                w.known.push(value);
                w.places.insert(value, (None, if n > 0 { LAST } else { 0 }));
            }
        }
        params_of.push(w.known[before..].to_vec());
        if n == 0 {
            w.begin();
        }
        for _ in 0..w.random.below(9) {
            w.anything();
        }
        if n + 1 < count {
            w.end(&ends[n], |to| (blocks[to], &args[to], params_of.get(to).map_or(&[][..], |params| params)));
        } else if !others.callees.is_empty() && w.random.below(8) == 0 {
            w.leave();
        } else {
            w.give_back(ty);
        }
        own.push(w.known[before..].to_vec());
    }
    // While these are written, there may be more of them.
    let mut n = 0;
    while n < w.cleanups.len() {
        w.clean_up(n);
        n += 1;
    }
    w.builder.finish()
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

impl Writer<'_> {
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
        let rounds = self.random.below(self.rounds) as u128;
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

    /// Calls something, with whatever is at hand.
    fn call(&mut self) {
        if self.random.below(8) == 0 {
            // These call the C library.
            let ty = self.random.one(&[Type::F32, Type::F64]);
            let (op, count) = self.random.one(&[(Op::FloatRem, 2), (Op::MulAdd, 3)]);
            let mut words = [0; 4];
            words[..count].fill_with(|| self.some(ty).0);
            return self.computed(op, Flags::NONE, ty, words);
        }
        let others = self.others;
        let Callee { number, ref signature, is_located } = others.callees[self.random.below(others.callees.len())];
        let mut args = Vec::new();
        for (n, &(ty, pass)) in signature.params.iter().enumerate() {
            args.push(match pass {
                Pass::Stack { size, .. } => {
                    let fits = |value: &Value| self.places.get(value).is_some_and(|(_, at)| at + size <= ROOM as u32);
                    let is_address = |value: &Value| matches!(self.ty(*value), Type::ADDRESS);
                    let known: Vec<_> = self.known.iter().copied().filter(|v| is_address(v) && fits(v)).collect();
                    if !known.is_empty() && self.random.below(3) != 0 {
                        self.random.one(&known)
                    } else {
                        let slot = self.random.below(NUMBERS as usize) as u32;
                        let offset = self.random.below(ROOM as usize - size as usize + 1) as u32;
                        // Nobody else may know it, since so near to the end of the slot there may be no room for others.
                        self.builder.push(Op::Slot, Flags::NONE, Type::ADDRESS, [slot, offset, 0, 0])
                    }
                }
                // A place in the source.
                _ if is_located && n + 1 == signature.params.len() => {
                    let (link, offset) = (self.builder.link(FIXED), self.random.below(16) as u32);
                    self.builder.push(Op::Link, Flags::NONE, Type::ADDRESS, [link.0, offset, 0, 0])
                }
                _ => self.some(ty),
            });
        }
        let ty = signature.result.0;
        let never = (CALLED..THROWS).contains(&number) && self.random.below(2) == 0;
        let (flags, cold) = if never { (Flags::NEVER, NONE) } else { self.unwinding() };
        let (link, list) = (self.builder.link(number), self.builder.list(&args));
        let signature = self.builder.signature(signature);
        let result = if self.random.below(3) == 0 {
            let at = self.builder.push(Op::Link, Flags::NONE, Type::ADDRESS, [link.0, 0, 0, 0]);
            self.push(Op::CallAddress, flags, ty, [at.0, list.0, signature.0, cold])
        } else {
            self.push(Op::Call, flags, ty, [link.0, list.0, signature.0, cold])
        };
        if let Kind::Tuple { parts } = ty.kind() {
            let types: Vec<_> = (0..parts).filter_map(|n| ty.part(n)).collect();
            self.parts(result, &types);
        }
    }

    /// Some assembly, whose results go to a slot of their own first.
    fn assembly(&mut self) {
        let n = self.random.below(TEXTS.len());
        let text = &TEXTS[n];
        let mut args: Vec<Value> = text.takes.iter().map(|ty| self.some(*ty)).collect();
        let mut places = Vec::new();
        for (n, ty) in (0..).zip(text.the.operands.iter().filter_map(|operand| operand.gives)) {
            let at = self.builder.push(Op::Slot, Flags::NONE, Type::ADDRESS, [NUMBERS + 2, 8 * n, 0, 0]);
            places.push((ty, at));
        }
        args.extend(places.iter().map(|(_, at)| *at));
        let (link, list) = (self.builder.link(ASSEMBLY + n as u32), self.builder.list(&args));
        self.builder.push(Op::Assembly, Flags::NEVER, Type::NOTHING, [link.0, list.0, 0, NONE]);
        for (ty, at) in places {
            self.load(ty, at, 0);
        }
    }

    /// Where a panic goes that comes from here: as flags, and as a word for an edge.
    fn unwinding(&mut self) -> (Flags, u32) {
        if self.present.is_some() {
            return (Flags::ABORTS, NONE);
        }
        if !self.cleans || self.random.below(4) == 0 {
            return (Flags::LEAVES, NONE);
        }
        let to = self.cleanup(0).expect("there is always room for the first one");
        let args: Vec<_> = self.cleanups[to].args.clone().into_iter().map(|ty| self.some(ty)).collect();
        self.meet(to);
        (Flags::CLEANS, self.builder.edge(self.cleanups[to].block, &args).0)
    }

    /// One of the cleanups from this one on, or a new one if there is room.
    fn cleanup(&mut self, first: usize) -> Option<usize> {
        let count = self.cleanups.len();
        let is_full = count == CLEANUPS;
        if first < count && (is_full || self.random.below(3) != 0) {
            return Some(first + self.random.below(count - first));
        }
        if is_full {
            return None;
        }
        let args = (0..self.random.below(4)).map(|_| self.random.one(&TYPES)).collect();
        // Until the first way there, everything is known.
        let (known, above) = (Vec::new(), vec![usize::MAX]);
        self.cleanups.push(Cleanup { block: self.builder.block(true), args, known, above, params: Vec::new() });
        Some(count)
    }

    /// Control can go from here to this cleanup.
    fn meet(&mut self, to: usize) {
        let above = match self.present {
            Some(n) => self.cleanups[n].above.iter().copied().chain([n]).collect(),
            None => Vec::new(),
        };
        let to = &mut self.cleanups[to];
        if to.above == [usize::MAX] {
            (to.known, to.above) = (self.known.clone(), above);
        } else {
            to.known.retain(|value| self.known.contains(value));
            to.above.retain(|n| above.contains(n));
        }
    }

    /// Writes a block that a panic leads to.
    fn clean_up(&mut self, n: usize) {
        self.present = Some(n);
        self.builder.enter(self.cleanups[n].block);
        self.known = self.cleanups[n].known.clone();
        let before = self.known.len();
        for ty in self.cleanups[n].args.clone() {
            let value = self.builder.param(ty);
            self.known.push(value);
            self.places.insert(value, (None, LAST));
        }
        self.cleanups[n].params = self.known[before..].to_vec();
        if self.random.below(6) == 0 {
            let (link, list) = (self.builder.link(ENDS), self.builder.list(&[]));
            let (convention, result) = (Convention::Rust, (Type::NOTHING, Pass::Plain));
            let signature = SignatureData { convention, variadic: None, result, params: Vec::new() };
            let words = [link.0, list.0, self.builder.signature(&signature).0, NONE];
            self.builder.push(Op::Call, Flags::NEVER | Flags::NO_RETURN, Type::NOTHING, words);
            self.builder.push(Op::Unreachable, Flags::NONE, Type::NOTHING, [0; 4]);
            return;
        }
        for _ in 0..self.random.below(6) {
            self.anything();
        }
        let forward: Vec<usize> = (0..self.random.below(3)).filter_map(|_| self.cleanup(n + 1)).collect();
        if forward.is_empty() {
            self.builder.push(Op::Resume, Flags::NONE, Type::NOTHING, [0; 4]);
            return;
        }
        // Only to one that every way here has passed, so that all of them know what it needs.
        let above: Vec<_> = self.cleanups[n].above.iter().copied().chain([n]).collect();
        let back = (self.random.below(3) == 0).then(|| self.random.one(&above));
        let all: Vec<_> = self.cleanups.iter().map(|to| (to.block, to.args.clone(), to.params.clone())).collect();
        let ends = Ends { forward, back };
        self.end(&ends, |to| (all[to].0, &all[to].1, &all[to].2));
        for to in ends.forward {
            self.meet(to);
        }
    }

    /// Calls a function with an address, and hands on what comes from there.
    fn attempt(&mut self) {
        let function = self.random.one(&self.others.tries);
        let [function, handler] = [function, self.others.handler].map(|number| {
            let link = self.builder.link(number);
            self.builder.push(Op::Link, Flags::NONE, Type::ADDRESS, [link.0, 0, 0, 0])
        });
        let data = self.data();
        self.push(Op::Catch, Flags::NONE, Type::BOOL, [function.0, data.0, handler.0, 0]);
    }

    /// A number as an address. Nobody looks there.
    fn data(&mut self) -> Value {
        let number = self.some(Type::I64);
        self.builder.one(Op::Bits, Flags::NONE, Type::ADDRESS, number)
    }

    /// Ends the function with a call that always panics.
    fn leave(&mut self) {
        let data = self.data();
        let (flags, cold) = self.unwinding();
        let (link, list) = (self.builder.link(self.others.always), self.builder.list(&[data]));
        let (convention, result) = (Convention::Rust, (Type::NOTHING, Pass::Plain));
        let params = vec![(Type::ADDRESS, Pass::Plain)];
        let signature = self.builder.signature(&SignatureData { convention, variadic: None, result, params });
        self.builder.push(Op::Call, flags | Flags::NO_RETURN, Type::NOTHING, [link.0, list.0, signature.0, cold]);
        self.builder.push(Op::Unreachable, Flags::NONE, Type::NOTHING, [0; 4]);
    }

    fn anything(&mut self) {
        if !self.others.callees.is_empty() && self.random.below(5) == 0 {
            return if self.random.below(6) == 0 { self.attempt() } else { self.call() };
        }
        let int = self.random.one(&INTS);
        let any_int = self.random.one(&ALL_INTS);
        let signed = self.random.one(&[Flags::NONE, Flags::SIGNED]);
        match self.random.below(40) {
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
                let on = self.random.one(&[int, Type::F32, Type::F64]);
                let whether = if self.random.below(2) == 0 { self.compare(on) } else { self.some(Type::BOOL) };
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
                // An integer that becomes an address and an integer again. Nothing lies there.
                let a = self.some(Type::I64);
                let at = self.builder.push(Op::Bits, Flags::NONE, Type::ADDRESS, [a.0, 0, 0, 0]);
                self.push(Op::Bits, Flags::NONE, Type::I64, [at.0, 0, 0, 0]);
                // Where a slot lies means nothing, but the distance between two places in it does.
                let slot = self.random.below(NUMBERS as usize) as u32;
                let [a, b] = [(); 2].map(|()| {
                    let offset = self.random.below(LAST as usize + 1) as u32;
                    let at = self.address(slot, offset);
                    self.builder.push(Op::Bits, Flags::NONE, Type::I64, [at.0, 0, 0, 0])
                });
                self.push(Op::Sub, Flags::NONE, Type::I64, [a.0, b.0, 0, 0]);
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
            18 | 19 => self.further(),
            20..=25 => self.number_work(int, signed),
            26..=31 => self.float_work(int, signed),
            32..=34 => self.check(int, signed),
            35 | 36 => self.assembly(),
            _ => self.memory(),
        }
    }

    /// Copies, fills or compares bytes.
    fn memory(&mut self) {
        let op = self.random.one(&[Op::Copy, Op::Move, Op::Fill, Op::CompareBytes]);
        let (to, from, most) = if op != Op::Copy && self.random.below(2) == 0 {
            // Nobody knows whether these overlap. Behind each there is room for 16 bytes.
            (self.some(Type::ADDRESS), self.some(Type::ADDRESS), self.random.below(17))
        } else {
            let most = self.random.below(ROOM as usize + 1);
            let first = self.random.below(NUMBERS as usize) as u32;
            let second = match op {
                Op::Copy => (first + 1 + self.random.below(NUMBERS as usize - 1) as u32) % NUMBERS,
                _ => self.random.below(NUMBERS as usize) as u32,
            };
            let [to, from] = [first, second].map(|slot| {
                let offset = self.random.below(ROOM as usize - most + 1) as u32;
                self.builder.push(Op::Slot, Flags::NONE, Type::ADDRESS, [slot, offset, 0, 0])
            });
            (to, from, most)
        };
        let mut size = self.builder.number(Type::I64, most as u128);
        if self.random.below(3) == 0 {
            // Not known before the function runs, and at most as many.
            let any = self.some(Type::I64);
            size = self.builder.push(Op::And, Flags::NONE, Type::I64, [any.0, size.0, 0, 0]);
        }
        let from = if op == Op::Fill { self.some(Type::I8) } else { from };
        let ty = if op == Op::CompareBytes { Type::I32 } else { Type::NOTHING };
        let order = self.builder.push(op, Flags::align(1), ty, [to.0, from.0, size.0, 0]);
        if op == Op::CompareBytes {
            // Only the sign means something.
            let zero = self.builder.number(Type::I32, 0);
            self.push(Op::Compare, Flags::SIGNED, Type::I8, [order.0, zero.0, 0, 0]);
        }
    }

    /// Everything else that there is for integers.
    fn number_work(&mut self, int: Type, signed: Flags) {
        let of = int.as_scalar().expect("a scalar");
        let a = self.some(int);
        match self.random.below(8) {
            0 => {
                // Odd and not below zero, so there is always a result.
                let any = self.some(int);
                let (half, one) = (self.builder.number(int, mask(of) >> 1), self.builder.number(int, 1));
                let by = self.push(Op::And, Flags::NONE, int, [any.0, half.0, 0, 0]);
                let by = self.push(Op::Or, Flags::NONE, int, [by.0, one.0, 0, 0]);
                let op = self.random.one(&[Op::Div, Op::Rem]);
                self.push(op, signed, int, [a.0, by.0, 0, 0]);
            }
            1 => {
                let b = self.some(int);
                let op = self.random.one(&[Op::AddLimited, Op::SubLimited, Op::Min, Op::Max]);
                self.push(op, signed, int, [a.0, b.0, 0, 0]);
            }
            2 => {
                let by = self.random.one(&INTS);
                let b = self.some(by);
                let op = self.random.one(&[Op::RotateLeft, Op::RotateRight]);
                self.push(op, Flags::NONE, int, [a.0, b.0, 0, 0]);
            }
            3 => {
                let by = self.random.one(&INTS);
                let (b, any) = (self.some(int), self.some(by));
                let limit = self.builder.number(by, 8 * u128::from(of.bytes()) - 1);
                let by = self.push(Op::And, Flags::NONE, by, [any.0, limit.0, 0, 0]);
                let op = self.random.one(&[Op::FunnelLeft, Op::FunnelRight]);
                self.push(op, Flags::NONE, int, [a.0, b.0, by.0, 0]);
            }
            4 => {
                let b = self.some(int);
                let both = self.push(Op::MulOver, signed, Type::tuple(&[of, Scalar::Bool]), [a.0, b.0, 0, 0]);
                self.parts(both, &[int, Type::BOOL]);
            }
            5 => {
                let int = self.random.one(&ALL_INTS);
                let of = int.as_scalar().expect("a scalar");
                let [a, b, c, d] = [(); 4].map(|()| self.some(int));
                if self.random.below(3) == 0 {
                    self.push(Op::MulCarryless, Flags::NONE, int, [a.0, b.0, 0, 0]);
                } else {
                    let both = self.push(Op::MulWide, signed, Type::tuple(&[of, of]), [a.0, b.0, c.0, d.0]);
                    self.parts(both, &[int, int]);
                }
            }
            6 => {
                let ty = self.random.one(&[int, Type::BOOL]);
                let flags = if ty == Type::BOOL { Flags::NONE } else { signed };
                let (a, b) = (self.some(ty), self.some(ty));
                self.push(Op::Compare, flags, Type::I8, [a.0, b.0, 0, 0]);
            }
            _ => {
                let ops = [Op::CountOnes, Op::LeadingZeros, Op::TrailingZeros, Op::SwapBytes, Op::ReverseBits];
                let op = self.random.one(&ops);
                self.push(op, Flags::NONE, int, [a.0, 0, 0, 0]);
            }
        }
    }

    /// A check that holds most of the time, so that what comes after it runs as well.
    fn check(&mut self, int: Type, signed: Flags) {
        // The first thing, so that nothing comes between a comparison and its check.
        let (unwinding, cold) = self.unwinding();
        let bits = 8 * int.bytes().expect("a type with a size") as u32;
        let is_free = self.random.below(8) == 0;
        // The last bits of a value, or all of them.
        let within = |w: &mut Writer, value: Value, ty: Type, all: u128| {
            if is_free {
                return value;
            }
            let all = w.builder.number(ty, all);
            w.push(Op::And, Flags::NONE, ty, [value.0, all.0, 0, 0])
        };
        let (op, flags, ty, [a, b]) = match self.random.below(4) {
            0 => {
                // Even their product fits, and the first one is larger than the second.
                let (a, b) = (self.some(int), self.some(int));
                let limit = 1 << (bits / 2 - 1);
                let (mut a, b) = (within(self, a, int, limit - 1), within(self, b, int, limit - 1));
                if !is_free {
                    let limit = self.builder.number(int, limit);
                    a = self.push(Op::Or, Flags::NONE, int, [a.0, limit.0, 0, 0]);
                }
                (self.random.one(&[Op::CheckAdd, Op::CheckSub, Op::CheckMul]), signed, int, [a, b])
            }
            1 => {
                let by = self.random.one(&INTS);
                let (a, b) = (self.some(int), self.some(by));
                let b = within(self, b, by, u128::from(bits) - 1);
                (self.random.one(&[Op::CheckShl, Op::CheckShr]), signed, int, [a, b])
            }
            2 => {
                let (index, mut count) = (self.some(Type::I64), self.some(Type::I64));
                let index = within(self, index, Type::I64, 15);
                if !is_free {
                    let least = self.builder.number(Type::I64, 16);
                    count = self.push(Op::Or, Flags::NONE, Type::I64, [count.0, least.0, 0, 0]);
                }
                (Op::CheckIndex, Flags::NONE, Type::NOTHING, [index, count])
            }
            _ => {
                let (a, b) = (self.some(int), self.some(int));
                // Two numbers are rarely the same.
                let (op, not) = self.random.one(&[(Op::Eq, Flags::NOT), (Op::Ne, Flags::NONE), (Op::Lt, Flags::NOT)]);
                let order = if op == Op::Lt { signed } else { Flags::NONE };
                let holds = self.push(op, order, Type::BOOL, [a.0, b.0, 0, 0]);
                if self.random.below(3) == 0 {
                    // Something else is compared last, and may be needed later.
                    self.push(Op::Lt, order, Type::BOOL, [b.0, a.0, 0, 0]);
                }
                (Op::Check, not, Type::NOTHING, [holds, Value(0)])
            }
        };
        let is_located = self.builder.body().located;
        let function = self.builder.link(PANICS);
        let place = if is_located { None } else { Some(self.builder.link(FIXED)) };
        let offset = if is_located { 0 } else { self.random.below(16) as u32 };
        let panic = self.builder.panic(PanicData { function, place, offset }).0;
        let words = if op == Op::Check { [a.0, panic, 0, cold] } else { [a.0, b.0, panic, cold] };
        self.push(op, flags | unwinding, ty, words);
    }

    /// The parts of a tuple, often without one of them.
    fn parts(&mut self, of: Value, types: &[Type]) {
        for (n, ty) in (0..).zip(types) {
            if self.random.below(3) != 0 {
                self.push(Op::Part, Flags::NONE, *ty, [of.0, n, 0, 0]);
            }
        }
    }

    /// A float that was computed. Every NaN is as good as another, so all become the same one here.
    fn computed(&mut self, op: Op, flags: Flags, ty: Type, words: [u32; 4]) {
        let value = self.builder.push(op, flags, ty, words);
        let nan = self.builder.number(ty, if ty == Type::F32 { 0x7fc0_1234 } else { 0x7ff8_0000_1234_5678 });
        let is_number = self.builder.two(Op::FloatEq, Flags::NONE, Type::BOOL, value, value);
        self.push(Op::Select, Flags::NONE, ty, [is_number.0, value.0, nan.0, 0]);
    }

    fn float_work(&mut self, int: Type, signed: Flags) {
        let (ty, other) = self.random.one(&[(Type::F32, Type::F64), (Type::F64, Type::F32)]);
        let (a, b) = (self.some(ty), self.some(ty));
        match self.random.below(9) {
            0 | 1 => {
                let op = self.random.one(&[Op::FloatAdd, Op::FloatSub, Op::FloatMul, Op::FloatDiv]);
                self.computed(op, Flags::NONE, ty, [a.0, b.0, 0, 0]);
            }
            2 => {
                let op = self.random.one(&[Op::FloatMinimum, Op::FloatMaximum]);
                self.computed(op, Flags::NONE, ty, [a.0, b.0, 0, 0]);
            }
            3 => {
                // Of two zeros, either one may be the smaller one. After this, both are the same.
                let op = self.random.one(&[Op::FloatMin, Op::FloatMax]);
                let (value, zero) = (self.builder.two(op, Flags::NONE, ty, a, b), self.builder.number(ty, 0));
                self.computed(Op::FloatAdd, Flags::NONE, ty, [value.0, zero.0, 0, 0]);
            }
            4 => {
                let op = self.random.one(&[Op::Sqrt, Op::Floor, Op::Ceil, Op::Trunc, Op::Round, Op::RoundEven]);
                self.computed(op, Flags::NONE, ty, [a.0, 0, 0, 0]);
            }
            5 => {
                let op = self.random.one(&[Op::FloatNeg, Op::FloatAbs, Op::CopySign]);
                self.push(op, Flags::NONE, ty, [a.0, if op == Op::CopySign { b.0 } else { 0 }, 0, 0]);
                self.computed(Op::FloatToFloat, Flags::NONE, other, [a.0, 0, 0, 0]);
            }
            6 => {
                self.push(Op::FloatToInt, signed, int, [a.0, 0, 0, 0]);
                let a = self.some(int);
                self.push(Op::IntToFloat, signed, ty, [a.0, 0, 0, 0]);
            }
            7 => {
                // With integers this small nothing is rounded, so it does not matter whether that happens once or twice.
                let small = [(); 3].map(|()| {
                    let a = self.some(Type::I8);
                    self.push(Op::IntToFloat, signed, ty, [a.0, 0, 0, 0])
                });
                let [a, b, c] = [(); 3].map(|()| self.random.one(&small).0);
                self.push(Op::MulAddRelaxed, Flags::NONE, ty, [a, b, c, 0]);
            }
            _ => {
                self.compare(ty);
            }
        }
    }

    fn compare(&mut self, ty: Type) -> Value {
        let (a, b) = (self.some(ty), self.some(ty));
        if ty.as_scalar().is_some_and(Scalar::is_float) {
            let op = self.random.one(&[Op::FloatEq, Op::FloatNe, Op::FloatLt, Op::FloatLe]);
            return self.push(op, Flags::NONE, Type::BOOL, [a.0, b.0, 0, 0]);
        }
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
                let ty = self.random.one(&[Type::I8, Type::I16, Type::I32, Type::I64, Type::F32, Type::F64]);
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
                    let ty = self.random.one(&ALL_INTS);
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
        let ty = self.random.one(&ALL_INTS);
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
