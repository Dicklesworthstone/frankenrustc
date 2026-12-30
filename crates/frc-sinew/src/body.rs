//! A body: instructions, blocks, and one vector of words for everything that has no fixed length.

use crate::ops::{Flags, Op, Word};
use crate::types::{Scalar, Type};

/// Stands in a word for something that is absent.
pub const NONE: u32 = u32::MAX;

macro_rules! numbers {
    ($($(#[$doc:meta])* $name:ident;)+) => {$(
        $(#[$doc])*
        #[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
        pub struct $name(pub u32);

        impl $name {
            #[inline]
            pub fn index(self) -> usize {
                self.0 as usize
            }
        }
    )+};
}

numbers! {
    /// The result of an instruction, by the number of the instruction.
    Value;
    Block;
    /// Memory in the frame.
    Slot;
    /// An entry of [`Body::links`].
    Link;
    /// An entry of [`Body::scopes`].
    Scope;
    /// Where in [`Body::words`] a list begins.
    List;
    Edge;
    Cases;
    Signature;
    Panic;
    Range;
}

/// An instruction, in 32 bytes.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Inst {
    pub op: Op,
    pub flags: Flags,
    /// The type of the result.
    pub ty: Type,
    pub block: Block,
    /// Where it comes from, as a number of whoever made the body. 0 if from nowhere.
    pub at: u32,
    /// What the table in [`ops`](crate::ops) says.
    pub words: [u32; 4],
}

const _: () = assert!(size_of::<Inst>() == 32);

/// The instructions from `first` up to `end`. The last one is the only one that ends a block.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct BlockData {
    pub first: u32,
    pub end: u32,
    /// Runs while the stack is unwound.
    pub cleanup: bool,
}

/// Memory in the frame, for what has no place in registers or whose address is taken.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SlotData {
    /// For a type with parameters the type itself, and then `size` and `align` say nothing.
    pub ty: Type,
    pub size: u64,
    pub align: u64,
}

/// What is known of the memory that a group of accesses touches.
///
/// Scopes form a tree. Take two accesses in different scopes, go up from both to the last scope that they do not share,
/// and if one of these two is exclusive, the accesses touch different memory or both only read.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ScopeData {
    /// Less than the scope's own number. Only the first scope has none.
    pub inside: Option<Scope>,
    pub exclusive: bool,
}

/// What surrounds an argument or a result on its way.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Pass {
    /// As its type goes. The upper bits of a register mean nothing.
    Plain,
    /// A small integer that fills its register with zeros.
    Zeros,
    /// The same with its sign.
    Sign,
    /// The value is an address, and the callee finds a copy of this many bytes on the stack.
    Stack { size: u32, align: u32 },
    /// The address where the callee puts its result.
    Result,
    /// In registers only if the next one is as well.
    WithNext,
}

/// How to call a function. Only what the caller and the callee have to agree on.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum Convention {
    /// What the pinned `rustc` does between Rust functions.
    Rust,
    /// Keeps nearly all registers, for calls that rarely happen.
    RustCold,
    C,
}

impl Convention {
    pub const ALL: [Convention; 3] = [Convention::Rust, Convention::RustCold, Convention::C];

    pub fn name(self) -> &'static str {
        match self {
            Convention::Rust => "rust",
            Convention::RustCold => "rust_cold",
            Convention::C => "c",
        }
    }
}

/// A signature, taken out of the words.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct SignatureData {
    pub convention: Convention,
    /// How many arguments the function names, if there may be more.
    pub variadic: Option<u32>,
    pub result: (Type, Pass),
    pub params: Vec<(Type, Pass)>,
}

/// What a failed check calls. The function gets the operands of the check, if it wants them, and the place in the source.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PanicData {
    pub function: Link,
    /// Nothing stands for the place that the function got from its own caller. See [`Body::located`].
    pub place: Option<Link>,
    pub offset: u32,
}

/// Where a variable of the source is, for debuggers. No code depends on it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Variable {
    /// Its name, type and scope, as a number of whoever made the body.
    pub of: u32,
    /// Which of its bytes comes first here, if it is in more than one place.
    pub part: u32,
    /// It is there behind this instruction, until the way comes to the next entry for the same part.
    pub from: Value,
    pub home: Home,
    /// Empty if the value itself is the variable. Otherwise the first number is added to the address of the home, and
    /// each further one to the address that is read there. The variable is at the last address.
    pub path: List,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Home {
    Slot(Slot),
    Value(Value),
}

/// Whether types may have parameters.
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub enum State {
    #[default]
    Generic,
    Concrete,
}

/// A function's body. All vectors can be cleared and used again.
#[derive(Clone, PartialEq, Eq, Default, Debug)]
pub struct Body {
    pub state: State,
    /// Of the function itself. The first block has its arguments.
    pub signature: Option<Signature>,
    /// Whether the last argument is the place in the source from where the function is called (`#[track_caller]`).
    pub located: bool,
    /// In the order in which machine code is made of them. A value comes before everything that uses it, and what runs
    /// while the stack is unwound comes last. The order of `blocks` means nothing.
    pub insts: Vec<Inst>,
    pub blocks: Vec<BlockData>,
    pub slots: Vec<SlotData>,
    /// Never empty in a sound body: the first scope is that of memory of which nothing is known.
    pub scopes: Vec<ScopeData>,
    /// Functions, statics and the like, as numbers of whoever made the body, in the order in which they are first used.
    pub links: Vec<u32>,
    /// The types with parameters, as numbers of whoever made the body.
    pub types: Vec<u32>,
    /// In the order of the instructions behind which they begin.
    pub variables: Vec<Variable>,
    /// Lists, edges and what else has no fixed length.
    pub words: Vec<u32>,
}

/// The words of a pass: what it is, and the size and alignment on the stack.
fn encode(pass: Pass) -> [u32; 2] {
    match pass {
        Pass::Plain => [0, 0],
        Pass::Zeros => [1, 0],
        Pass::Sign => [2, 0],
        Pass::Stack { size, align } => [3 | align.trailing_zeros() << 8, size],
        Pass::Result => [4, 0],
        Pass::WithNext => [5, 0],
    }
}

fn decode([what, size]: [u32; 2]) -> Option<Pass> {
    Some(match what & 0xff {
        0 => Pass::Plain,
        1 => Pass::Zeros,
        2 => Pass::Sign,
        3 => Pass::Stack { size, align: 1u32.checked_shl(what >> 8)? },
        4 => Pass::Result,
        5 => Pass::WithNext,
        _ => return None,
    })
}

/// How many words one argument takes in a signature, and one case in a list of cases.
const PARAM: usize = 3;
const CASE: usize = 5;

impl Body {
    pub fn clear(&mut self, state: State) {
        self.state = state;
        self.signature = None;
        self.located = false;
        self.insts.clear();
        self.blocks.clear();
        self.slots.clear();
        self.scopes.clear();
        self.scopes.push(ScopeData { inside: None, exclusive: false });
        self.links.clear();
        self.types.clear();
        self.variables.clear();
        self.words.clear();
    }

    #[inline]
    pub fn inst(&self, value: Value) -> &Inst {
        &self.insts[value.index()]
    }

    /// The instructions of a block, with the values that they compute.
    pub fn block(&self, block: Block) -> impl DoubleEndedIterator<Item = (Value, &Inst)> {
        let BlockData { first, end, .. } = self.blocks[block.index()];
        (first..end).map(Value).zip(&self.insts[first as usize..end as usize])
    }

    /// The instruction that ends a block.
    pub fn end(&self, block: Block) -> &Inst {
        &self.insts[self.blocks[block.index()].end as usize - 1]
    }

    /// `len` words from `at` on, if there are that many.
    fn words(&self, at: usize, len: usize) -> Option<&[u32]> {
        self.words.get(at..at.checked_add(len)?)
    }

    fn counted(&self, at: usize, size: usize) -> Option<&[u32]> {
        let count = *self.words.get(at)? as usize;
        self.words(at + 1, count.checked_mul(size)?)
    }

    // The next four find nothing if the number does not lead to such a thing. Only the verifier meets that.

    pub(crate) fn find_list(&self, list: List) -> Option<&[u32]> {
        self.counted(list.index(), 1)
    }

    pub(crate) fn find_edge(&self, edge: Edge) -> Option<(Block, &[u32])> {
        Some((Block(*self.words.get(edge.index())?), self.counted(edge.index() + 1, 1)?))
    }

    pub(crate) fn find_cases(&self, cases: Cases) -> Option<impl Iterator<Item = (u128, Edge)>> {
        let (cases, _) = self.counted(cases.index(), CASE)?.as_chunks::<CASE>();
        Some(cases.iter().map(|&[a, b, c, d, edge]| (wide([a, b, c, d]), Edge(edge))))
    }

    pub(crate) fn find_signature(&self, signature: Signature) -> Option<SignatureData> {
        let at = signature.index();
        let &[convention, variadic, result, what, size] = self.words(at, 5)? else { return None };
        let (params, _) = self.counted(at + 5, PARAM)?.as_chunks::<PARAM>();
        let ty = |bits| Some(Type::from_bits(bits)).filter(|ty| ty.is_sound());
        let param = |&[of, what, size]: &[u32; PARAM]| Some((ty(of)?, decode([what, size])?));
        Some(SignatureData {
            convention: *Convention::ALL.get(convention as usize)?,
            variadic: (variadic != NONE).then_some(variadic),
            result: (ty(result)?, decode([what, size])?),
            params: params.iter().map(param).collect::<Option<_>>()?,
        })
    }

    pub(crate) fn find_panic(&self, panic: Panic) -> Option<PanicData> {
        let &[function, place, offset] = self.words(panic.index(), 3)? else { return None };
        Some(PanicData { function: Link(function), place: (place != NONE).then_some(Link(place)), offset })
    }

    pub(crate) fn find_range(&self, range: Range) -> Option<(u128, u128)> {
        let &[a, b, c, d, e, f, g, h] = self.words(range.index(), 8)? else { return None };
        Some((wide([a, b, c, d]), wide([e, f, g, h])))
    }

    pub fn list(&self, list: List) -> impl ExactSizeIterator<Item = Value> {
        self.find_list(list).expect("a list").iter().map(|value| Value(*value))
    }

    /// The numbers of a shuffle.
    pub fn numbers(&self, list: List) -> &[u32] {
        self.find_list(list).expect("a list")
    }

    pub fn edge(&self, edge: Edge) -> (Block, impl ExactSizeIterator<Item = Value>) {
        let (block, args) = self.find_edge(edge).expect("an edge");
        (block, args.iter().map(|value| Value(*value)))
    }

    pub fn cases(&self, cases: Cases) -> impl Iterator<Item = (u128, Edge)> {
        self.find_cases(cases).expect("cases")
    }

    pub fn signature(&self, signature: Signature) -> SignatureData {
        self.find_signature(signature).expect("a signature")
    }

    pub fn panic(&self, panic: Panic) -> PanicData {
        self.find_panic(panic).expect("a panic")
    }

    /// The first and the last possible value. If the last is less than the first, the values go on from zero.
    pub fn range(&self, range: Range) -> (u128, u128) {
        self.find_range(range).expect("a range")
    }

    /// Where control goes from an instruction, the cold edge included.
    pub fn edges(&self, inst: &Inst) -> impl Iterator<Item = Edge> {
        let row = inst.op.row();
        row.words.into_iter().zip(inst.words).flat_map(move |(what, word)| {
            let one = match what {
                Word::Edge => Some(Edge(word)),
                Word::Cold if word != NONE => Some(Edge(word)),
                _ => None,
            };
            let many = (what == Word::Cases).then(|| self.cases(Cases(word)).map(|(_, edge)| edge));
            one.into_iter().chain(many.into_iter().flatten())
        })
    }

    /// The values that an instruction reads, and then those that its edges hand on.
    pub fn operands(&self, inst: &Inst) -> impl Iterator<Item = Value> {
        let row = inst.op.row();
        let own = row.words.into_iter().zip(inst.words).flat_map(move |(what, word)| {
            let one = match what {
                Word::Value => Some(Value(word)),
                Word::Maybe if word != NONE => Some(Value(word)),
                _ => None,
            };
            let many = (what == Word::List).then(|| self.list(List(word)));
            one.into_iter().chain(many.into_iter().flatten())
        });
        own.chain(self.edges(inst).flat_map(|edge| self.edge(edge).1))
    }

    /// Whether two accesses in these scopes cannot meet, unless both only read.
    pub fn apart(&self, one: Scope, other: Scope) -> bool {
        let (mut a, mut b) = (one, other);
        // The scope before the last step, on either side.
        let (mut below_a, mut below_b) = (None, None);
        while a != b {
            // A scope has a larger number than the one that it is inside of, so the larger one is not above the other.
            let (up, below) = if a > b { (&mut a, &mut below_a) } else { (&mut b, &mut below_b) };
            *below = Some(*up);
            *up = self.scopes[up.index()].inside.expect("only the first scope has none, and it has the least number");
        }
        match (below_a, below_b) {
            (Some(a), Some(b)) => self.scopes[a.index()].exclusive || self.scopes[b.index()].exclusive,
            // One contains the other.
            _ => false,
        }
    }

    /// How much memory the body takes.
    pub fn bytes(&self) -> usize {
        size_of_val(&self.insts[..])
            + size_of_val(&self.blocks[..])
            + size_of_val(&self.slots[..])
            + size_of_val(&self.scopes[..])
            + size_of_val(&self.links[..])
            + size_of_val(&self.types[..])
            + size_of_val(&self.variables[..])
            + size_of_val(&self.words[..])
    }
}

/// A number of 128 bits from its words, the lowest first.
pub(crate) fn wide(words: [u32; 4]) -> u128 {
    words.iter().rev().fold(0, |bits, word| bits << 32 | u128::from(*word))
}

pub(crate) fn narrow(bits: u128) -> [u32; 4] {
    [0, 32, 64, 96].map(|shift| (bits >> shift) as u32)
}

impl Inst {
    /// The number that the words from `n` on hold.
    pub fn long(&self, n: usize) -> i64 {
        (u64::from(self.words[n]) | u64::from(self.words[n + 1]) << 32) as i64
    }

    pub fn bits(&self) -> u128 {
        wide(self.words)
    }
}

/// Writes a body, block by block.
///
/// It checks nothing beyond what it needs. [`verify`](crate::verify()) checks the whole.
pub struct Builder {
    /// The parser fills in values that it learns later.
    pub(crate) body: Body,
    /// The block that is being written.
    current: Option<Block>,
    /// Stands at the instructions that are added.
    pub at: u32,
}

impl Builder {
    pub fn new(state: State) -> Builder {
        Builder::reuse(Body::default(), state)
    }

    /// Takes the memory of an old body.
    pub fn reuse(mut body: Body, state: State) -> Builder {
        body.clear(state);
        Builder { body, current: None, at: 0 }
    }

    /// Begins to write a body once more: everything that instructions refer to is there, and none of them.
    pub(crate) fn again(old: &Body) -> Builder {
        let body = Body {
            state: old.state,
            signature: old.signature,
            located: old.located,
            insts: Vec::with_capacity(old.insts.len() * 4),
            blocks: old.blocks.iter().map(|block| BlockData { first: 0, end: 0, cleanup: block.cleanup }).collect(),
            slots: old.slots.clone(),
            scopes: old.scopes.clone(),
            links: old.links.clone(),
            types: old.types.clone(),
            variables: Vec::new(),
            words: old.words.clone(),
        };
        Builder { body, current: None, at: 0 }
    }

    /// The body. Every block has to be written by now.
    pub fn finish(self) -> Body {
        self.body
    }

    pub fn body(&self) -> &Body {
        &self.body
    }

    /// Announces a block, so that edges can lead to it.
    pub fn block(&mut self, cleanup: bool) -> Block {
        self.body.blocks.push(BlockData { first: 0, end: 0, cleanup });
        Block(self.body.blocks.len() as u32 - 1)
    }

    /// Goes on with this block, which nothing was written to yet.
    pub fn enter(&mut self, block: Block) {
        let first = self.body.insts.len() as u32;
        let data = &mut self.body.blocks[block.index()];
        assert_eq!(data.end, 0, "{block:?} is written already");
        (data.first, data.end) = (first, first);
        self.current = Some(block);
    }

    /// Whether the present block still needs its end.
    pub fn is_open(&self) -> bool {
        self.current.is_some()
    }

    /// Adds an instruction. One that ends the block closes it.
    pub fn push(&mut self, op: Op, flags: Flags, ty: Type, words: [u32; 4]) -> Value {
        let block = self.current.expect("a block is open");
        let value = Value(self.body.insts.len() as u32);
        self.body.insts.push(Inst { op, flags, ty, block, at: self.at, words });
        self.body.blocks[block.index()].end = value.0 + 1;
        if op.ends() {
            self.current = None;
        }
        value
    }

    pub fn param(&mut self, ty: Type) -> Value {
        let block = self.current.expect("a block is open");
        let BlockData { first, end, .. } = self.body.blocks[block.index()];
        self.push(Op::Param, Flags::NONE, ty, [end - first, 0, 0, 0])
    }

    pub fn number(&mut self, ty: Type, bits: u128) -> Value {
        self.push(Op::Const, Flags::NONE, ty, narrow(bits))
    }

    /// An operation on one value.
    pub fn one(&mut self, op: Op, flags: Flags, ty: Type, a: Value) -> Value {
        self.push(op, flags, ty, [a.0, 0, 0, 0])
    }

    /// An operation on two values.
    pub fn two(&mut self, op: Op, flags: Flags, ty: Type, a: Value, b: Value) -> Value {
        self.push(op, flags, ty, [a.0, b.0, 0, 0])
    }

    pub fn jump(&mut self, to: Block, args: &[Value]) {
        let edge = self.edge(to, args);
        self.push(Op::Jump, Flags::NONE, Type::NOTHING, [edge.0, 0, 0, 0]);
    }

    pub fn give_back(&mut self, value: Option<Value>) {
        self.push(Op::Return, Flags::NONE, Type::NOTHING, [value.map_or(NONE, |value| value.0), 0, 0, 0]);
    }

    pub fn slot(&mut self, slot: SlotData) -> Slot {
        self.body.slots.push(slot);
        Slot(self.body.slots.len() as u32 - 1)
    }

    pub fn scope(&mut self, inside: Scope, exclusive: bool) -> Scope {
        assert!(inside.index() < self.body.scopes.len());
        self.body.scopes.push(ScopeData { inside: Some(inside), exclusive });
        Scope(self.body.scopes.len() as u32 - 1)
    }

    /// The link to something, which is new if the body has none yet.
    ///
    /// Bodies have few links, so this looks through all of them.
    pub fn link(&mut self, to: u32) -> Link {
        Link(position(&mut self.body.links, to))
    }

    /// A type with parameters.
    pub fn generic(&mut self, ty: u32) -> Type {
        Type::generic(position(&mut self.body.types, ty))
    }

    fn begin(&self) -> u32 {
        self.body.words.len() as u32
    }

    pub fn list(&mut self, values: &[Value]) -> List {
        let at = self.begin();
        self.body.words.push(values.len() as u32);
        self.body.words.extend(values.iter().map(|value| value.0));
        List(at)
    }

    pub fn numbers(&mut self, numbers: &[u32]) -> List {
        let at = self.begin();
        self.body.words.push(numbers.len() as u32);
        self.body.words.extend(numbers);
        List(at)
    }

    pub fn edge(&mut self, to: Block, args: &[Value]) -> Edge {
        let at = self.begin();
        self.body.words.push(to.0);
        self.list(args);
        Edge(at)
    }

    pub fn cases(&mut self, cases: &[(u128, Edge)]) -> Cases {
        let at = self.begin();
        self.body.words.push(cases.len() as u32);
        for (number, edge) in cases {
            self.body.words.extend(narrow(*number));
            self.body.words.push(edge.0);
        }
        Cases(at)
    }

    pub fn signature(&mut self, signature: &SignatureData) -> Signature {
        let at = self.begin();
        let (result, pass) = signature.result;
        let words = &mut self.body.words;
        words.extend([signature.convention as u32, signature.variadic.unwrap_or(NONE), result.bits()]);
        words.extend(encode(pass));
        words.push(signature.params.len() as u32);
        for (ty, pass) in &signature.params {
            words.push(ty.bits());
            words.extend(encode(*pass));
        }
        Signature(at)
    }

    /// Says how the function itself is called, and whether it learns from where. See [`Body::located`].
    pub fn called_as(&mut self, signature: &SignatureData, located: bool) {
        self.body.signature = Some(self.signature(signature));
        self.body.located = located;
    }

    pub fn panic(&mut self, panic: PanicData) -> Panic {
        let at = self.begin();
        self.body.words.extend([panic.function.0, panic.place.map_or(NONE, |place| place.0), panic.offset]);
        Panic(at)
    }

    /// Says where a variable is behind the last instruction. The open block has to have one.
    pub fn variable(&mut self, of: u32, part: u32, home: Home, path: &[u32]) {
        let block = self.current.expect("a block is open");
        let BlockData { first, end, .. } = self.body.blocks[block.index()];
        assert!(first < end, "a variable stands behind an instruction");
        let path = self.numbers(path);
        self.body.variables.push(Variable { of, part, from: Value(end - 1), home, path });
    }

    pub fn range(&mut self, first: u128, last: u128) -> Range {
        let at = self.begin();
        self.body.words.extend(narrow(first));
        self.body.words.extend(narrow(last));
        Range(at)
    }
}

fn position(list: &mut Vec<u32>, item: u32) -> u32 {
    let at = list.iter().position(|known| *known == item).unwrap_or_else(|| {
        list.push(item);
        list.len() - 1
    });
    at as u32
}

/// The bits that a scalar has.
pub fn mask(of: Scalar) -> u128 {
    match of {
        Scalar::Bool => 1,
        _ => u128::MAX >> (128 - 8 * of.bytes()),
    }
}
