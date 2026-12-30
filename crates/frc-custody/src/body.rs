//! What the borrow checker reads: a body, and facts about the types in it (plan §12.10).
//!
//! No type with a region exists here. A type is a number for the erased type. Where a region stands in it, there is a
//! *slot*, and the slots of a type are numbered in the order in which its regions are written. In a body, each variable
//! has a region of its own for every slot of its type. Facts say how slots depend on each other. They are made once per
//! erased type.

use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hasher};
use std::ops::Range;

/// The number of an erased type in [`Facts::types`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub struct Ty(pub u32);

/// The number of a variable of a body. The first one is the place for the result, and the arguments follow.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub struct Local(pub u32);

/// The number of a constant in [`Facts::constants`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Constant(pub u32);

/// The number of an action in [`Body::actions`].
pub type Point = u32;

/// A slot as facts name it: `'static`, a region of the signature of the body, or one that the fact counts itself.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Slot(u32);

/// `'static`.
pub const STATIC: Slot = Slot(0);

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SlotKind {
    Static,
    Local(u32),
    Universal(u32),
}

impl Slot {
    const UNIVERSAL: u32 = 1 << 31;

    pub fn local(n: usize) -> Slot {
        Slot(u32::try_from(n + 1).ok().filter(|n| n & Slot::UNIVERSAL == 0).expect("a type has few regions"))
    }

    /// A region of the signature, by its number in [`Body::universals`].
    pub fn universal(n: usize) -> Slot {
        Slot(u32::try_from(n).expect("a signature has few regions") | Slot::UNIVERSAL)
    }

    #[inline]
    pub fn kind(self) -> SlotKind {
        match self.0 {
            0 => SlotKind::Static,
            n if n & Slot::UNIVERSAL != 0 => SlotKind::Universal(n & !Slot::UNIVERSAL),
            n => SlotKind::Local(n - 1),
        }
    }
}

/// The first region has to outlive the second.
pub type Outlives = (Slot, Slot);

/// A generic parameter or an associated type of one, which may have to outlive a region. Whoever made the fact knows it
/// by this number.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub struct Generic(pub u32);

/// What an operation demands from the slots of the types that take part in it.
#[derive(Clone, Default, PartialEq, Eq, Debug)]
pub struct Plan {
    pub outlives: Vec<Outlives>,
    pub generics: Vec<(Generic, Slot)>,
    /// No regions fulfil it. This happens with types that have a `for`.
    pub is_impossible: bool,
}

impl Plan {
    pub fn is_empty(&self) -> bool {
        self.outlives.is_empty() && self.generics.is_empty() && !self.is_impossible
    }
}

/// A type inside of another one.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Part {
    pub ty: Ty,
    /// For each of its slots, which slot of the other type it is.
    pub slots: Vec<Slot>,
}

/// What has to hold between two regions in the same slot if a value moves from one type to the other.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Variance {
    /// The one that is read has to outlive the one that is written.
    Covariant,
    Contravariant,
    Invariant,
    Bivariant,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Pointer {
    /// `&T`. Its region is the first slot.
    Shared,
    /// `&mut T`. Its region is the first slot.
    Unique,
    RawConst,
    RawMut,
    Box,
}

/// What kind of type it is, as far as places are concerned.
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub enum Shape {
    /// Or an enum.
    Struct,
    Union,
    Tuple,
    Closure,
    Array,
    Slice,
    #[default]
    Other,
}

#[derive(Clone, Debug, Default)]
pub struct TypeFacts {
    pub shape: Shape,
    /// One for each slot.
    pub variances: Vec<Variance>,
    /// How it points to something, and to what.
    pub deref: Option<(Pointer, Part)>,
    /// The type of the elements of an array or slice.
    pub element: Option<Part>,
    /// It has an `impl Drop` itself, so nothing can be moved out of it.
    pub has_destructor: bool,
    /// Slots that have to be alive when a value is dropped.
    pub drop: Vec<u32>,
    /// Slots that need not be alive when a value is used. Only `impl Trait` and associated types can have them, if their
    /// bounds tell that the type behind them does not mention the region.
    pub idle: Vec<u32>,
    /// What copying a value demands. Almost always nothing.
    pub copy: Plan,
    /// What building a value demands, from the bounds on the type. For an array, what `[x; n]` demands. Only there does the
    /// type itself have to be possible, and `[x, y]` demands nothing.
    pub build: Plan,
    /// What it takes for the type to have a size. Almost always nothing.
    pub sized: Plan,
}

/// What calling a value of a type demands. Slots are counted over the callee, if [`Call::with_callee`], then the inputs,
/// then the output.
#[derive(Clone, Debug)]
pub struct Call {
    pub inputs: Vec<Ty>,
    pub output: Ty,
    pub plan: Plan,
    pub with_callee: bool,
    /// Slots of the output that are connected with a region in the type of the callee, which is alive during the call.
    pub alive: Vec<u32>,
}

#[derive(Clone, Debug)]
pub struct ConstantFacts {
    pub ty: Ty,
    /// What naming the constant demands of its slots, such as the bounds of a function.
    pub plan: Plan,
    /// A function that is called right here. The plan of the call says everything.
    pub is_called: bool,
}

/// A value becomes one of another type. The kind tells apart what the type checker tells apart.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Cast {
    pub kind: u8,
    pub from: Ty,
    pub to: Ty,
}

/// The [`Cast::kind`] for types that differ only in their higher-ranked regions.
pub const SUBTYPE: u8 = u8::MAX;

/// Everything that was asked about types until now.
#[derive(Default)]
pub struct Facts {
    pub types: Vec<TypeFacts>,
    /// The fields of a type by variant and number, if the type of the field has a slot.
    pub fields: HashMap<(Ty, u32, u32), Part, Fast>,
    pub constants: Vec<ConstantFacts>,
    /// By the type of the callee, and whether the program wrote regions in it.
    pub calls: HashMap<(Ty, bool), Call, Fast>,
    /// The slots of the operand come first, then those of the result.
    pub casts: HashMap<Cast, Plan, Fast>,
}

impl Facts {
    #[inline]
    pub fn ty(&self, ty: Ty) -> &TypeFacts {
        &self.types[ty.0 as usize]
    }

    /// How many slots a type has.
    #[inline]
    pub fn slots(&self, ty: Ty) -> u32 {
        self.ty(ty).variances.len() as u32
    }
}

/// Hashes small keys that nobody chose to collide.
#[derive(Default)]
pub struct FastHasher(u64);

pub type Fast = BuildHasherDefault<FastHasher>;

impl Hasher for FastHasher {
    fn finish(&self) -> u64 {
        self.0 ^ self.0 >> 32
    }

    fn write(&mut self, bytes: &[u8]) {
        bytes.iter().for_each(|&byte| self.write_u32(byte.into()));
    }

    fn write_u8(&mut self, part: u8) {
        self.write_u32(part.into());
    }

    fn write_u32(&mut self, part: u32) {
        self.write_u64(part.into());
    }

    fn write_u64(&mut self, part: u64) {
        self.0 = (self.0.rotate_left(5) ^ part).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    }
}

/// A variable and a way into it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Place {
    pub local: Local,
    /// Where its steps are in [`Body::steps`].
    pub first: u32,
    pub len: u32,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Step {
    Deref,
    /// The type is the one of the field.
    Field(u32, Ty),
    /// Into a variant of an enum. Only a field follows.
    Variant(u32),
    /// An element, by the value of a variable.
    Index(Local),
    /// An element in a pattern. The array or slice has at least so many elements.
    Element {
        offset: u64,
        least: u64,
        from_end: bool,
    },
    /// Some elements in a pattern, and the type of all of them together.
    Elements {
        from: u64,
        to: u64,
        from_end: bool,
        ty: Ty,
    },
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Operand {
    Copy(Place),
    Move(Place),
    /// The second number is the one of a type in [`Body::written`], if the program wrote regions in the constant.
    Constant(Constant, Option<u32>),
    /// The result of one of [`Body::promoted`]. The regions in that body belong to the place of its use.
    Promoted(u32),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Borrow {
    Shared,
    /// Of what a `match` looks at, so that a guard cannot change it. Shallow: only the place itself.
    Fake {
        shallow: bool,
    },
    /// Of a receiver, such as in `v.push(v.len())`: reading is allowed until the reference is used for the first time.
    TwoPhase,
    Unique,
    /// By a closure that changes what a `&mut` variable points to. The variable need not be `mut`.
    Captured,
}

impl Borrow {
    pub fn is_unique(self) -> bool {
        matches!(self, Borrow::TwoPhase | Borrow::Unique | Borrow::Captured)
    }
}

/// Some of [`Body::operands`]: the first one and how many.
pub type Operands = (u32, u32);

#[derive(Clone, Copy, Debug)]
pub enum Value {
    Use(Operand),
    /// `[x; n]`. Its elements are copies, even of a value that is moved, unless `n` is known to be 0 or 1.
    Repeat {
        operand: Operand,
        has_copies: bool,
    },
    Ref(Borrow, Place),
    /// `&raw`. The flag is `mut`.
    Raw(bool, Place),
    /// Only the length of what a pointer points to is read.
    Length(Place),
    /// The type is the one of the result.
    Cast(u8, Operand, Ty),
    /// An operator. If its result has slots, they are those of the first operand.
    Compute(Operands),
    Discriminant(Place),
    /// A struct, enum, union, tuple or array of the type that the place for it has.
    Aggregate {
        variant: u32,
        /// The number of the only operand, for a union.
        field: Option<u32>,
        operands: Operands,
        /// The number of a type in [`Body::written`].
        written: Option<u32>,
    },
    Closure {
        /// Its number among the bodies that are checked together.
        body: u32,
        operands: Operands,
    },
    /// The address of a thread-local variable.
    ThreadLocal,
}

/// A statement or terminator.
#[derive(Clone, Copy, Debug)]
pub enum Action {
    Assign(Place, Value),
    /// A `match` or `let` looks at a place without reading it.
    Look(Place),
    /// The program names a place and does nothing with it.
    Mention(Place),
    StorageLive(Local),
    StorageDead(Local),
    /// The number of one of [`Body::ascriptions`].
    Ascribe(u32),
    /// An operand that is evaluated for nothing else.
    Consume(Operand),
    /// Also for jumps.
    Nothing,
    Switch(Operand),
    Return,
    /// The end of unwinding out of the function.
    Resume,
    Drop {
        place: Place,
        /// The place gets a new value right after.
        is_replaced: bool,
        /// The last successor is where a coroutine goes on that is dropped while this drop waits for something.
        has_way_out: bool,
    },
    Call {
        callee: Operand,
        arguments: Operands,
        destination: Place,
        /// Whether it can return. If so, the first successor is the block after it.
        returns: bool,
    },
    Assert(Operands),
    /// A coroutine stops here and hands out the operand. If it goes on, the place gets what it was given. That is the first
    /// successor. If there is a second one, it is what happens if the coroutine is dropped instead.
    Yield {
        value: Operand,
        given: Place,
    },
    /// The end of dropping a coroutine that has stopped.
    Dropped,
}

#[derive(Clone, Debug)]
pub struct Block {
    /// Its actions. The last one is the terminator, and there is always one.
    pub points: Range<Point>,
    /// Where its successors are in [`Body::successors`].
    pub successors: Range<u32>,
}

#[derive(Clone, Copy, Debug)]
pub struct Variable {
    pub ty: Ty,
    pub is_mutable: bool,
    /// A reference to a thread-local variable, which ends with the thread.
    pub is_thread_local: bool,
}

/// Something that a closure captured.
#[derive(Clone, Copy, Debug)]
pub struct Capture {
    /// The captured variable was `mut`, or it is behind a unique reference.
    pub is_mutable: bool,
    pub by_reference: bool,
}

/// A type that the program wrote down, once per body. The plan is about its slots and says which regions they are.
#[derive(Clone, Debug)]
pub struct Written {
    pub ty: Ty,
    pub plan: Plan,
}

/// The type of a place is compared with one that the program wrote down.
#[derive(Clone, Copy, Debug)]
pub struct Ascription {
    pub place: Place,
    /// With [`Variance::Covariant`], the value could move to a place of the written type.
    pub variance: Variance,
    /// The number of the type in [`Body::written`].
    pub written: u32,
    /// The steps into the written type, as in [`Place`].
    pub first: u32,
    pub len: u32,
}

/// What passes between a coroutine and whoever lets it go on. The slots are regions of its signature.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Coroutine {
    pub yields: Part,
    pub resumes_with: Part,
    /// It may move to another place while it waits. Then nothing may be borrowed that it holds itself.
    pub is_movable: bool,
}

/// As in `rustc`, the body of a closure or a coroutine is checked before the one around it.
#[derive(Clone, Default, Debug)]
pub struct Body {
    pub locals: Vec<Variable>,
    pub arguments: u32,
    pub blocks: Vec<Block>,
    pub successors: Vec<u32>,
    pub actions: Vec<Action>,
    pub steps: Vec<Step>,
    pub operands: Vec<Operand>,
    /// The regions that the caller chooses, and all other ones that each of them is known to outlive.
    ///
    /// For a closure, the first ones are the slots of its type. Otherwise the first ones are the lifetime parameters that
    /// closures inside inherit. Then come the other parameters of all functions around it, from the outside in.
    pub universals: Vec<Vec<Slot>>,
    /// How many lifetime parameters closures inherit as the first slots of their type.
    pub inherited: u32,
    /// Where the other parameters begin.
    pub late: u32,
    /// For a closure, how many of the universals the function around it knows.
    pub outer: Option<u32>,
    /// The slots of the arguments and of the result: which region each of them is.
    pub signature: Vec<(Local, Vec<Slot>)>,
    /// What the signature itself demands of its regions, for instance because of a type that it mentions.
    pub required: Plan,
    /// Regions that a generic parameter is known to outlive.
    pub generics: Vec<(Generic, Slot)>,
    pub written: Vec<Written>,
    pub ascriptions: Vec<Ascription>,
    /// How many of the ascriptions belong to declarations of variables. The others are reached by actions.
    pub declared: u32,
    pub promoted: Vec<Body>,
    pub captures: Vec<Capture>,
    /// Only a coroutine has one, and only a coroutine yields.
    pub coroutine: Option<Coroutine>,
    /// A function or a closure. The variables of others, such as those of a `static`, live on.
    pub ends_locals: bool,
}

impl Body {
    #[inline]
    pub fn path(&self, place: Place) -> &[Step] {
        &self.steps[place.first as usize..][..place.len as usize]
    }

    #[inline]
    pub fn operands(&self, (first, len): Operands) -> &[Operand] {
        &self.operands[first as usize..][..len as usize]
    }

    #[inline]
    pub fn successors(&self, block: usize) -> &[u32] {
        let Range { start, end } = self.blocks[block].successors;
        &self.successors[start as usize..end as usize]
    }

    /// The successors that the values and the loans of a block get to. A drop that does not wait never takes its way out, so
    /// `rustc` lets nothing flow there. That a loan ends and that a variable is alive are still followed through all
    /// [`Body::successors`]. See `rustc_middle/src/mir/terminator.rs`: `successors` and `edges`.
    #[inline]
    pub fn flows_to(&self, block: usize) -> &[u32] {
        let all = self.successors(block);
        match self.actions[self.terminator(block) as usize] {
            Action::Drop { has_way_out: true, .. } => &all[..all.len() - 1],
            _ => all,
        }
    }

    /// The point of the terminator of a block.
    #[inline]
    pub fn terminator(&self, block: usize) -> Point {
        self.blocks[block].points.end - 1
    }
}
