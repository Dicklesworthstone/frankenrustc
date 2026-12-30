//! The operations, in one table.
//!
//! Each row says what the four words of an instruction hold, which flags it takes, what it does beside computing its
//! result, and in which state of a body it may stand. Printer, parser, verifier and everything that renumbers values
//! follow the table. What an operation means is said once more by whoever carries it out, in a `match` without a
//! wildcard, so a new row does not compile until all of them know it.

/// What a word of an instruction holds.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Word {
    /// Nothing. It is zero.
    No,
    /// The rest of the number that began in a word before.
    Rest,
    Value,
    /// A value, or [`NONE`](crate::NONE).
    Maybe,
    /// Values.
    List,
    /// A block with arguments.
    Edge,
    /// Where unwinding goes on, or [`NONE`](crate::NONE). The flags have to agree.
    Cold,
    /// Pairs of a number and an edge.
    Cases,
    Slot,
    /// An entry of the body's list of functions, statics and other things with a name.
    Link,
    Scope,
    /// Whom a failed check calls.
    Panic,
    Signature,
    /// The values that are possible, or [`NONE`](crate::NONE).
    Range,
    /// A type other than that of the result.
    Type,
    /// Numbers.
    Numbers,
    Number,
    /// A number with a sign.
    Offset,
    /// A number with a sign, in two words.
    Long,
    /// 128 bits, in four words.
    Bits,
}

/// What an instruction does beside computing its result.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Effect {
    /// Stands at the beginning of a block.
    Begins,
    /// Nothing. It may be left out, moved or repeated.
    Nothing,
    /// Nothing, but only where the checks before it have passed. Other operands are undefined behaviour.
    Guarded,
    Reads,
    /// Changes memory, or does something else that others can see.
    Writes,
    /// Goes on or panics.
    Checks,
    /// Anything.
    Calls,
    /// Ends the block.
    Ends,
}

/// Where an operation may stand.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Where {
    Both,
    /// Only where types may have parameters.
    Generic,
}

/// Which flags an operation takes.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FlagSet {
    None,
    Int,
    Float,
    Address,
    Memory,
    Atomic,
    Call,
    Check,
    Branch,
}

/// The flags of an instruction. What a bit means depends on the operation, except for [`Flags::SIGNED`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Default, Debug)]
pub struct Flags(pub u16);

impl Flags {
    pub const NONE: Flags = Flags(0);
    /// The operands have a sign.
    pub const SIGNED: Flags = Flags(0x8000);

    /// For integers: a result that does not fit is undefined behaviour.
    pub const NO_WRAP: Flags = Flags(1);
    /// For divisions and shifts to the right: so is a remainder, or a bit that gets lost.
    pub const EXACT: Flags = Flags(2);

    /// For floats: any order of evaluation, as if numbers were exact.
    pub const ALGEBRAIC: Flags = Flags(1);
    /// The same, and infinity and NaN are undefined behaviour.
    pub const FAST: Flags = Flags(2);

    /// For addresses: the result lies in the same object or right behind it.
    pub const IN_BOUNDS: Flags = Flags(1);

    /// For memory: the bits that hold the alignment, see [`Flags::align`].
    pub const ALIGN: Flags = Flags(0x3f);
    pub const VOLATILE: Flags = Flags(0x40);
    /// Nothing changes this memory after it can be read, as in a vtable.
    pub const FIXED: Flags = Flags(0x80);
    /// Some of the bytes may have no value.
    pub const PARTIAL: Flags = Flags(0x100);
    pub const NONTEMPORAL: Flags = Flags(0x200);

    /// For atomics: the bits that hold the order.
    pub const ORDER: Flags = Flags(7);
    pub const RELAXED: Flags = Flags(1);
    pub const ACQUIRE: Flags = Flags(2);
    pub const RELEASE: Flags = Flags(3);
    pub const ACQUIRE_RELEASE: Flags = Flags(4);
    pub const SEQUENTIAL: Flags = Flags(5);
    /// For an exchange that did not happen, the same orders eight times as high.
    pub const FAILED_ORDER: Flags = Flags(7 << 3);
    /// An exchange may fail without a reason.
    pub const WEAK: Flags = Flags(0x40);
    /// Only for signal handlers of the same thread.
    pub const ONE_THREAD: Flags = Flags(0x80);
    /// For a load or a store that is atomic and volatile: it happens exactly as often as it is written.
    pub const EACH: Flags = Flags(0x100);

    /// For calls and checks: the bits that say what happens if it unwinds. None of them set is a mistake.
    pub const UNWIND: Flags = Flags(7);
    /// Unwinding goes on in the caller.
    pub const LEAVES: Flags = Flags(1);
    /// Unwinding ends the program.
    pub const ABORTS: Flags = Flags(2);
    /// It does not unwind. If it does, that is undefined behaviour.
    pub const NEVER: Flags = Flags(3);
    /// Unwinding goes on at the cold edge.
    pub const CLEANS: Flags = Flags(4);
    /// For calls: rarely happens.
    pub const RARE: Flags = Flags(8);
    /// Does not return.
    pub const NO_RETURN: Flags = Flags(16);
    /// For checks: goes on if the condition is false.
    pub const NOT: Flags = Flags(8);

    /// For branches: which way it nearly always goes.
    pub const LIKELY: Flags = Flags(1);
    pub const UNLIKELY: Flags = Flags(2);

    pub fn has(self, other: Flags) -> bool {
        self.0 & other.0 == other.0
    }

    pub fn only(self, mask: Flags) -> Flags {
        Flags(self.0 & mask.0)
    }

    /// The largest alignment that an access can state. `rustc` allows no type more than 2^29.
    pub const MOST_ALIGN: u64 = 1 << 62;

    /// The alignment of an access, which is a power of two.
    pub fn align(bytes: u64) -> Flags {
        assert!(bytes.is_power_of_two() && bytes <= Flags::MOST_ALIGN, "{bytes} is no alignment");
        Flags(bytes.trailing_zeros() as u16 + 1)
    }

    /// The alignment of a memory operation. Without one, it is that of the type.
    pub fn aligned(self) -> Option<u64> {
        match self.only(Flags::ALIGN).0 {
            0 => None,
            bits => Some(1 << (bits - 1)),
        }
    }
}

impl std::ops::BitOr for Flags {
    type Output = Flags;
    fn bitor(self, other: Flags) -> Flags {
        Flags(self.0 | other.0)
    }
}

/// A flag in the text form. It is set if the bits of `mask` are those of `is`.
pub struct Named {
    pub mask: Flags,
    pub is: Flags,
    pub name: &'static str,
}

const fn bit(is: Flags, name: &'static str) -> Named {
    Named { mask: is, is, name }
}

const fn part(mask: Flags, is: Flags, name: &'static str) -> Named {
    Named { mask, is, name }
}

const fn failed(is: Flags, name: &'static str) -> Named {
    Named { mask: Flags::FAILED_ORDER, is: Flags(is.0 << 3), name }
}

impl FlagSet {
    /// All flags of the set except for the alignment of memory operations, which is a number.
    pub fn names(self) -> &'static [Named] {
        const INT: &[Named] =
            &[bit(Flags::SIGNED, "signed"), bit(Flags::NO_WRAP, "no_wrap"), bit(Flags::EXACT, "exact")];
        const FLOAT: &[Named] = &[bit(Flags::ALGEBRAIC, "algebraic"), bit(Flags::FAST, "fast")];
        const ADDRESS: &[Named] = &[bit(Flags::IN_BOUNDS, "in_bounds")];
        const MEMORY: &[Named] = &[
            bit(Flags::VOLATILE, "volatile"),
            bit(Flags::FIXED, "fixed"),
            bit(Flags::PARTIAL, "partial"),
            bit(Flags::NONTEMPORAL, "nontemporal"),
        ];
        const ATOMIC: &[Named] = &[
            bit(Flags::SIGNED, "signed"),
            part(Flags::ORDER, Flags::RELAXED, "relaxed"),
            part(Flags::ORDER, Flags::ACQUIRE, "acquire"),
            part(Flags::ORDER, Flags::RELEASE, "release"),
            part(Flags::ORDER, Flags::ACQUIRE_RELEASE, "acquire_release"),
            part(Flags::ORDER, Flags::SEQUENTIAL, "sequential"),
            failed(Flags::RELAXED, "or_relaxed"),
            failed(Flags::ACQUIRE, "or_acquire"),
            failed(Flags::SEQUENTIAL, "or_sequential"),
            bit(Flags::WEAK, "weak"),
            bit(Flags::ONE_THREAD, "one_thread"),
            bit(Flags::EACH, "volatile"),
        ];
        const CALL: &[Named] = &[
            part(Flags::UNWIND, Flags::LEAVES, "leaves"),
            part(Flags::UNWIND, Flags::ABORTS, "aborts"),
            part(Flags::UNWIND, Flags::NEVER, "never"),
            part(Flags::UNWIND, Flags::CLEANS, "cleans"),
            bit(Flags::RARE, "rare"),
            bit(Flags::NO_RETURN, "no_return"),
        ];
        const CHECK: &[Named] = &[
            bit(Flags::SIGNED, "signed"),
            part(Flags::UNWIND, Flags::LEAVES, "leaves"),
            part(Flags::UNWIND, Flags::ABORTS, "aborts"),
            part(Flags::UNWIND, Flags::NEVER, "never"),
            part(Flags::UNWIND, Flags::CLEANS, "cleans"),
            bit(Flags::NOT, "not"),
        ];
        const BRANCH: &[Named] = &[bit(Flags::LIKELY, "likely"), bit(Flags::UNLIKELY, "unlikely")];
        match self {
            FlagSet::None => &[],
            FlagSet::Int => INT,
            FlagSet::Float => FLOAT,
            FlagSet::Address => ADDRESS,
            FlagSet::Memory => MEMORY,
            FlagSet::Atomic => ATOMIC,
            FlagSet::Call => CALL,
            FlagSet::Check => CHECK,
            FlagSet::Branch => BRANCH,
        }
    }

    /// Whether these flags have a meaning, which is to say a text.
    pub fn takes(self, flags: Flags) -> bool {
        let mut left = flags.0;
        for named in self.names() {
            if flags.only(named.mask) == named.is {
                left &= !named.mask.0;
            }
        }
        if self == FlagSet::Memory {
            left &= !Flags::ALIGN.0;
        }
        left == 0
    }
}

/// A row of the table.
pub struct Row {
    pub name: &'static str,
    pub words: [Word; 4],
    pub flags: FlagSet,
    pub effect: Effect,
    pub at: Where,
}

macro_rules! operations {
    ($($(#[$doc:meta])* $op:ident $name:literal [$($word:ident)+] $flags:ident $effect:ident $at:ident;)+) => {
        /// What an instruction computes or does. `a`, `b`, `c` and `d` are its words.
        #[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
        #[repr(u16)]
        pub enum Op {
            $($(#[$doc])* $op,)+
        }

        impl Op {
            pub const ALL: &[Op] = &[$(Op::$op),+];
        }

        static TABLE: &[Row] = &[$(Row {
            name: $name,
            words: [$(Word::$word),+],
            flags: FlagSet::$flags,
            effect: Effect::$effect,
            at: Where::$at,
        }),+];
    };
}

impl Op {
    #[inline]
    pub fn row(self) -> &'static Row {
        &TABLE[self as usize]
    }

    pub fn ends(self) -> bool {
        self.row().effect == Effect::Ends
    }

    pub fn named(name: &str) -> Option<Op> {
        Op::ALL.iter().copied().find(|op| op.row().name == name)
    }
}

operations! {
    // ---------------------------------------------------------------- where values come from

    /// Argument number `a` of the block. Those of the first block are the function's.
    Param "param" [Number No No No] None Begins Both;
    /// A number, or an address without an object.
    Const "const" [Bits Rest Rest Rest] None Nothing Both;
    /// Any value, and not necessarily the same one each time.
    Undefined "undefined" [No No No No] None Nothing Both;
    /// Several values as one. Only calls, returns and [`Op::Part`] take them.
    Tuple "tuple" [List No No No] None Nothing Both;
    /// Value number `b` of a tuple.
    Part "part" [Value Number No No] None Nothing Both;

    // ---------------------------------------------------------------- addresses

    /// The address of a slot, and `b` bytes more.
    Slot "slot" [Slot Offset No No] None Nothing Both;
    /// The address of something with a name, and `b` bytes more.
    Link "link" [Link Long Rest No] None Nothing Both;
    /// The address that a thread-local variable has in this thread.
    ThreadLocal "thread_local" [Link No No No] None Nothing Both;
    /// Address `a`, and `b` bytes more.
    Offset "offset" [Value Long Rest No] Address Nothing Both;
    /// Address `a`, and `c` times `b` bytes more, and `d` bytes more. `b` has the size of an address and a sign.
    Index "index" [Value Value Number Offset] Address Nothing Both;
    /// How many bytes address `a` is behind address `b`. Undefined unless they are equal or belong to the same object.
    Distance "distance" [Value Value No No] None Guarded Both;
    /// The address without the bits that are not in `b`.
    MaskAddress "mask_address" [Value Value No No] None Nothing Both;
    /// Entry `b` of the vtable `a`.
    Entry "entry" [Value Number No No] None Nothing Both;
    /// The number of an address. Nothing can turn it into an address of the same object again.
    Number "number" [Value No No No] None Nothing Both;
    /// The number of an address, whose object [`Op::FromExposed`] can find from now on.
    Expose "expose" [Value No No No] None Writes Both;
    /// The address with this number, in one of the objects that were exposed.
    FromExposed "from_exposed" [Value No No No] None Nothing Both;

    // ---------------------------------------------------------------- integers, also in vectors

    Add "add" [Value Value No No] Int Nothing Both;
    Sub "sub" [Value Value No No] Int Nothing Both;
    Mul "mul" [Value Value No No] Int Nothing Both;
    /// Undefined for a zero in `b`, and with a sign for the one result that does not fit.
    Div "div" [Value Value No No] Int Guarded Both;
    Rem "rem" [Value Value No No] Int Guarded Both;
    And "and" [Value Value No No] None Nothing Both;
    Or "or" [Value Value No No] None Nothing Both;
    Xor "xor" [Value Value No No] None Nothing Both;
    /// Shifts by `b` modulo the number of bits. With `no_wrap`, a larger `b` is undefined behaviour.
    Shl "shl" [Value Value No No] Int Nothing Both;
    /// Fills with zeros, or with the sign.
    Shr "shr" [Value Value No No] Int Nothing Both;
    Neg "neg" [Value No No No] None Nothing Both;
    Not "not" [Value No No No] None Nothing Both;
    /// The result, and whether it did not fit.
    AddOver "add_over" [Value Value No No] Int Nothing Both;
    SubOver "sub_over" [Value Value No No] Int Nothing Both;
    MulOver "mul_over" [Value Value No No] Int Nothing Both;
    /// The result, or the nearest number that fits.
    AddLimited "add_limited" [Value Value No No] Int Nothing Both;
    SubLimited "sub_limited" [Value Value No No] Int Nothing Both;
    /// The lower and the upper half of `a * b + c + d`. The lower half has no sign.
    MulWide "mul_wide" [Value Value Value Value] Int Nothing Both;
    /// The product of polynomials over the numbers 0 and 1, as far as it fits.
    MulCarryless "mul_carryless" [Value Value No No] None Nothing Both;
    Min "min" [Value Value No No] Int Nothing Both;
    Max "max" [Value Value No No] Int Nothing Both;
    RotateLeft "rotate_left" [Value Value No No] None Nothing Both;
    RotateRight "rotate_right" [Value Value No No] None Nothing Both;
    /// The upper half of `a` and `b` in a row, shifted to the left by `c`, which is less than the number of bits.
    FunnelLeft "funnel_left" [Value Value Value No] None Nothing Both;
    /// The lower half, shifted to the right.
    FunnelRight "funnel_right" [Value Value Value No] None Nothing Both;
    CountOnes "count_ones" [Value No No No] None Nothing Both;
    /// The number of bits for a zero. With `no_wrap`, a zero is undefined behaviour.
    LeadingZeros "leading_zeros" [Value No No No] Int Nothing Both;
    TrailingZeros "trailing_zeros" [Value No No No] Int Nothing Both;
    SwapBytes "swap_bytes" [Value No No No] None Nothing Both;
    ReverseBits "reverse_bits" [Value No No No] None Nothing Both;

    // ---------------------------------------------------------------- comparisons

    /// Integers and addresses. In vectors, a lane of the result has all bits set or none.
    Eq "eq" [Value Value No No] None Nothing Both;
    Ne "ne" [Value Value No No] None Nothing Both;
    Lt "lt" [Value Value No No] Int Nothing Both;
    Le "le" [Value Value No No] Int Nothing Both;
    /// -1, 0 or 1 as a byte.
    Compare "compare" [Value Value No No] Int Nothing Both;
    /// Floats. Nothing is equal to NaN, less or greater.
    FloatEq "float_eq" [Value Value No No] None Nothing Both;
    FloatNe "float_ne" [Value Value No No] None Nothing Both;
    FloatLt "float_lt" [Value Value No No] None Nothing Both;
    FloatLe "float_le" [Value Value No No] None Nothing Both;
    /// `b` if `a`, else `c`. If `a` is a vector, lane by lane, and each of its lanes has all bits set or none.
    Select "select" [Value Value Value No] None Nothing Both;

    // ---------------------------------------------------------------- floats, also in vectors

    FloatAdd "float_add" [Value Value No No] Float Nothing Both;
    FloatSub "float_sub" [Value Value No No] Float Nothing Both;
    FloatMul "float_mul" [Value Value No No] Float Nothing Both;
    FloatDiv "float_div" [Value Value No No] Float Nothing Both;
    FloatRem "float_rem" [Value Value No No] Float Nothing Both;
    FloatNeg "float_neg" [Value No No No] None Nothing Both;
    FloatAbs "float_abs" [Value No No No] None Nothing Both;
    /// The size of `a` with the sign of `b`.
    CopySign "copy_sign" [Value Value No No] None Nothing Both;
    Sqrt "sqrt" [Value No No No] Float Nothing Both;
    /// `a * b + c`, rounded once.
    MulAdd "mul_add" [Value Value Value No] None Nothing Both;
    /// `a * b + c`, rounded once or twice.
    MulAddRelaxed "mul_add_relaxed" [Value Value Value No] None Nothing Both;
    /// The number, if one of them is NaN.
    FloatMin "float_min" [Value Value No No] None Nothing Both;
    FloatMax "float_max" [Value Value No No] None Nothing Both;
    /// NaN, if one of them is NaN.
    FloatMinimum "float_minimum" [Value Value No No] None Nothing Both;
    FloatMaximum "float_maximum" [Value Value No No] None Nothing Both;
    Floor "floor" [Value No No No] None Nothing Both;
    Ceil "ceil" [Value No No No] None Nothing Both;
    Trunc "trunc" [Value No No No] None Nothing Both;
    /// Halves away from zero.
    Round "round" [Value No No No] None Nothing Both;
    /// Halves to the even number.
    RoundEven "round_even" [Value No No No] None Nothing Both;

    // ---------------------------------------------------------------- from one type to another, also in vectors

    /// The lower bits.
    Truncate "truncate" [Value No No No] None Nothing Both;
    /// Fills with zeros, or with the sign. A `bool` becomes 0 or 1.
    Extend "extend" [Value No No No] Int Nothing Both;
    IntToFloat "int_to_float" [Value No No No] Int Nothing Both;
    /// The nearest integer towards zero that fits, and zero for NaN. With `no_wrap`, one that fits not is undefined
    /// behaviour.
    FloatToInt "float_to_int" [Value No No No] Int Nothing Both;
    FloatToFloat "float_to_float" [Value No No No] None Nothing Both;
    /// The same bits. An address keeps its object only if it stays an address.
    Bits "bits" [Value No No No] None Nothing Both;

    // ---------------------------------------------------------------- memory

    /// What is `b` bytes behind the address `a`. It reads in scope `c`, and only values of `d` are there.
    Load "load" [Value Offset Scope Range] Memory Reads Both;
    /// Puts `b` to the address `a` and `d` bytes more, in scope `c`.
    Store "store" [Value Value Scope Offset] Memory Writes Both;
    /// Copies `c` bytes to `a` from `b`. They do not overlap. The scope contains those of both addresses.
    Copy "copy" [Value Value Value Scope] Memory Writes Both;
    /// The same for bytes that may overlap.
    Move "move" [Value Value Value Scope] Memory Writes Both;
    /// Sets `c` bytes at `a` to the byte `b`.
    Fill "fill" [Value Value Value Scope] Memory Writes Both;
    /// Less than zero, zero or more than zero, as the first of `c` bytes at `a` and `b` that is not equal.
    CompareBytes "compare_bytes" [Value Value Value Scope] Memory Reads Both;
    /// Tells the processor to fetch memory. `b` is 0 for data to read, 1 for data to write and 2 for code, and `c` from
    /// 0 to 3 says how near.
    Prefetch "prefetch" [Value Number Number No] None Writes Both;

    AtomicLoad "atomic_load" [Value No Scope No] Atomic Writes Both;
    AtomicStore "atomic_store" [Value Value Scope No] Atomic Writes Both;
    /// The value before, as for all that follow.
    AtomicSwap "atomic_swap" [Value Value Scope No] Atomic Writes Both;
    /// Puts `c` there if `b` is there. The value before, and whether it was `b`.
    AtomicCompareSwap "atomic_compare_swap" [Value Value Value Scope] Atomic Writes Both;
    AtomicAdd "atomic_add" [Value Value Scope No] Atomic Writes Both;
    AtomicSub "atomic_sub" [Value Value Scope No] Atomic Writes Both;
    AtomicAnd "atomic_and" [Value Value Scope No] Atomic Writes Both;
    AtomicNand "atomic_nand" [Value Value Scope No] Atomic Writes Both;
    AtomicOr "atomic_or" [Value Value Scope No] Atomic Writes Both;
    AtomicXor "atomic_xor" [Value Value Scope No] Atomic Writes Both;
    AtomicMin "atomic_min" [Value Value Scope No] Atomic Writes Both;
    AtomicMax "atomic_max" [Value Value Scope No] Atomic Writes Both;
    Fence "fence" [No No No No] Atomic Writes Both;

    /// The slot has room from here on, and nothing in it has a value.
    Live "live" [Slot No No No] None Writes Both;
    /// The room of the slot may be used for others.
    Dead "dead" [Slot No No No] None Writes Both;

    // ---------------------------------------------------------------- checks, which panic

    /// Goes on if `a` is true, or false with `not`.
    Check "check" [Value Panic No Cold] Check Checks Both;
    /// Goes on if `a` is less than `b`. The panic gets both.
    CheckIndex "check_index" [Value Value Panic Cold] Check Checks Both;
    /// Goes on if the address `a` is a multiple of `b`. The panic gets `b` and the number of the address.
    CheckAligned "check_aligned" [Value Value Panic Cold] Check Checks Both;
    /// The result, if it fits.
    CheckAdd "check_add" [Value Value Panic Cold] Check Checks Both;
    CheckSub "check_sub" [Value Value Panic Cold] Check Checks Both;
    CheckMul "check_mul" [Value Value Panic Cold] Check Checks Both;
    /// The result, if `b` is less than the number of bits. With a sign, that is about the sign of `a`.
    CheckShl "check_shl" [Value Value Panic Cold] Check Checks Both;
    CheckShr "check_shr" [Value Value Panic Cold] Check Checks Both;

    // ---------------------------------------------------------------- calls

    Call "call" [Link List Signature Cold] Call Calls Both;
    CallAddress "call_address" [Value List Signature Cold] Call Calls Both;
    /// Assembly, which the link describes.
    Assembly "assembly" [Link List No Cold] Call Calls Both;
    /// An instruction of the processor, number `a` in the table of those.
    Machine "machine" [Number List No No] None Calls Both;
    /// Calls `a` with `b`. If that panics, calls `c` with `b` and the exception. The result says whether it did.
    Catch "catch" [Value Value Value No] None Calls Both;

    // ---------------------------------------------------------------- hints

    /// `a` is true, else this is undefined behaviour.
    Assume "assume" [Value No No No] None Writes Both;
    /// The same value, but nothing is known about it, and it counts as used.
    Opaque "opaque" [Value No No No] None Writes Both;
    /// Stops in a debugger.
    Breakpoint "breakpoint" [No No No No] None Writes Both;
    /// The program waits for another thread in a loop: `pause` on x86-64, `isb sy` on AArch64.
    Pause "pause" [No No No No] None Writes Both;

    // ---------------------------------------------------------------- vectors

    /// All lanes are `a`.
    Splat "splat" [Value No No No] None Nothing Both;
    /// Lane `b`.
    Lane "lane" [Value Number No No] None Nothing Both;
    LaneAt "lane_at" [Value Value No No] None Guarded Both;
    /// `a` with `b` in lane `c`.
    SetLane "set_lane" [Value Value Number No] None Nothing Both;
    SetLaneAt "set_lane_at" [Value Value Value No] None Guarded Both;
    /// The lanes with these numbers, counted through `a` and then `b`.
    Shuffle "shuffle" [Value Value Numbers No] None Nothing Both;
    /// The highest bit of each lane, the first lane in the lowest bit.
    LaneBits "lane_bits" [Value No No No] None Nothing Both;
    /// The opposite: all bits of a lane, or none.
    LanesOfBits "lanes_of_bits" [Value No No No] None Nothing Both;
    /// All lanes put together, in any order.
    ReduceAdd "reduce_add" [Value No No No] None Nothing Both;
    ReduceMul "reduce_mul" [Value No No No] None Nothing Both;
    ReduceAnd "reduce_and" [Value No No No] None Nothing Both;
    ReduceOr "reduce_or" [Value No No No] None Nothing Both;
    ReduceXor "reduce_xor" [Value No No No] None Nothing Both;
    ReduceMin "reduce_min" [Value No No No] Int Nothing Both;
    ReduceMax "reduce_max" [Value No No No] Int Nothing Both;
    /// `a`, and one lane of `b` after the other. With `algebraic`, in any order.
    ReduceFloatAdd "reduce_float_add" [Value Value No No] Float Nothing Both;
    ReduceFloatMul "reduce_float_mul" [Value Value No No] Float Nothing Both;
    ReduceFloatMin "reduce_float_min" [Value No No No] None Nothing Both;
    ReduceFloatMax "reduce_float_max" [Value No No No] None Nothing Both;
    /// Loads the lanes from `a` whose lane in `b` is set, and takes the others from `c`.
    LoadLanes "load_lanes" [Value Value Value Scope] Memory Reads Both;
    /// Stores the lanes of `b` to `a` whose lane in `c` is set.
    StoreLanes "store_lanes" [Value Value Value Scope] Memory Writes Both;
    /// The same, with an address for each lane.
    Gather "gather" [Value Value Value Scope] Memory Reads Both;
    Scatter "scatter" [Value Value Value Scope] Memory Writes Both;

    // ---------------------------------------------------------------- where the block ends

    Jump "jump" [Edge No No No] None Ends Both;
    /// To `b` if `a`, else to `c`.
    Branch "branch" [Value Edge Edge No] Branch Ends Both;
    /// To the edge beside the number that `a` is, else to `c`.
    Switch "switch" [Value Cases Edge No] None Ends Both;
    Return "return" [Maybe No No No] None Ends Both;
    /// Calls and returns what that returns, after the frame is gone.
    TailCall "tail_call" [Link List Signature No] None Ends Both;
    TailCallAddress "tail_call_address" [Value List Signature No] None Ends Both;
    /// Unwinding goes on in the caller. Only in a cleanup.
    Resume "resume" [No No No No] None Ends Both;
    /// Ends the program with an instruction that is not allowed.
    Abort "abort" [No No No No] None Ends Both;
    /// Undefined behaviour.
    Unreachable "unreachable" [No No No No] None Ends Both;

    // ---------------------------------------------------------------- what only types with parameters need

    /// The constant behind the link, whose value depends on parameters.
    Known "known" [Link No No No] None Nothing Generic;
    SizeOf "size_of" [Type No No No] None Nothing Generic;
    AlignOf "align_of" [Type No No No] None Nothing Generic;
    /// Whether dropping a value of the type does something.
    NeedsDrop "needs_drop" [Type No No No] None Nothing Generic;
    /// Where field `c` of variant `b` begins.
    OffsetOf "offset_of" [Type Number Number No] None Nothing Generic;
    /// A value of variant `b` from its fields. For a union, field `c` alone.
    Build "build" [List Number Number No] None Nothing Generic;
    /// Field `c` of variant `b`.
    Field "field" [Value Number Number No] None Nothing Generic;
    /// `a` with `b` in field `d` of variant `c`.
    SetField "set_field" [Value Value Number Number] None Nothing Generic;
    /// The discriminant of a value.
    Discriminant "discriminant" [Value No No No] None Nothing Generic;
    /// Marks what is at address `a`, of type `b`, as variant `c`.
    SetVariant "set_variant" [Value Type Number Scope] None Writes Generic;
    /// The address of field `d` of variant `c` in what is at address `a`, of type `b`.
    FieldAddress "field_address" [Value Type Number Number] None Nothing Generic;
    /// The address of element `c` in a row of values of type `b` that begins at `a`.
    ElementAddress "element_address" [Value Type Value No] Address Nothing Generic;
    /// Drops what is at address `a`, with the function behind `b`.
    Drop "drop" [Value Link No Cold] Call Calls Generic;
}
