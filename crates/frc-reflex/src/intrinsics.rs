//! The intrinsics that this crate knows. For the others the Rust function behind them is called, if there is one.
//!
//! All atomic operations are sequentially consistent, whatever ordering was asked for.

use frc_export::*;

use crate::lower::{At, Metadata, Source, Walk, negated};
use crate::machine::{Atomic, Cond, FloatOp, Machine, Mem, Op, Result, Skip, Symbol};
use crate::program::{Prim, PrimKind, Value};
use crate::simd::{Lanes, unsigned};

macro_rules! known {
    ($($variant:ident $($name:literal)|+),* $(,)?) => {
        #[derive(Clone, Copy, PartialEq, Eq, Debug)]
        pub enum Known {
            Lanes(Lanes),
            Float(FloatOp),
            /// A function of the C library, for `f32` and `f64`.
            Library([&'static str; 2]),
            $($variant),*
        }

        impl Known {
            pub fn named(name: &str) -> Option<Known> {
                match name {
                    $($($name)|+ => Some(Known::$variant),)*
                    _ => arithmetic(name)
                        .map(Known::Float)
                        .or_else(|| library(name).map(Known::Library))
                        .or_else(|| Lanes::named(name).map(Known::Lanes)),
                }
            }
        }
    };
}

known! {
    Abort "abort" | "abort_immediate" | "breakpoint" | "unreachable",
    AlignOfVal "align_of_val",
    ArithOffset "arith_offset",
    AssertValid "assert_inhabited" | "assert_zero_valid" | "assert_mem_uninitialized_valid",
    AtomicAnd "atomic_and",
    AtomicAdd "atomic_xadd",
    AtomicExchange "atomic_cxchg" | "atomic_cxchgweak",
    AtomicMax "atomic_max" | "atomic_umax",
    AtomicMin "atomic_min" | "atomic_umin",
    AtomicNand "atomic_nand",
    AtomicLoad "atomic_load",
    AtomicOr "atomic_or",
    AtomicStore "atomic_store",
    AtomicSub "atomic_xsub",
    AtomicSwap "atomic_xchg",
    AtomicXor "atomic_xor",
    BlackBox "black_box",
    CallerLocation "caller_location",
    CatchUnwind "catch_unwind",
    CompareBytes "compare_bytes",
    Copy "copy",
    CopyNonOverlapping "copy_nonoverlapping",
    ExactDiv "exact_div",
    Fabs "fabs",
    Fence "atomic_fence",
    FloatToInt "float_to_int_unchecked",
    FunnelLeft "unchecked_funnel_shl",
    FunnelRight "unchecked_funnel_shr",
    Leading "ctlz" | "ctlz_nonzero",
    Max "integer_max",
    Min "integer_min",
    Nothing "cold_path" | "atomic_singlethreadfence" | "assume" | "prefetch",
    OffsetFrom "ptr_offset_from" | "ptr_offset_from_unsigned",
    Ones "ctpop",
    Pause "pause" | "isb",
    RawEq "raw_eq",
    ReverseBits "bitreverse",
    RotateLeft "rotate_left",
    RotateRight "rotate_right",
    SaturatingAdd "saturating_add",
    SaturatingSub "saturating_sub",
    Select "select_unpredictable",
    SizeOfVal "size_of_val",
    Sqrt "sqrt",
    StaticallyKnown "is_val_statically_known",
    Swap "typed_swap_nonoverlapping",
    SwapBytes "bswap",
    Trailing "cttz" | "cttz_nonzero",
    VolatileLoad "volatile_load" | "unaligned_volatile_load",
    VolatileStore "volatile_store" | "unaligned_volatile_store",
    VtableAlign "vtable_align",
    VtableSize "vtable_size",
    WriteBytes "write_bytes" | "volatile_set_memory",
}

/// Arithmetic that may ignore some rules of floats, and does not here.
fn arithmetic(name: &str) -> Option<FloatOp> {
    match name.strip_suffix("_fast").or_else(|| name.strip_suffix("_algebraic"))? {
        "fadd" => Some(FloatOp::Add),
        "fsub" => Some(FloatOp::Sub),
        "fmul" => Some(FloatOp::Mul),
        "fdiv" => Some(FloatOp::Div),
        _ => None,
    }
}

fn library(name: &str) -> Option<[&'static str; 2]> {
    Some(match name {
        "ceil" => ["ceilf", "ceil"],
        "copysign" => ["copysignf", "copysign"],
        "cos" => ["cosf", "cos"],
        "exp" => ["expf", "exp"],
        "exp2" => ["exp2f", "exp2"],
        "floor" => ["floorf", "floor"],
        "fma" => ["fmaf", "fma"],
        "frem_fast" | "frem_algebraic" => ["fmodf", "fmod"],
        "log" => ["logf", "log"],
        "log10" => ["log10f", "log10"],
        "log2" => ["log2f", "log2"],
        "powf" => ["powf", "pow"],
        "powi" => ["__powisf2", "__powidf2"],
        "round" => ["roundf", "round"],
        "round_ties_even" => ["rintf", "rint"],
        "sin" => ["sinf", "sin"],
        "trunc" => ["truncf", "trunc"],
        _ => return None,
    })
}

const COUNT: Skip = Skip("an intrinsic with other arguments than expected");

impl<'p, M: Machine> Walk<'_, 'p, M> {
    /// The first type argument of an intrinsic.
    fn of(&self, inst: InstId) -> Result<TyId> {
        let args = &self.p.instances[inst.index()].args;
        args.iter().find_map(|arg| if let frc_export::Arg::Type { ty } = arg { Some(*ty) } else { None }).ok_or(COUNT)
    }

    /// Loads an operand that is one integer or pointer, or the first part of a wide pointer.
    fn first(&mut self, operand: &'p Operand, to: M::Reg) -> Result<Prim> {
        let (source, ty) = self.source(operand, M::FROM)?;
        let (Value::One(prim) | Value::Two(prim, ..)) = self.class(ty)?.value else {
            return Err(Skip("an intrinsic with an operand in memory"));
        };
        if prim.bytes > 8 || prim.float() {
            return Err(Skip("an intrinsic for 128 bits or floats"));
        }
        self.load_part(&source, 0, prim, to, M::A.floats[0])?;
        Ok(prim)
    }

    /// The same, but with zeros above the value.
    fn unsigned(&mut self, operand: &'p Operand, to: M::Reg) -> Result<Prim> {
        let (source, ty) = self.source(operand, M::FROM)?;
        let Value::One(prim @ Prim { bytes: ..=8, .. }) = self.class(ty)?.value else {
            return Err(Skip("an intrinsic for 128 bits"));
        };
        let prim = Prim { kind: PrimKind::Unsigned, ..prim };
        self.load_part(&source, 0, prim, to, M::A.floats[0])?;
        Ok(prim)
    }

    pub fn intrinsic(
        &mut self,
        known: Known,
        inst: InstId,
        args: &'p [Operand],
        result: &'p Place,
        span: Option<SpanId>,
    ) -> Result {
        let (a, b) = (M::A.ints[0], M::B.ints[0]);
        let word = Value::One(Prim::WORD);
        match (known, args) {
            (Known::Lanes(op), _) => self.lanes(op, args, result),
            (Known::Float(op), [left, right]) => {
                let (_, class) = self.operand(left, M::A)?;
                self.operand(right, M::B)?;
                let Value::One(prim @ Prim { bytes: 4 | 8, .. }) = class.value else {
                    return Err(Skip("a float of 16 or 128 bits"));
                };
                self.m.float(op, M::A.floats[0], M::B.floats[0], prim.bytes)?;
                self.store(result, class.value)
            }
            (Known::Library(names), _) => {
                let (mut ints, mut floats) = (0, 0);
                for operand in args {
                    let (source, ty) = self.source(operand, M::FROM)?;
                    let Value::One(prim @ Prim { bytes: 4 | 8, .. }) = self.class(ty)?.value else {
                        return Err(Skip("a float of 16 or 128 bits"));
                    };
                    self.load_part(&source, 0, prim, M::ARGS[ints], M::FLOAT_ARGS[floats])?;
                    if prim.float() { floats += 1 } else { ints += 1 }
                }
                let value = self.of(inst).and_then(|of| self.class(of))?.value;
                let Value::One(prim) = value else { return Err(COUNT) };
                self.m.call(Symbol::Runtime(names[usize::from(prim.bytes == 8)]), None)?;
                self.store(result, value)
            }
            (Known::Nothing, _) => Ok(()),
            // What does not fit may give any number, so the one of `as` is fine.
            (Known::FloatToInt, [value]) => {
                let Some(Arg::Type { ty }) = self.p.instances[inst.index()].args.last() else { return Err(COUNT) };
                let target = self.class(*ty)?.value;
                self.float_cast(result, Cast::FloatToInt, value, target)
            }
            (Known::Abort, _) => self.m.trap(),
            (Known::Fence, _) => self.m.fence(),
            (Known::Pause, _) => self.m.pause(),
            (Known::StaticallyKnown, _) => {
                self.m.constant(a, 0)?;
                self.store_int(result)
            }
            (Known::SizeOfVal | Known::AlignOfVal, [pointer]) => {
                let of = self.of(inst)?;
                self.measure(of, pointer)?;
                if known == Known::AlignOfVal {
                    self.m.copy(a, M::A.ints[1])?;
                }
                self.store(result, word)
            }
            (Known::VtableSize | Known::VtableAlign, [table]) => {
                self.first(table, a)?;
                let offset = if known == Known::VtableSize { 8 } else { 16 };
                self.m.load(a, Mem { base: a, offset }, 8, false)?;
                self.store(result, word)
            }
            (Known::AssertValid, _) => {
                let layout = self.of(inst).and_then(|of| self.layout(of))?;
                // A range that wraps around contains zero.
                let zero_fits =
                    |scalar: &Scalar| scalar.valid.is_none_or(|valid| valid.start == 0 || valid.start > valid.end);
                let valid = !layout.uninhabited
                    && match &layout.repr {
                        _ if self.asks_only_for_a_value(inst) => true,
                        AbiRepr::Scalar { value } => zero_fits(value),
                        AbiRepr::Pair { a, b, .. } => zero_fits(a) && zero_fits(b),
                        _ => true,
                    };
                // rustc would also print a message.
                if valid { Ok(()) } else { self.m.trap() }
            }
            (Known::BlackBox, [value]) => self.move_to(result, value),
            (Known::VolatileLoad, [pointer]) => {
                self.first(pointer, M::FROM[0])?;
                let of = self.of(inst)?;
                let to = self.place(result, M::TO)?;
                let size = self.class(of)?.size;
                self.m.copy_memory(to.mem, Mem { base: M::FROM[0], offset: 0 }, size)
            }
            (Known::VolatileStore, [pointer, value]) => {
                self.first(pointer, M::TO[0])?;
                let ty = self.of(inst)?;
                self.put(At { mem: Mem { base: M::TO[0], offset: 0 }, ty, metadata: Metadata::None }, value)
            }
            (Known::Swap, [left, right]) => {
                let class = self.of(inst).and_then(|of| self.class(of))?;
                let kept = self.m.slot(class.size, class.align.min(16))?;
                let (one, other) = (Mem { base: M::FROM[0], offset: 0 }, Mem { base: M::TO[0], offset: 0 });
                self.first(right, other.base)?;
                self.first(left, one.base)?;
                self.m.copy_memory(kept, one, class.size)?;
                self.m.copy_memory(one, other, class.size)?;
                self.m.copy_memory(other, kept, class.size)
            }
            (Known::Copy | Known::CopyNonOverlapping, [from, to, count]) => {
                let size = self.of(inst).and_then(|of| self.class(of))?.size;
                let name = if known == Known::Copy { "memmove" } else { "memcpy" };
                self.copy_between(Symbol::Runtime(name), to, from, count, size)
            }
            (Known::WriteBytes, [to, byte, count]) => {
                let size = self.of(inst).and_then(|of| self.class(of))?.size;
                for (register, operand) in M::ARGS.iter().zip([to, byte, count]) {
                    self.first(operand, *register)?;
                }
                if size != 1 {
                    self.m.binary_constant(Op::Mul, M::ARGS[2], size, 8, false)?;
                }
                self.m.call(Symbol::Runtime("memset"), None)
            }
            (Known::CompareBytes, [left, right, count]) => {
                for (register, operand) in M::ARGS.iter().zip([left, right, count]) {
                    self.first(operand, *register)?;
                }
                self.m.call(Symbol::Runtime("memcmp"), None)?;
                self.m.copy(a, M::RESULTS[0])?;
                self.store_int(result)
            }
            (Known::RawEq, [left, right]) => {
                let size = self.of(inst).and_then(|of| self.class(of))?.size;
                self.first(left, M::ARGS[0])?;
                self.first(right, M::ARGS[1])?;
                self.m.constant(M::ARGS[2], size)?;
                self.m.call(Symbol::Runtime("memcmp"), None)?;
                self.m.compare_constant(M::RESULTS[0], 0, 4)?;
                self.m.set(a, Cond::Eq)?;
                self.store_int(result)
            }
            (Known::CatchUnwind, [run, data, caught]) => {
                self.first(data, M::ARGS[0])?;
                self.first(run, M::FROM[0])?;
                let start = self.here();
                self.m.call_register(M::FROM[0])?;
                if !self.p.unwinds() {
                    self.m.constant(a, 0)?;
                    return self.store_int(result);
                }
                let (end, done) = (self.here(), self.m.label());
                self.m.constant(a, 0)?;
                self.store_int(result)?;
                self.m.jump(done)?;
                let pad = self.catch();
                self.site_until(start, end, Some(pad));
                self.m.copy(M::ARGS[1], M::RESULTS[0])?;
                self.first(data, M::ARGS[0])?;
                self.first(caught, M::FROM[0])?;
                let start = self.here();
                self.m.call_register(M::FROM[0])?;
                self.site(start, None);
                self.m.constant(a, 1)?;
                self.store_int(result)?;
                self.m.bind(done);
                Ok(())
            }
            (Known::CallerLocation, _) => {
                match (span, self.location) {
                    (Some(span), _) => {
                        self.load_part(&Source::Address(Symbol::Caller(span)), 0, Prim::WORD, a, M::A.floats[0])?
                    }
                    (None, Some(own)) => self.m.load(a, own, 8, false)?,
                    (None, None) => return Err(Skip("a call from nowhere")),
                }
                self.store(result, word)
            }
            (Known::Select, [cond, yes, no]) => {
                let (otherwise, done) = (self.m.label(), self.m.label());
                self.first(cond, a)?;
                self.m.compare_constant(a, 0, 1)?;
                self.m.jump_if(Cond::Eq, otherwise)?;
                self.move_to(result, yes)?;
                self.m.jump(done)?;
                self.m.bind(otherwise);
                self.move_to(result, no)?;
                self.m.bind(done);
                Ok(())
            }
            (Known::ArithOffset, [pointer, count]) => {
                let size = self.of(inst).and_then(|of| self.class(of))?.size;
                self.first(pointer, a)?;
                self.first(count, b)?;
                self.m.scaled(a, a, b, size, 0)?;
                self.store(result, word)
            }
            (Known::OffsetFrom, [pointer, base]) => {
                let size = self.of(inst).and_then(|of| self.class(of))?.size;
                self.first(pointer, a)?;
                self.first(base, b)?;
                self.m.binary(Op::Sub, a, b, 8, false)?;
                if size.is_power_of_two() {
                    self.m.binary_constant(Op::Shr, a, size.trailing_zeros().into(), 8, true)?;
                } else {
                    self.m.constant(b, size.max(1))?;
                    self.m.binary(Op::Div, a, b, 8, true)?;
                }
                self.store(result, word)
            }
            (Known::ExactDiv, [left, right]) => {
                let prim = self.first(left, a)?;
                self.first(right, b)?;
                self.m.binary(Op::Div, a, b, prim.bytes, prim.signed())?;
                self.store(result, Value::One(prim))
            }
            (Known::Max | Known::Min, [left, right]) => {
                let cond = if known == Known::Max { Cond::Gt } else { Cond::Lt };
                if let Some(prim) = self.wide_prim(left)? {
                    let (other, done) = (self.m.label(), self.m.label());
                    self.operand(left, M::A)?;
                    self.operand(right, M::B)?;
                    let cond = if prim.signed() { cond } else { unsigned(cond) };
                    let cond = self.m.wide_compare(cond, M::A.ints, M::B.ints)?;
                    self.m.jump_if(cond, other)?;
                    self.move_to(result, right)?;
                    self.m.jump(done)?;
                    self.m.bind(other);
                    self.move_to(result, left)?;
                    self.m.bind(done);
                    return Ok(());
                }
                let prim = self.first(left, a)?;
                self.first(right, b)?;
                self.m.compare(a, b, prim.bytes)?;
                self.m.select(a, if prim.signed() { cond } else { unsigned(cond) }, a, b)?;
                self.store(result, Value::One(prim))
            }
            (Known::SaturatingAdd | Known::SaturatingSub, [left, right]) => {
                let add = known == Known::SaturatingAdd;
                if let Some(prim) = self.wide_prim(left)? {
                    return self.wide_saturate(prim, add, left, right, result);
                }
                let prim = self.first(left, a)?;
                self.first(right, b)?;
                self.saturate(prim, add)?;
                self.store(result, Value::One(prim))
            }
            (Known::Leading | Known::Trailing | Known::Ones | Known::SwapBytes | Known::ReverseBits, [value])
                if self.wide_prim(value)?.is_some() =>
            {
                self.wide_bits(known, value, result)
            }
            (Known::Leading | Known::Trailing | Known::Ones, [value]) => {
                let prim = self.unsigned(value, a)?;
                match known {
                    Known::Leading => self.m.leading_zeros(a, prim.bytes)?,
                    Known::Trailing => self.m.trailing_zeros(a, prim.bytes)?,
                    _ => self.m.ones(a, prim.bytes)?,
                }
                self.store_int(result)
            }
            (Known::SwapBytes | Known::ReverseBits, [value]) => {
                let prim = self.unsigned(value, a)?;
                if known == Known::SwapBytes {
                    self.m.swap_bytes(a, prim.bytes)?;
                } else {
                    self.m.reverse_bits(a, prim.bytes)?;
                }
                self.store_int(result)
            }
            (Known::RotateLeft | Known::RotateRight, [value, distance]) => {
                self.funnel(known == Known::RotateLeft, value, value, distance, result)
            }
            (Known::FunnelLeft | Known::FunnelRight, [high, low, distance]) => {
                self.funnel(known == Known::FunnelLeft, high, low, distance, result)
            }
            (Known::Fabs, [value]) => {
                let prim = self.unsigned(value, a)?;
                self.m.binary_constant(Op::And, a, u64::MAX >> (65 - 8 * u32::from(prim.bytes)), prim.bytes, false)?;
                self.store(result, Value::One(prim))
            }
            (Known::Sqrt, [value]) => {
                let (_, class) = self.operand(value, M::A)?;
                let Value::One(prim) = class.value else { return Err(COUNT) };
                self.m.float_root(M::A.floats[0], prim.bytes)?;
                self.store(result, class.value)
            }
            (Known::AtomicLoad, [pointer]) => {
                let prim = self.atomic_prim(inst)?;
                self.first(pointer, M::FROM[0])?;
                self.m.atomic_load(a, M::FROM[0], prim.bytes)?;
                self.store(result, Value::One(prim))
            }
            (Known::AtomicStore, [pointer, value]) => {
                let prim = self.atomic_prim(inst)?;
                self.first(value, b)?;
                self.first(pointer, M::FROM[0])?;
                self.m.atomic_store(M::FROM[0], b, prim.bytes)
            }
            (
                Known::AtomicSwap
                | Known::AtomicAdd
                | Known::AtomicSub
                | Known::AtomicAnd
                | Known::AtomicOr
                | Known::AtomicXor,
                [pointer, value],
            ) => {
                let prim = self.atomic_prim(inst)?;
                let op = match known {
                    Known::AtomicSwap => Atomic::Swap,
                    Known::AtomicAdd => Atomic::Add,
                    Known::AtomicSub => Atomic::Sub,
                    Known::AtomicAnd => Atomic::And,
                    Known::AtomicOr => Atomic::Or,
                    _ => Atomic::Xor,
                };
                self.first(value, b)?;
                self.first(pointer, M::FROM[0])?;
                self.m.atomic(op, a, M::FROM[0], b, prim.bytes)?;
                self.store(result, Value::One(prim))
            }
            (Known::AtomicMax | Known::AtomicMin | Known::AtomicNand, [pointer, value]) => {
                // Computes the new value again until nobody changed the old one in between.
                let new = M::B.ints[1];
                let prim = self.first(value, b)?;
                self.first(pointer, M::FROM[0])?;
                self.m.load(a, Mem { base: M::FROM[0], offset: 0 }, prim.bytes, prim.signed())?;
                let again = self.m.label();
                self.m.bind(again);
                self.m.extend(a, prim.bytes, prim.signed())?;
                if known == Known::AtomicNand {
                    self.m.copy(new, a)?;
                    self.m.binary(Op::And, new, b, 8, false)?;
                    self.m.invert(new, 8)?;
                } else {
                    let cond = if known == Known::AtomicMax { Cond::Gt } else { Cond::Lt };
                    self.m.compare(a, b, prim.bytes)?;
                    self.m.select(new, if prim.signed() { cond } else { unsigned(cond) }, a, b)?;
                }
                let done = self.m.atomic_exchange(M::FROM[0], a, new, prim.bytes)?;
                self.m.jump_if(negated(done)?, again)?;
                self.store(result, Value::One(prim))
            }
            (Known::AtomicExchange, [pointer, expected, new]) => {
                let prim = self.atomic_prim(inst)?;
                self.first(expected, a)?;
                self.first(new, b)?;
                self.first(pointer, M::FROM[0])?;
                let cond = self.m.atomic_exchange(M::FROM[0], a, b, prim.bytes)?;
                self.m.set(b, cond)?;
                let to = self.place(result, M::TO)?;
                let Shape::Struct { fields } = &self.layout(to.ty)?.shape else { return Err(COUNT) };
                let [value, flag] = fields[..] else { return Err(COUNT) };
                self.m.store(to.mem.plus(value.offset as i64)?, a, prim.bytes)?;
                self.m.store(to.mem.plus(flag.offset as i64)?, b, 1)
            }
            _ => Err(COUNT),
        }
    }

    /// `assert_inhabited` accepts every type that has a value. The others also ask whether zeros are one.
    fn asks_only_for_a_value(&self, inst: InstId) -> bool {
        let (Code::Intrinsic { def } | Code::LlvmIntrinsic { def }) = self.p.instances[inst.index()].code else {
            return false;
        };
        let path = self.p.export.table::<Def>().get(def.0).map(|def| self.p.str(def.path));
        path.is_ok_and(|path| path.ends_with("assert_inhabited"))
    }

    /// The type that an atomic operation works on, as an integer.
    fn atomic_prim(&self, inst: InstId) -> Result<Prim> {
        match self.of(inst).and_then(|of| self.class(of))?.value {
            Value::One(prim) if prim.bytes <= 8 => Ok(Prim { bytes: prim.bytes, kind: PrimKind::Unsigned }),
            _ => Err(Skip("an atomic operation on 128 bits")),
        }
    }

    fn move_to(&mut self, to: &'p Place, value: &'p Operand) -> Result {
        let at = self.place(to, M::TO)?;
        self.put(at, value)
    }

    /// The type of an operand, if it is an integer of 128 bits.
    fn wide_prim(&self, operand: &'p Operand) -> Result<Option<Prim>> {
        Ok(match self.operand_ty(operand).and_then(|ty| self.class(ty))?.value {
            Value::One(prim) if prim.bytes == 16 && !prim.float() => Some(prim),
            _ => None,
        })
    }

    /// Adds or subtracts both first registers and stops at the limits of the type.
    pub fn saturate(&mut self, prim: Prim, add: bool) -> Result {
        let (a, b, limit) = (M::A.ints[0], M::B.ints[0], M::A.ints[1]);
        if prim.signed() {
            // The limit in the direction of the second operand.
            let most = u64::MAX >> (65 - 8 * u32::from(prim.bytes));
            self.m.copy(limit, b)?;
            self.m.binary_constant(Op::Shr, limit, 63, 8, true)?;
            self.m.binary_constant(Op::Xor, limit, if add { most } else { !most }, 8, true)?;
        } else {
            self.m.constant(limit, if add { u64::MAX } else { 0 })?;
        }
        let cond = self.m.checked(if add { Op::Add } else { Op::Sub }, a, b, prim.bytes, prim.signed())?;
        self.m.select(a, cond, limit, a)
    }

    fn wide_saturate(
        &mut self,
        prim: Prim,
        add: bool,
        left: &'p Operand,
        right: &'p Operand,
        result: &'p Place,
    ) -> Result {
        let (over, done) = (self.m.label(), self.m.label());
        let [low, high] = M::A.ints;
        self.operand(left, M::A)?;
        self.operand(right, M::B)?;
        let cond = self.m.wide_checked(if add { Op::Add } else { Op::Sub }, M::A.ints, M::B.ints, prim.signed())?;
        self.m.jump_if(cond, over)?;
        self.store(result, Value::One(prim))?;
        self.m.jump(done)?;
        self.m.bind(over);
        if prim.signed() {
            self.operand(right, M::A)?;
            self.m.binary_constant(Op::Shr, high, 63, 8, true)?;
            if !add {
                self.m.invert(high, 8)?;
            }
            self.m.copy(low, high)?;
            self.m.invert(low, 8)?;
            self.m.binary_constant(Op::Xor, high, u64::MAX >> 1, 8, false)?;
        } else {
            let limit = if add { u64::MAX } else { 0 };
            self.m.constant(low, limit)?;
            self.m.constant(high, limit)?;
        }
        self.store(result, Value::One(prim))?;
        self.m.bind(done);
        Ok(())
    }

    /// Counts or reorders the bits of 128.
    fn wide_bits(&mut self, known: Known, value: &'p Operand, result: &'p Place) -> Result {
        let (_, class) = self.operand(value, M::A)?;
        let ([low, high], other) = (M::A.ints, M::B.ints[0]);
        for half in [low, high] {
            match known {
                Known::Leading => self.m.leading_zeros(half, 8)?,
                Known::Trailing => self.m.trailing_zeros(half, 8)?,
                Known::Ones => self.m.ones(half, 8)?,
                Known::SwapBytes => self.m.swap_bytes(half, 8)?,
                _ => self.m.reverse_bits(half, 8)?,
            }
        }
        match known {
            Known::SwapBytes | Known::ReverseBits => {
                self.m.copy(other, low)?;
                self.m.copy(low, high)?;
                self.m.copy(high, other)?;
                return self.store(result, class.value);
            }
            Known::Ones => self.m.binary(Op::Add, low, high, 8, false)?,
            _ => {
                let (near, far) = if known == Known::Leading { (high, low) } else { (low, high) };
                self.m.compare_constant(near, 64, 8)?;
                self.m.address(far, Mem { base: far, offset: 64 })?;
                self.m.select(low, Cond::Eq, far, near)?;
            }
        }
        self.store_int(result)
    }

    /// The same as [`Walk::funnel`] for 128 bits.
    fn wide_funnel(
        &mut self,
        left: bool,
        whole: &'p Operand,
        rest: &'p Operand,
        distance: &'p Operand,
        result: &'p Place,
    ) -> Result {
        let by = M::B.ints[0];
        let kept = self.m.slot(16, 16)?;
        let (there, back) = if left { (Op::Shl, Op::Shr) } else { (Op::Shr, Op::Shl) };
        let (_, class) = self.operand(whole, M::A)?;
        self.first(distance, by)?;
        self.m.wide(there, M::A.ints, M::B.ints, false)?;
        self.m.store(kept, M::A.ints[0], 8)?;
        self.m.store(kept.plus(8)?, M::A.ints[1], 8)?;
        self.operand(rest, M::A)?;
        self.m.constant(by, 1)?;
        self.m.wide(back, M::A.ints, M::B.ints, false)?;
        self.first(distance, by)?;
        self.m.binary_constant(Op::And, by, 127, 4, false)?;
        self.m.binary_constant(Op::Xor, by, 127, 4, false)?;
        self.m.wide(back, M::A.ints, M::B.ints, false)?;
        self.m.load(M::B.ints[0], kept, 8, false)?;
        self.m.load(M::B.ints[1], kept.plus(8)?, 8, false)?;
        self.m.wide(Op::Or, M::A.ints, M::B.ints, false)?;
        self.store(result, class.value)
    }

    /// The upper half of `high:low` shifted left, or the lower half of it shifted right.
    fn funnel(
        &mut self,
        left: bool,
        high: &'p Operand,
        low: &'p Operand,
        distance: &'p Operand,
        result: &'p Place,
    ) -> Result {
        let ([first, second], by) = (M::A.ints, M::B.ints[0]);
        let (whole, rest) = if left { (high, low) } else { (low, high) };
        if self.wide_prim(whole)?.is_some() {
            return self.wide_funnel(left, whole, rest, distance, result);
        }
        let prim = self.unsigned(whole, first)?;
        self.unsigned(rest, second)?;
        self.first(distance, by)?;
        let (bytes, last) = (prim.bytes, 8 * u64::from(prim.bytes) - 1);
        let (there, back) = if left { (Op::Shl, Op::Shr) } else { (Op::Shr, Op::Shl) };
        self.m.binary_constant(Op::And, by, last, 4, false)?;
        self.m.binary(there, first, by, bytes, false)?;
        // In two steps, because a distance of the whole width is no distance.
        self.m.binary_constant(back, second, 1, bytes, false)?;
        self.m.binary_constant(Op::Xor, by, last, 4, false)?;
        self.m.binary(back, second, by, bytes, false)?;
        self.m.binary(Op::Or, first, second, bytes, false)?;
        self.store_int(result)
    }

    /// Size and alignment of what a pointer points to, in the two registers of the first operand.
    fn measure(&mut self, of: TyId, pointer: &'p Operand) -> Result {
        let class = self.class(of)?;
        let [size, align] = M::A.ints;
        if class.sized {
            self.m.constant(size, class.size)?;
            return self.m.constant(align, class.align);
        }
        let (source, _) = self.source(pointer, M::FROM)?;
        self.load_part(&source, 8, Prim::WORD, size, M::A.floats[0])?;
        if !self.ends_in_object(of) {
            // The number of elements in the last field, and whole steps of the alignment.
            let step = self.last_element(of)?;
            self.m.binary_constant(Op::Mul, size, step, 8, false)?;
            if class.size != 0 || !step.is_multiple_of(class.align) {
                let more = class.size + class.align - 1;
                self.m.binary_constant(Op::Add, size, more, 8, false)?;
                self.m.binary_constant(Op::And, size, !(class.align - 1), 8, false)?;
            }
            return self.m.constant(align, class.align);
        }
        let table = size;
        self.m.load(align, Mem { base: table, offset: 16 }, 8, false)?;
        self.m.load(size, Mem { base: table, offset: 8 }, 8, false)?;
        self.grow(of)
    }

    /// Turns size and alignment of the trait object at the end of a type into those of the whole.
    fn grow(&mut self, of: TyId) -> Result {
        if let Type::Dyn { .. } = self.p.types[of.index()] {
            return Ok(());
        }
        let layout = self.layout(of)?;
        let Shape::Struct { fields } = &layout.shape else { return Err(Skip("the size of an unusual type")) };
        let last = fields.last().ok_or(COUNT)?;
        self.grow(last.ty)?;
        let ([size, align], other) = (M::A.ints, M::B.ints[0]);
        if let Some(pack) = self.p.pack(of) {
            self.m.constant(other, pack)?;
            self.m.compare(align, other, 8)?;
            self.m.select(align, Cond::Below, align, other)?;
        }
        // The last field starts at a multiple of its own alignment, and the whole ends at one of the largest.
        self.m.address(other, Mem { base: align, offset: -1 })?;
        self.m.binary_constant(Op::Add, other, last.offset, 8, false)?;
        self.m.negate(align, 8)?;
        self.m.binary(Op::And, other, align, 8, false)?;
        self.m.binary(Op::Add, size, other, 8, false)?;
        self.m.negate(align, 8)?;
        // Of two powers of two, the larger one.
        self.m.constant(other, layout.align)?;
        self.m.compare(align, other, 8)?;
        self.m.select(align, Cond::Above, align, other)?;
        self.m.address(other, Mem { base: align, offset: -1 })?;
        self.m.binary(Op::Add, size, other, 8, false)?;
        self.m.invert(other, 8)?;
        self.m.binary(Op::And, size, other, 8, false)
    }

    /// Bytes per element of the slice or string at the end of a type.
    fn last_element(&self, mut ty: TyId) -> Result<u64> {
        loop {
            match &self.layout(ty)?.shape {
                Shape::Array { stride, .. } => return Ok(*stride),
                Shape::Struct { fields } => ty = fields.last().ok_or(COUNT)?.ty,
                _ => return Err(Skip("the size of an unusual type")),
            }
        }
    }
}
