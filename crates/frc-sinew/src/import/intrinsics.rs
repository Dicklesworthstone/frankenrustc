//! Functions that the compiler itself knows. For those that this file does not know, the Rust function behind them is
//! called, if there is one.
//!
//! What they mean follows `compiler/rustc_codegen_ssa/src/mir/intrinsic.rs`,
//! `compiler/rustc_codegen_llvm/src/intrinsic.rs` and
//! `compiler/rustc_const_eval/src/util/check_validity_requirement.rs` of `rustc` at 6f5af70d5 (MIT or Apache-2.0).

use std::borrow::Cow;

use frc_export as x;
use frc_export::{InstId, SpanId, TyId};

use super::calls::{Argument, Callee};
use super::function::{Base, Function, Held, Into, Spot};
use super::program::{Part, Shape, scalar};
use super::{Missing, Result, Target, missing};
use crate::body::{Convention, NONE, Pass, SignatureData, Value};
use crate::ops::{Flags, Op};
use crate::types::{Scalar, Type};

/// What came of an intrinsic.
pub(super) enum Done {
    Value(Held),
    /// The result is already where it belongs.
    Written,
    /// Nothing comes behind it.
    Ended,
}

const OTHER: Missing = missing("an intrinsic with other arguments than expected");

pub(super) fn unknown(name: &str) -> Missing {
    Missing(Cow::Owned(format!("the intrinsic {name}")))
}

/// An argument that is a single value.
pub(super) fn one(args: &[Argument], n: usize) -> Result<Value> {
    match args.get(n) {
        Some(Argument { held: Held::One(value), .. }) => Ok(*value),
        _ => Err(OTHER),
    }
}

/// Arithmetic that may ignore some rules of floats.
fn loose(name: &str) -> Option<(Op, Flags)> {
    let (name, flags) = match name.strip_suffix("_fast") {
        Some(name) => (name, Flags::FAST),
        None => (name.strip_suffix("_algebraic")?, Flags::ALGEBRAIC),
    };
    let op = match name {
        "fadd" => Op::FloatAdd,
        "fsub" => Op::FloatSub,
        "fmul" => Op::FloatMul,
        "fdiv" => Op::FloatDiv,
        "frem" => Op::FloatRem,
        _ => return None,
    };
    Some((op, flags))
}

/// The row of an intrinsic in [`LIBRARY`](super::LIBRARY).
fn library(name: &str) -> Option<u32> {
    Some(match name {
        "cos" => 0,
        "exp" => 1,
        "exp2" => 2,
        "log" => 3,
        "log10" => 4,
        "log2" => 5,
        "powf" => 6,
        "powi" => 7,
        "scalbn" => 8,
        "sin" => 9,
        _ => return None,
    })
}

/// Operations on one float that give another one.
pub(super) fn rounding(name: &str) -> Option<Op> {
    Some(match name {
        "ceil" => Op::Ceil,
        "fabs" => Op::FloatAbs,
        "floor" => Op::Floor,
        "round" => Op::Round,
        "round_ties_even" => Op::RoundEven,
        "sqrt" | "fsqrt" => Op::Sqrt,
        "trunc" => Op::Trunc,
        _ => return None,
    })
}

/// Operations on the bits of an integer that give another one of the same type.
pub(super) fn counting(name: &str) -> Option<(Op, Flags)> {
    Some(match name {
        "bitreverse" => (Op::ReverseBits, Flags::NONE),
        "bswap" => (Op::SwapBytes, Flags::NONE),
        "ctlz" => (Op::LeadingZeros, Flags::NONE),
        "ctlz_nonzero" => (Op::LeadingZeros, Flags::NO_WRAP),
        "ctpop" => (Op::CountOnes, Flags::NONE),
        "cttz" => (Op::TrailingZeros, Flags::NONE),
        "cttz_nonzero" => (Op::TrailingZeros, Flags::NO_WRAP),
        _ => return None,
    })
}

/// Operations on two values of one type that give another one, and whether they need to know of a sign.
fn two(name: &str) -> Option<(Op, Flags, bool)> {
    Some(match name {
        "carryless_mul" => (Op::MulCarryless, Flags::NONE, false),
        "copysign" => (Op::CopySign, Flags::NONE, false),
        "disjoint_bitor" => (Op::Or, Flags::NONE, false),
        "exact_div" => (Op::Div, Flags::EXACT, true),
        "integer_max" => (Op::Max, Flags::NONE, true),
        "integer_min" => (Op::Min, Flags::NONE, true),
        "maximum" => (Op::FloatMaximum, Flags::NONE, false),
        "maximum_number_nsz" => (Op::FloatMax, Flags::NONE, false),
        "minimum" => (Op::FloatMinimum, Flags::NONE, false),
        "minimum_number_nsz" => (Op::FloatMin, Flags::NONE, false),
        "rotate_left" => (Op::RotateLeft, Flags::NONE, false),
        "rotate_right" => (Op::RotateRight, Flags::NONE, false),
        "saturating_add" => (Op::AddLimited, Flags::NONE, true),
        "saturating_sub" => (Op::SubLimited, Flags::NONE, true),
        _ => return None,
    })
}

/// Whether a byte everywhere is a value of this scalar.
fn allows(of: x::Scalar, byte: u8) -> Result<bool> {
    let bytes = scalar(of.kind)?.bytes();
    let number = u128::from_le_bytes([byte; 16]) >> (128 - 8 * bytes);
    Ok(of.valid.is_none_or(|valid| {
        let (first, last) = (valid.start <= number, number <= valid.end);
        if valid.start <= valid.end { first && last } else { first || last }
    }))
}

impl Function<'_, '_, '_> {
    /// Does what an intrinsic does. Returns the block that comes next.
    pub fn intrinsic(
        &mut self,
        inst: InstId,
        args: &[Argument],
        into: Into,
        to: Option<x::Block>,
        unwind: x::Unwind,
        span: SpanId,
    ) -> Result<Option<x::Block>> {
        let name = self.p.name(inst);
        let instance = self.p.instance(inst);
        if let x::Code::LlvmIntrinsic { .. } = instance.code {
            // What `spin_loop` uses on x86-64 and AArch64. The second takes a number, which can only be 15.
            if let "pause" | "isb" = name {
                self.b.push(Op::Pause, Flags::NONE, Type::NOTHING, [0; 4]);
                return self.after(into, Held::Nothing, None, to);
            }
            return Err(Missing(Cow::Owned(format!("the LLVM intrinsic {name}"))));
        }
        let done = match name.strip_prefix("simd_") {
            Some(name) => Some(self.lanes(name, inst, args, into)?),
            None => self.known_function(name, inst, args, into, span)?,
        };
        match (done, instance.behind) {
            (Some(Done::Value(held)), _) => self.after(into, held, None, to),
            (Some(Done::Written), _) => {
                if to.is_none() {
                    self.unreachable();
                }
                Ok(to)
            }
            (Some(Done::Ended), _) => Ok(None),
            (None, Some(behind)) => self.finish_call(Callee::Instance(behind), args, into, to, unwind, span),
            (None, None) => Err(unknown(name)),
        }
    }

    /// Type argument `n` of an intrinsic.
    pub fn type_arg(&self, inst: InstId, n: usize) -> Result<TyId> {
        let mut types = self.p.instance(inst).args.iter().filter_map(|arg| match arg {
            x::Arg::Type { ty } => Some(*ty),
            _ => None,
        });
        types.nth(n).ok_or(OTHER)
    }

    /// Constant argument `n`. For an enum, that is the number of the variant.
    pub fn const_arg(&self, inst: InstId, n: usize) -> Result<u128> {
        let mut consts = self.p.instance(inst).args.iter().filter_map(|arg| match arg {
            x::Arg::Const { value } => Some(&self.p.constant(*value).value),
            _ => None,
        });
        let value = match consts.nth(n) {
            Some(x::ConstValue::Tree { of }) => of.first().map(|first| &self.p.constant(*first).value),
            value => value,
        };
        match value {
            Some(x::ConstValue::Bits { bits, .. }) => Ok(*bits),
            _ => Err(OTHER),
        }
    }

    /// The register that holds values of a type.
    pub fn register(&self, ty: TyId) -> Result<Part> {
        match self.p.shape(ty)? {
            Shape::One(part) => Ok(part),
            _ => Err(OTHER),
        }
    }

    fn order(&self, inst: InstId, n: usize) -> Result<Flags> {
        Ok(match self.const_arg(inst, n)? {
            0 => Flags::RELAXED,
            1 => Flags::RELEASE,
            2 => Flags::ACQUIRE,
            3 => Flags::ACQUIRE_RELEASE,
            4 => Flags::SEQUENTIAL,
            _ => return Err(OTHER),
        })
    }

    /// Nothing for an intrinsic that this does not know.
    fn known_function(
        &mut self,
        name: &str,
        inst: InstId,
        args: &[Argument],
        into: Into,
        span: SpanId,
    ) -> Result<Option<Done>> {
        let to = self.wanted_ty(into);
        let none = Flags::NONE;
        let arg = |n| one(args, n);
        if let Some(name) = name.strip_prefix("atomic_") {
            return self.atomic(name, inst, args, to).map(Some);
        }
        if let Some((op, flags)) = loose(name) {
            let (a, b) = (arg(0)?, arg(1)?);
            let ty = self.ty(a);
            return Ok(Some(Done::Value(Held::One(self.b.two(op, flags, ty, a, b)))));
        }
        if let Some(row) = library(name) {
            return self.library(row, args).map(|value| Some(Done::Value(Held::One(value))));
        }
        if let Some(op) = rounding(name) {
            let a = arg(0)?;
            let ty = self.ty(a);
            return Ok(Some(Done::Value(Held::One(self.b.one(op, none, ty, a)))));
        }
        if let Some((op, flags)) = counting(name) {
            let a = arg(0)?;
            let ty = self.ty(a);
            let value = self.b.one(op, flags, ty, a);
            // Those that count return a `u32`.
            let to = self.register(to)?.ty;
            return Ok(Some(Done::Value(Held::One(self.resize(value, false, to)))));
        }
        if let Some((op, flags, signed)) = two(name) {
            let (a, b) = (arg(0)?, arg(1)?);
            let sign = if signed && self.is_signed(args[0].ty)? { Flags::SIGNED } else { none };
            let ty = self.ty(a);
            return Ok(Some(Done::Value(Held::One(self.b.two(op, flags | sign, ty, a, b)))));
        }
        let held = match name {
            "abort" | "abort_immediate" => {
                self.b.push(Op::Abort, none, Type::NOTHING, [0; 4]);
                return Ok(Some(Done::Ended));
            }
            "unreachable" => {
                self.unreachable();
                return Ok(Some(Done::Ended));
            }
            "breakpoint" | "resumable_breakpoint" => {
                self.b.push(Op::Breakpoint, none, Type::NOTHING, [0; 4]);
                Held::Nothing
            }
            "cold_path" => Held::Nothing,
            "is_val_statically_known" => Held::One(self.b.number(Type::BOOL, 0)),
            "caller_location" => Held::One(self.caller(span)?),
            "assert_inhabited" | "assert_zero_valid" | "assert_mem_uninitialized_valid" => {
                let of = self.type_arg(inst, 0)?;
                let valid = match name {
                    "assert_inhabited" => !self.p.layout(of)?.uninhabited,
                    "assert_zero_valid" => self.is_valid(of, 0)?,
                    _ => self.is_valid(of, 1)?,
                };
                if !valid {
                    return Err(missing("the message of a type that does not allow such bytes"));
                }
                Held::Nothing
            }

            "black_box" => {
                let arg = args.first().ok_or(OTHER)?;
                match (arg.held, into) {
                    (Held::At(_), Into::Memory(spot)) => {
                        self.store(spot, arg.held, arg.ty)?;
                        self.hide(Held::At(spot))?;
                        return Ok(Some(Done::Written));
                    }
                    (held, _) => self.hide(held)?,
                }
            }
            "select_unpredictable" => {
                let (Some(yes), Some(no)) = (args.get(1), args.get(2)) else { return Err(OTHER) };
                self.choose(arg(0)?, yes.held, no.held)?
            }
            "fma" | "fmuladd" => {
                let (a, b, c) = (arg(0)?, arg(1)?, arg(2)?);
                let op = if name == "fma" { Op::MulAdd } else { Op::MulAddRelaxed };
                let ty = self.ty(a);
                Held::One(self.b.push(op, none, ty, [a.0, b.0, c.0, 0]))
            }
            "float_to_int_unchecked" => {
                let part = self.register(to)?;
                let sign = if part.signed { Flags::SIGNED } else { none };
                Held::One(self.b.one(Op::FloatToInt, sign | Flags::NO_WRAP, part.ty, arg(0)?))
            }
            "unchecked_funnel_shl" | "unchecked_funnel_shr" => {
                let (a, b, by) = (arg(0)?, arg(1)?, arg(2)?);
                let op = if name == "unchecked_funnel_shl" { Op::FunnelLeft } else { Op::FunnelRight };
                let ty = self.ty(a);
                Held::One(self.b.push(op, none, ty, [a.0, b.0, by.0, 0]))
            }
            "carrying_mul_add" => {
                let (a, b, c, d) = (arg(0)?, arg(1)?, arg(2)?, arg(3)?);
                let sign = if self.is_signed(args[0].ty)? { Flags::SIGNED } else { none };
                let half = self.ty(a).as_scalar().ok_or(OTHER)?;
                let both = self.b.push(Op::MulWide, sign, Type::tuple(&[half, half]), [a.0, b.0, c.0, d.0]);
                let (low, high) = self.parts(both);
                self.pair(to, low, high)?
            }

            "arith_offset" => {
                let stride = self.p.layout(self.type_arg(inst, 0)?)?.size;
                Held::One(self.index(arg(0)?, arg(1)?, stride, 0, false))
            }
            "ptr_mask" => Held::One(self.b.two(Op::MaskAddress, none, Type::ADDRESS, arg(0)?, arg(1)?)),
            "ptr_offset_from" | "ptr_offset_from_unsigned" => {
                let size = self.p.layout(self.type_arg(inst, 0)?)?.size;
                let bytes = self.b.two(Op::Distance, none, Type::I64, arg(0)?, arg(1)?);
                let sign = if name == "ptr_offset_from" { Flags::SIGNED } else { none };
                match size {
                    0 => {
                        // Whoever counts elements without a size has no answer.
                        self.impossible();
                        self.undefined(to)?
                    }
                    1 => Held::One(bytes),
                    _ => {
                        let size = self.word(size);
                        Held::One(self.b.two(Op::Div, sign | Flags::EXACT, Type::I64, bytes, size))
                    }
                }
            }
            "size_of_val" | "align_of_val" => {
                let of = self.type_arg(inst, 0)?;
                let layout = self.p.layout(of)?;
                let size = name == "size_of_val";
                Held::One(match args.first().map(|arg| arg.held) {
                    Some(Held::One(_)) if layout.sized => self.word(if size { layout.size } else { layout.align }),
                    Some(Held::Two(_, meta)) if size => self.size_of(of, meta)?,
                    Some(Held::Two(_, meta)) => self.align_of(of, meta)?,
                    _ => return Err(missing("the size of a type that nobody knows")),
                })
            }
            "vtable_size" => Held::One(self.number_in_vtable(arg(0)?, 1)),
            "vtable_align" => Held::One(self.number_in_vtable(arg(0)?, 2)),

            "copy" | "copy_nonoverlapping" => {
                let op = if name == "copy" { Op::Move } else { Op::Copy };
                self.copy_many(op, arg(1)?, arg(0)?, arg(2)?, self.type_arg(inst, 0)?, none)?;
                Held::Nothing
            }
            "volatile_copy_memory" | "volatile_copy_nonoverlapping_memory" => {
                let op = if name == "volatile_copy_memory" { Op::Move } else { Op::Copy };
                self.copy_many(op, arg(0)?, arg(1)?, arg(2)?, self.type_arg(inst, 0)?, Flags::VOLATILE)?;
                Held::Nothing
            }
            "write_bytes" | "volatile_set_memory" => {
                let flags = if name == "write_bytes" { none } else { Flags::VOLATILE };
                let layout = self.p.layout(self.type_arg(inst, 0)?)?;
                if layout.size != 0 {
                    let (address, byte) = (arg(0)?, arg(1)?);
                    let size = self.times(arg(2)?, layout.size);
                    let flags = flags | Flags::align(layout.align);
                    self.b.push(Op::Fill, flags, Type::NOTHING, [address.0, byte.0, size.0, 0]);
                }
                Held::Nothing
            }
            "volatile_load" => {
                let from = self.found(arg(0)?, self.type_arg(inst, 0)?)?;
                match (self.p.shape(from.ty)?, into) {
                    (Shape::Nothing, _) => Held::Nothing,
                    (Shape::One(part), _) => Held::One(self.load_as(from, 0, part, Flags::VOLATILE)),
                    (Shape::Two(a, b, second), _) => {
                        let a = self.load_as(from, 0, a, Flags::VOLATILE);
                        Held::Two(a, self.load_as(from, second, b, Flags::VOLATILE))
                    }
                    (Shape::Memory, Into::Memory(spot)) => {
                        let size = self.p.layout(from.ty)?.size;
                        self.copy(spot, from, size, Flags::VOLATILE);
                        return Ok(Some(Done::Written));
                    }
                    (Shape::Memory, Into::Local(_)) => return Err(OTHER),
                }
            }
            "volatile_store" | "nontemporal_store" => {
                let to = self.found(arg(0)?, self.type_arg(inst, 0)?)?;
                let value = args.get(1).ok_or(OTHER)?;
                let flags = if name == "volatile_store" { Flags::VOLATILE } else { Flags::NONTEMPORAL };
                self.store_with(to, value.held, value.ty, flags)?;
                Held::Nothing
            }
            "typed_swap_nonoverlapping" => {
                let of = self.type_arg(inst, 0)?;
                let (one, other) = (self.found(arg(0)?, of)?, self.found(arg(1)?, of)?);
                if let first @ (Held::Nothing | Held::One(_) | Held::Two(..)) = self.load(one)? {
                    let second = self.load(other)?;
                    self.store(one, second, of)?;
                    self.store(other, first, of)?;
                } else {
                    let (kept, size) = (self.room(of)?, self.p.layout(of)?.size);
                    self.copy(kept, one, size, none);
                    self.copy(one, other, size, none);
                    self.copy(other, kept, size, none);
                }
                Held::Nothing
            }
            "compare_bytes" => Held::One(self.compare_bytes(arg(0)?, arg(1)?, arg(2)?, 1)),
            "raw_eq" => {
                let of = self.type_arg(inst, 0)?;
                let layout = self.p.layout(of)?;
                let (one, other) = (self.found(arg(0)?, of)?, self.found(arg(1)?, of)?);
                Held::One(match Scalar::int(layout.size) {
                    _ if layout.size == 0 => self.b.number(Type::BOOL, 1),
                    Some(int) => {
                        let part = Part { ty: Type::scalar(int), signed: false, valid: None, partial: false };
                        let one = self.load_as(one, 0, part, none);
                        let other = self.load_as(other, 0, part, none);
                        self.b.two(Op::Eq, none, Type::BOOL, one, other)
                    }
                    None => {
                        let size = self.word(layout.size);
                        let order = self.compare_bytes(arg(0)?, arg(1)?, size, layout.align);
                        let zero = self.b.number(Type::I32, 0);
                        self.b.two(Op::Eq, none, Type::BOOL, order, zero)
                    }
                })
            }
            "catch_unwind" => {
                let (run, data, caught) = (arg(0)?, arg(1)?, arg(2)?);
                Held::One(if self.p.unwinds() {
                    self.b.push(Op::Catch, none, Type::BOOL, [run.0, data.0, caught.0, 0])
                } else {
                    // There is nothing to catch, so this is a call like any other.
                    let signature = self.b.signature(&SignatureData {
                        convention: Convention::Rust,
                        variadic: None,
                        result: (Type::NOTHING, Pass::Plain),
                        params: vec![(Type::ADDRESS, Pass::Plain)],
                    });
                    let list = self.b.list(&[data]);
                    let words = [run.0, list.0, signature.0, NONE];
                    self.b.push(Op::CallAddress, Flags::NEVER, Type::NOTHING, words);
                    self.b.number(Type::BOOL, 0)
                })
            }
            "prefetch_read_data" => self.prefetch(inst, arg(0)?, 0)?,
            "prefetch_write_data" => self.prefetch(inst, arg(0)?, 1)?,
            "prefetch_read_instruction" | "prefetch_write_instruction" => self.prefetch(inst, arg(0)?, 2)?,
            _ => return Ok(None),
        };
        Ok(Some(Done::Value(held)))
    }

    fn prefetch(&mut self, inst: InstId, address: Value, what: u32) -> Result<Held> {
        let near = self.const_arg(inst, 0)?;
        if near > 3 {
            return Err(OTHER);
        }
        self.b.push(Op::Prefetch, Flags::NONE, Type::NOTHING, [address.0, what, near as u32, 0]);
        Ok(Held::Nothing)
    }

    fn compare_bytes(&mut self, a: Value, b: Value, size: Value, align: u64) -> Value {
        self.b.push(Op::CompareBytes, Flags::align(align), Type::I32, [a.0, b.0, size.0, 0])
    }

    /// One of two values.
    fn choose(&mut self, cond: Value, yes: Held, no: Held) -> Result<Held> {
        let mut select = |yes: Value, no: Value| {
            let ty = self.b.body().inst(yes).ty;
            self.b.push(Op::Select, Flags::NONE, ty, [cond.0, yes.0, no.0, 0])
        };
        Ok(match (yes, no) {
            (Held::Nothing, Held::Nothing) => Held::Nothing,
            (Held::One(yes), Held::One(no)) => Held::One(select(yes, no)),
            (Held::Two(a, b), Held::Two(c, d)) => {
                let first = select(a, c);
                Held::Two(first, select(b, d))
            }
            (Held::At(one), Held::At(other)) => {
                let (yes, no) = (self.address(one), self.address(other));
                let there = self.b.push(Op::Select, Flags::NONE, Type::ADDRESS, [cond.0, yes.0, no.0, 0]);
                let (align, fixed) = (one.align.min(other.align), one.fixed && other.fixed);
                Held::At(Spot { base: Base::Address(there), offset: 0, meta: None, align, fixed, ty: one.ty })
            }
            _ => return Err(OTHER),
        })
    }

    /// Calls a function of the C library.
    fn library(&mut self, row: u32, args: &[Argument]) -> Result<Value> {
        let mut values = [Value(0); 2];
        let values = values.get_mut(..args.len()).ok_or(OTHER)?;
        for (n, value) in values.iter_mut().enumerate() {
            *value = one(args, n)?;
        }
        let ty = values.first().map(|value| self.ty(*value)).ok_or(OTHER)?;
        let double = match ty {
            Type::F32 => 0,
            Type::F64 => 1,
            _ => return Err(missing("a function of the C library for floats of 16 or 128 bits")),
        };
        let signature = self.b.signature(&SignatureData {
            convention: Convention::C,
            variadic: None,
            result: (ty, Pass::Plain),
            params: values.iter().map(|value| (self.b.body().inst(*value).ty, Pass::Plain)).collect(),
        });
        let list = self.b.list(values);
        let link = self.b.link(Target::Library(2 * row + double).number());
        Ok(self.b.push(Op::Call, Flags::NEVER, ty, [link.0, list.0, signature.0, NONE]))
    }

    fn atomic(&mut self, name: &str, inst: InstId, args: &[Argument], to: TyId) -> Result<Done> {
        if let "fence" | "singlethreadfence" = name {
            let other = if name == "fence" { Flags::NONE } else { Flags::ONE_THREAD };
            self.b.push(Op::Fence, self.order(inst, 0)? | other, Type::NOTHING, [0; 4]);
            return Ok(Done::Value(Held::Nothing));
        }
        let address = one(args, 0)?;
        let ty = self.register(self.type_arg(inst, 0)?)?.ty;
        let order = self.order(inst, 0)?;
        let (op, sign) = match name {
            "load" | "store" => {
                if self.const_arg(inst, 1)? != 0 {
                    return Err(missing("a volatile atomic access"));
                }
                if name == "load" {
                    let value = self.b.push(Op::AtomicLoad, order, ty, [address.0, 0, 0, 0]);
                    return Ok(Done::Value(Held::One(value)));
                }
                let value = self.one_as(args, 1, ty)?;
                self.b.push(Op::AtomicStore, order, Type::NOTHING, [address.0, value.0, 0, 0]);
                return Ok(Done::Value(Held::Nothing));
            }
            "cxchg" | "cxchgweak" => {
                let (old, new) = (self.one_as(args, 1, ty)?, self.one_as(args, 2, ty)?);
                let weak = if name == "cxchg" { Flags::NONE } else { Flags::WEAK };
                let flags = order | Flags(self.order(inst, 1)?.0 << 3) | weak;
                let both = Type::tuple(&[ty.as_scalar().ok_or(OTHER)?, Scalar::Bool]);
                let both = self.b.push(Op::AtomicCompareSwap, flags, both, [address.0, old.0, new.0, 0]);
                let (value, done) = self.parts(both);
                return self.pair(to, value, done).map(Done::Value);
            }
            "xchg" => (Op::AtomicSwap, Flags::NONE),
            "xadd" => (Op::AtomicAdd, Flags::NONE),
            "xsub" => (Op::AtomicSub, Flags::NONE),
            "and" => (Op::AtomicAnd, Flags::NONE),
            "nand" => (Op::AtomicNand, Flags::NONE),
            "or" => (Op::AtomicOr, Flags::NONE),
            "xor" => (Op::AtomicXor, Flags::NONE),
            "max" => (Op::AtomicMax, Flags::SIGNED),
            "min" => (Op::AtomicMin, Flags::SIGNED),
            "umax" => (Op::AtomicMax, Flags::NONE),
            "umin" => (Op::AtomicMin, Flags::NONE),
            _ => return Err(unknown(&format!("atomic_{name}"))),
        };
        let value = self.one_as(args, 1, ty)?;
        Ok(Done::Value(Held::One(self.b.push(op, order | sign, ty, [address.0, value.0, 0, 0]))))
    }

    /// An argument that is a single value, as another type of the same size.
    fn one_as(&mut self, args: &[Argument], n: usize, ty: Type) -> Result<Value> {
        self.convert(one(args, n)?, ty).ok_or(OTHER)
    }

    /// Whether a type allows memory that is full of this byte, as far as `rustc` looks. Ported from
    /// `check_validity_requirement_lax`.
    fn is_valid(&self, ty: TyId, byte: u8) -> Result<bool> {
        let layout = self.p.layout(ty)?;
        let register = match layout.repr {
            x::AbiRepr::Scalar { value } => allows(value, byte)?,
            x::AbiRepr::Pair { a, b, .. } => allows(a, byte)? && allows(b, byte)?,
            x::AbiRepr::Vector { of, .. } | x::AbiRepr::ScalableVector { of, .. } => allows(of, byte)?,
            x::AbiRepr::Memory => true,
        };
        if layout.uninhabited || !register {
            return Ok(false);
        }
        let to = match self.p.ty(ty) {
            x::Type::Ref { to, .. } => Some(*to),
            _ => self.p.boxed(ty),
        };
        if let Some(to) = to {
            let to = self.p.layout(to)?;
            if to.align > 1 || to.size > 0 {
                return Ok(false);
            }
        }
        if let x::Shape::Struct { fields } = &layout.shape {
            for field in fields {
                if !self.is_valid(field.ty, byte)? {
                    return Ok(false);
                }
            }
        }
        Ok(!matches!(layout.variants, x::Variants::None))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bytes_that_a_scalar_allows() {
        let of = |bytes, start, end| x::Scalar {
            kind: x::ScalarKind::Int { bytes, signed: false },
            valid: Some(x::Range { start, end }),
        };
        assert_eq!(allows(of(1, 0, 1), 0), Ok(true));
        assert_eq!(allows(of(4, 1, u32::MAX.into()), 0), Ok(false));
        assert_eq!(allows(of(4, 1, u32::MAX.into()), 1), Ok(true));
        // `char` ends below 0x01010101.
        assert_eq!(allows(of(4, 0, 0x10ffff), 1), Ok(false));
        // A range that goes on from zero.
        assert_eq!(allows(of(1, 0xff, 0), 0), Ok(true));
        assert_eq!(allows(of(1, 0xff, 0), 1), Ok(false));
        assert_eq!(allows(x::Scalar { valid: None, ..of(16, 0, 0) }, 1), Ok(true));
    }

    #[test]
    fn rows_of_the_library() {
        let names = ["cos", "exp", "exp2", "log", "log10", "log2", "powf", "powi", "scalbn", "sin"];
        assert_eq!(names.len(), super::super::LIBRARY.len());
        for (name, row) in names.into_iter().zip(super::super::LIBRARY) {
            assert_eq!(library(name).map(|n| super::super::LIBRARY[n as usize]), Some(row));
            let same = if name == "powi" { "powi" } else { name.trim_end_matches('f') };
            assert!(row[1].contains(same), "{name} is not {row:?}");
        }
    }
}
