//! Intrinsics for vectors, whose names begin with `simd_`.
//!
//! What they mean follows `compiler/rustc_codegen_llvm/src/intrinsic.rs` of `rustc` at 6f5af70d5 (MIT or Apache-2.0).

use frc_export as x;
use frc_export::{InstId, TyId};

use super::calls::Argument;
use super::function::{Base, Function, Held, Into};
use super::intrinsics::{Done, counting, one, rounding, unknown};
use super::program::Part;
use super::{Missing, Result, Target, missing};
use crate::body::Value;
use crate::ops::{Flags, Op};
use crate::types::{Scalar, Type};

const OTHER: Missing = missing("a vector intrinsic with other arguments than expected");

fn comparison(name: &str) -> Option<x::Binary> {
    Some(match name {
        "eq" => x::Binary::Eq,
        "ne" => x::Binary::Ne,
        "lt" => x::Binary::Lt,
        "le" => x::Binary::Le,
        "gt" => x::Binary::Gt,
        "ge" => x::Binary::Ge,
        _ => return None,
    })
}

/// Operations on two vectors of one type that give another one.
fn two(name: &str, float: bool, sign: Flags) -> Option<(Op, Flags)> {
    let none = Flags::NONE;
    Some(match (name, float) {
        ("add", false) => (Op::Add, none),
        ("add", true) => (Op::FloatAdd, none),
        ("sub", false) => (Op::Sub, none),
        ("sub", true) => (Op::FloatSub, none),
        ("mul", false) => (Op::Mul, none),
        ("mul", true) => (Op::FloatMul, none),
        ("div", false) => (Op::Div, sign),
        ("div", true) => (Op::FloatDiv, none),
        ("rem", false) => (Op::Rem, sign),
        ("rem", true) => (Op::FloatRem, none),
        ("and", false) => (Op::And, none),
        ("or", false) => (Op::Or, none),
        ("xor", false) => (Op::Xor, none),
        // A larger distance is undefined behaviour.
        ("shl", false) => (Op::Shl, Flags::NO_WRAP),
        ("shr", false) => (Op::Shr, Flags::NO_WRAP | sign),
        ("carryless_mul", false) => (Op::MulCarryless, none),
        ("saturating_add", false) => (Op::AddLimited, sign),
        ("saturating_sub", false) => (Op::SubLimited, sign),
        ("maximum_number_nsz", true) => (Op::FloatMax, none),
        ("minimum_number_nsz", true) => (Op::FloatMin, none),
        _ => return None,
    })
}

/// Operations that put all lanes together.
fn reduction(name: &str, float: bool, sign: Flags) -> Option<(Op, Flags)> {
    let none = Flags::NONE;
    Some(match (name, float) {
        ("reduce_and", false) => (Op::ReduceAnd, none),
        ("reduce_or", false) => (Op::ReduceOr, none),
        ("reduce_xor", false) => (Op::ReduceXor, none),
        ("reduce_max", false) => (Op::ReduceMax, sign),
        ("reduce_max", true) => (Op::ReduceFloatMax, none),
        ("reduce_min", false) => (Op::ReduceMin, sign),
        ("reduce_min", true) => (Op::ReduceFloatMin, none),
        _ => return None,
    })
}

/// The bits of 1 as a float.
fn one_as(of: Scalar) -> Option<u128> {
    Some(match of {
        Scalar::F16 => 0x3c00,
        Scalar::F32 => 0x3f80_0000,
        Scalar::F64 => 0x3ff0 << 48,
        Scalar::F128 => 0x3fff << 112,
        _ => return None,
    })
}

/// The number of a lane, if the vector has it. `rustc` generates no code for a constant that names another one.
fn lane_of(vector: Type, index: u128) -> Result<u32> {
    let index = u32::try_from(index).ok().filter(|index| vector.lanes().is_some_and(|lanes| *index < lanes));
    index.ok_or(missing("a lane that the vector does not have"))
}

impl Function<'_, '_, '_> {
    /// Does what the intrinsic `simd_` and this name does.
    pub fn lanes(&mut self, name: &str, inst: InstId, args: &[Argument], into: Into) -> Result<Done> {
        let to = self.wanted_ty(into);
        let none = Flags::NONE;
        let arg = |n| one(args, n);
        let first = match args.first().map(|arg| arg.held) {
            Some(Held::One(first)) => first,
            // Only a mask of bits can be an array of bytes.
            _ if name == "select_bitmask" => return self.select_by_bits(args, to),
            _ => return Err(OTHER),
        };
        let of = self.ty(first);
        let float = of.lane().is_some_and(Scalar::is_float);
        let sign = if self.is_signed(args[0].ty)? { Flags::SIGNED } else { none };
        if let Some(op) = comparison(name) {
            let set = self.compare(op, first, arg(1)?, sign == Flags::SIGNED);
            let to = self.register(to)?.ty;
            return Ok(Done::Value(Held::One(self.resize(set, true, to))));
        }
        if let Some((op, flags)) = two(name, float, sign) {
            return Ok(Done::Value(Held::One(self.b.two(op, flags, of, first, arg(1)?))));
        }
        if let Some((op, flags)) = reduction(name, float, sign) {
            let lane = Type::scalar(of.lane().ok_or(OTHER)?);
            return Ok(Done::Value(Held::One(self.b.one(op, flags, lane, first))));
        }
        if let Some(op) = rounding(name) {
            return Ok(Done::Value(Held::One(self.b.one(op, none, of, first))));
        }
        if let Some((op, flags)) = counting(name) {
            return Ok(Done::Value(Held::One(self.b.one(op, flags, of, first))));
        }
        let value = match name {
            "neg" => self.b.one(if float { Op::FloatNeg } else { Op::Neg }, none, of, first),
            "fma" | "relaxed_fma" => {
                let op = if name == "fma" { Op::MulAdd } else { Op::MulAddRelaxed };
                self.b.push(op, none, of, [first.0, arg(1)?.0, arg(2)?.0, 0])
            }
            "funnel_shl" | "funnel_shr" => {
                let op = if name == "funnel_shl" { Op::FunnelLeft } else { Op::FunnelRight };
                self.b.push(op, none, of, [first.0, arg(1)?.0, arg(2)?.0, 0])
            }
            "cast" | "as" => self.cast_lanes(first, sign, self.register(to)?, name == "cast")?,

            "splat" => self.b.one(Op::Splat, none, self.register(to)?.ty, first),
            "extract" | "extract_dyn" => {
                let (lane, index) = (Type::scalar(of.lane().ok_or(OTHER)?), arg(1)?);
                match self.known(index) {
                    Some(index) => self.b.push(Op::Lane, none, lane, [first.0, lane_of(of, index)?, 0, 0]),
                    None => self.b.two(Op::LaneAt, none, lane, first, index),
                }
            }
            "insert" | "insert_dyn" => {
                let (index, value) = (arg(1)?, arg(2)?);
                match self.known(index) {
                    Some(index) => self.b.push(Op::SetLane, none, of, [first.0, value.0, lane_of(of, index)?, 0]),
                    None => self.b.push(Op::SetLaneAt, none, of, [first.0, value.0, index.0, 0]),
                }
            }
            "shuffle" => {
                let ty = self.register(to)?.ty;
                let mut numbers = std::mem::take(&mut self.w.numbers);
                self.indices(args.get(2).ok_or(OTHER)?.held, ty.lanes().ok_or(OTHER)?, &mut numbers)?;
                let both = 2 * of.lanes().ok_or(OTHER)?;
                if numbers.iter().any(|number| *number >= both) {
                    return Err(missing("a shuffle with a lane that neither vector has"));
                }
                let list = self.b.numbers(&numbers);
                self.w.numbers = numbers;
                // This only moves lanes, and nobody has registers for single floats of this size.
                let small = |ty: Type| if ty.lane() == Some(Scalar::F16) { ty.with_lane(Scalar::I16) } else { ty };
                let (a, b) = (self.resize(first, false, small(of)), self.resize(arg(1)?, false, small(of)));
                let lanes = self.b.push(Op::Shuffle, none, small(ty), [a.0, b.0, list.0, 0]);
                self.resize(lanes, false, ty)
            }
            "select" => {
                let (yes, no) = (arg(1)?, arg(2)?);
                let ty = self.ty(yes);
                self.b.push(Op::Select, none, ty, [first.0, yes.0, no.0, 0])
            }
            "select_bitmask" => return self.select_by_bits(args, to),
            "bitmask" => return self.bits_of_lanes(first, to).map(Done::Value),

            "reduce_all" | "reduce_any" => {
                let op = if name == "reduce_all" { Op::ReduceAnd } else { Op::ReduceOr };
                let lane = Type::scalar(of.lane().ok_or(OTHER)?);
                let all = self.b.one(op, none, lane, first);
                let zero = self.b.number(lane, 0);
                self.b.two(Op::Ne, none, Type::BOOL, all, zero)
            }
            "reduce_add_ordered" | "reduce_mul_ordered" | "reduce_add_unordered" | "reduce_mul_unordered" => {
                let (add, ordered) = (name.starts_with("reduce_add"), name.ends_with("_ordered"));
                let lane = of.lane().ok_or(OTHER)?;
                let ty = Type::scalar(lane);
                if float {
                    let (begin, flags) = if ordered {
                        (arg(1)?, none)
                    } else {
                        // What changes no number: -0 for sums, and 1 for products.
                        let sign = 1 << (8 * lane.bytes() - 1);
                        let begin = if add { sign } else { one_as(lane).ok_or(OTHER)? };
                        (self.b.number(ty, begin), Flags::ALGEBRAIC)
                    };
                    let op = if add { Op::ReduceFloatAdd } else { Op::ReduceFloatMul };
                    self.b.two(op, flags, ty, begin, first)
                } else {
                    let all = self.b.one(if add { Op::ReduceAdd } else { Op::ReduceMul }, none, ty, first);
                    if ordered { self.b.two(if add { Op::Add } else { Op::Mul }, none, ty, all, arg(1)?) } else { all }
                }
            }

            "arith_offset" => {
                let pointer = self.lane_ty(args[0].ty)?;
                let stride = self.p.layout(self.p.pointee(pointer)?)?.size;
                let stride = u32::try_from(stride).map_err(|_| OTHER)?;
                self.b.push(Op::Index, none, of, [first.0, arg(1)?.0, stride, 0])
            }
            "cast_ptr" => self.convert(first, self.register(to)?.ty).ok_or(OTHER)?,
            "expose_provenance" => self.b.one(Op::Expose, none, self.register(to)?.ty, first),
            "with_exposed_provenance" => self.b.one(Op::FromExposed, none, self.register(to)?.ty, first),

            "gather" => {
                let flags = Flags::align(of.lane().ok_or(OTHER)?.bytes());
                self.b.push(Op::Gather, flags, of, [arg(1)?.0, arg(2)?.0, first.0, 0])
            }
            "scatter" => {
                let flags = Flags::align(of.lane().ok_or(OTHER)?.bytes());
                self.b.push(Op::Scatter, flags, Type::NOTHING, [arg(1)?.0, first.0, arg(2)?.0, 0]);
                return Ok(Done::Value(Held::Nothing));
            }
            "masked_load" | "masked_store" => {
                let (address, value) = (arg(1)?, arg(2)?);
                let ty = self.ty(value);
                let align = match self.const_arg(inst, 0)? {
                    0 => 1,
                    1 => ty.lane().ok_or(OTHER)?.bytes(),
                    2 => self.p.layout(args[2].ty)?.align,
                    _ => return Err(OTHER),
                };
                let flags = Flags::align(align);
                if name == "masked_store" {
                    self.b.push(Op::StoreLanes, flags, Type::NOTHING, [address.0, value.0, first.0, 0]);
                    return Ok(Done::Value(Held::Nothing));
                }
                self.b.push(Op::LoadLanes, flags, ty, [address.0, first.0, value.0, 0])
            }
            _ => return Err(unknown(&format!("simd_{name}"))),
        };
        Ok(Done::Value(Held::One(value)))
    }

    fn cast_lanes(&mut self, value: Value, sign: Flags, to: Part, fits: bool) -> Result<Value> {
        let from = self.ty(value);
        let float = |ty: Type| ty.lane().map(Scalar::is_float).ok_or(OTHER);
        Ok(match (float(from)?, float(to.ty)?) {
            (false, false) => self.resize(value, sign == Flags::SIGNED, to.ty),
            (false, true) => self.b.one(Op::IntToFloat, sign, to.ty, value),
            (true, false) => {
                let sign = if to.signed { Flags::SIGNED } else { Flags::NONE };
                let flags = if fits { sign | Flags::NO_WRAP } else { sign };
                self.b.one(Op::FloatToInt, flags, to.ty, value)
            }
            (true, true) if from == to.ty => value,
            (true, true) if (from.lane(), to.ty.lane()) == (Some(Scalar::F16), Some(Scalar::F32)) => {
                self.widen_floats(value, to.ty)
            }
            (true, true) => self.b.one(Op::FloatToFloat, Flags::NONE, to.ty, value),
        })
    }

    /// Lanes of 16 bits as lanes of 32, which have room for every number. This needs no floats of 16 bits, for which not
    /// every processor has instructions. Exponent and fraction go to where the larger float has them, and the exponent
    /// grows by the difference of the two biases. Nothing depends on how the processor rounds or treats tiny numbers.
    fn widen_floats(&mut self, value: Value, to: Type) -> Value {
        let none = Flags::NONE;
        let (half, word) = (self.ty(value).with_lane(Scalar::I16), to.with_lane(Scalar::I32));
        let all = |this: &mut Self, ty: Type, bits: u128| {
            let one = this.b.number(Type::scalar(ty.lane().expect("a vector has lanes")), bits);
            this.b.one(Op::Splat, none, ty, one)
        };
        let bits = self.b.one(Op::Bits, none, half, value);
        let bits = self.b.one(Op::Extend, none, word, bits);
        let (without_sign, sign) = (all(self, word, 0x7FFF), all(self, word, 0x8000));
        let (thirteen, sixteen) = (all(self, word, 13), all(self, word, 16));
        let size = self.b.two(Op::And, none, word, bits, without_sign);
        let size = self.b.two(Op::Shl, none, word, size, thirteen);
        let sign = self.b.two(Op::And, none, word, bits, sign);
        let sign = self.b.two(Op::Shl, none, word, sign, sixteen);

        let bias = all(self, word, 112 << 23);
        let mut number = self.b.two(Op::Add, none, word, size, bias);
        // Infinities and what is not a number have all bits of the exponent, and the latter come out as quiet ones.
        for (above, op, more) in [(0x0F7F_FFFF, Op::Add, 112 << 23), (0x0F80_0000, Op::Or, 1 << 22)] {
            let (above, more) = (all(self, word, above), all(self, word, more));
            let is_so = self.compare(x::Binary::Gt, size, above, true);
            let more = self.b.two(Op::And, none, word, is_so, more);
            number = self.b.two(op, none, word, number, more);
        }
        // Without an exponent there is no leading one. It is added, and its value subtracted.
        let one = all(self, word, 113 << 23);
        let tiny = self.b.two(Op::Add, none, word, size, one);
        let (tiny, one) = (self.b.one(Op::Bits, none, to, tiny), self.b.one(Op::Bits, none, to, one));
        let tiny = self.b.two(Op::FloatSub, none, to, tiny, one);
        let tiny = self.b.one(Op::Bits, none, word, tiny);
        let least = all(self, word, 1 << 23);
        let is_tiny = self.compare(x::Binary::Lt, size, least, true);
        // A difference of nothing has a sign if the processor rounds down.
        let (without_top, is_other) = (all(self, word, 0x7FFF_FFFF), self.b.one(Op::Not, none, word, is_tiny));
        let is_tiny = self.b.two(Op::And, none, word, is_tiny, without_top);
        let tiny = self.b.two(Op::And, none, word, tiny, is_tiny);
        let number = self.b.two(Op::And, none, word, number, is_other);
        let number = self.b.two(Op::Or, none, word, number, tiny);
        let number = self.b.two(Op::Or, none, word, number, sign);
        self.b.one(Op::Bits, none, to, number)
    }

    /// The type of the lanes of a vector.
    fn lane_ty(&self, ty: TyId) -> Result<TyId> {
        match &self.p.layout(ty)?.shape {
            x::Shape::Struct { fields } => match &fields[..] {
                [only] => Ok(self.p.elements(only.ty)?.0),
                _ => Err(OTHER),
            },
            _ => Ok(self.p.elements(ty)?.0),
        }
    }

    /// Reads the lanes that a shuffle picks. They are always a constant.
    fn indices(&self, held: Held, count: u32, numbers: &mut Vec<u32>) -> Result {
        const CHANGES: Missing = missing("a shuffle that is not constant");
        let body = self.b.body();
        let (address, offset) = match held {
            Held::One(value) => match body.inst(value) {
                load if load.op == Op::Load && load.flags.has(Flags::FIXED) => {
                    (Value(load.words[0]), i64::from(load.words[1] as i32))
                }
                _ => return Err(CHANGES),
            },
            Held::At(spot) if spot.fixed => match spot.base {
                Base::Address(address) => (address, spot.offset),
                Base::Slot(_) => return Err(CHANGES),
            },
            _ => return Err(CHANGES),
        };
        let link = body.inst(address);
        if link.op != Op::Link {
            return Err(CHANGES);
        }
        let Some(Target::Memory(at)) = Target::of(body.links[link.words[0] as usize]) else { return Err(CHANGES) };
        let begin = usize::try_from(link.long(1) + offset).map_err(|_| CHANGES)?;
        let bytes = self.p.bytes(at).and_then(|bytes| bytes.get(begin..begin + 4 * count as usize)).ok_or(CHANGES)?;
        numbers.clear();
        numbers.extend(bytes.as_chunks().0.iter().map(|four| u32::from_le_bytes(*four)));
        Ok(())
    }

    /// The highest bit of each lane as a number, or as an array of bytes.
    fn bits_of_lanes(&mut self, value: Value, to: TyId) -> Result<Held> {
        let size = self.p.layout(to)?.size;
        let int = Scalar::int(size).map(Type::scalar).ok_or(missing("a mask of an unusual size"))?;
        let bits = self.b.one(Op::LaneBits, Flags::NONE, int, value);
        if self.register(to).is_ok() {
            return Ok(Held::One(bits));
        }
        let spot = self.room(to)?;
        self.store_as(spot, 0, bits, Flags::NONE);
        Ok(Held::At(spot))
    }

    fn select_by_bits(&mut self, args: &[Argument], to: TyId) -> Result<Done> {
        let (yes, no) = (one(args, 1)?, one(args, 2)?);
        let ty = self.register(to)?.ty;
        let mask = args[0];
        let bits = match mask.held {
            Held::One(bits) => bits,
            held => {
                let int = Scalar::int(self.p.layout(mask.ty)?.size).ok_or(missing("a mask of an unusual size"))?;
                let spot = self.spill(held, mask.ty)?;
                let part = Part { ty: Type::scalar(int), signed: false, valid: None, partial: false };
                self.load_as(spot, 0, part, Flags::NONE)
            }
        };
        let lane = ty.lane().and_then(|lane| Scalar::int(lane.bytes())).ok_or(OTHER)?;
        let lanes = self.b.one(Op::LanesOfBits, Flags::NONE, ty.with_lane(lane), bits);
        let value = self.b.push(Op::Select, Flags::NONE, ty, [lanes.0, yes.0, no.0, 0]);
        Ok(Done::Value(Held::One(value)))
    }
}
