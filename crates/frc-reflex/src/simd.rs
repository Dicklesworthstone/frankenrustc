//! The vector intrinsics, one lane after the other. Vectors stay in memory, so this works for every size on every target.
//!
//! This is slow code. It keeps functions that use vectors in this crate's hands until the encoders have the packed
//! instructions.

use frc_export::*;

use crate::lower::{At, Metadata, Source, Walk};
use crate::machine::{Cond, FloatOp, Machine, Mem, Op, Result, Skip};
use crate::program::{Prim, PrimKind};

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Lanes {
    Compare(Cond),
    Two(Op),
    Saturating { add: bool },
    One(One),
    Reduce(Reduce),
    Bitmask,
    Cast,
    Extract,
    Insert,
    Select,
    Shuffle,
    Splat,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum One {
    Neg,
    Abs,
    Ones,
    Leading,
    Trailing,
    SwapBytes,
    ReverseBits,
    Root,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Reduce {
    All,
    Any,
    Max,
    Min,
    Op(Op),
}

impl Lanes {
    pub fn named(name: &str) -> Option<Lanes> {
        Some(match name.strip_prefix("simd_")? {
            "eq" => Lanes::Compare(Cond::Eq),
            "ne" => Lanes::Compare(Cond::Ne),
            "lt" => Lanes::Compare(Cond::Lt),
            "le" => Lanes::Compare(Cond::Le),
            "gt" => Lanes::Compare(Cond::Gt),
            "ge" => Lanes::Compare(Cond::Ge),
            "add" => Lanes::Two(Op::Add),
            "sub" => Lanes::Two(Op::Sub),
            "mul" => Lanes::Two(Op::Mul),
            "div" => Lanes::Two(Op::Div),
            "rem" => Lanes::Two(Op::Rem),
            "and" => Lanes::Two(Op::And),
            "or" => Lanes::Two(Op::Or),
            "xor" => Lanes::Two(Op::Xor),
            "shl" => Lanes::Two(Op::Shl),
            "shr" => Lanes::Two(Op::Shr),
            "saturating_add" => Lanes::Saturating { add: true },
            "saturating_sub" => Lanes::Saturating { add: false },
            "neg" => Lanes::One(One::Neg),
            "fabs" => Lanes::One(One::Abs),
            "ctpop" => Lanes::One(One::Ones),
            "ctlz" => Lanes::One(One::Leading),
            "cttz" => Lanes::One(One::Trailing),
            "bswap" => Lanes::One(One::SwapBytes),
            "bitreverse" => Lanes::One(One::ReverseBits),
            "fsqrt" => Lanes::One(One::Root),
            "reduce_all" => Lanes::Reduce(Reduce::All),
            "reduce_any" => Lanes::Reduce(Reduce::Any),
            "reduce_max" => Lanes::Reduce(Reduce::Max),
            "reduce_min" => Lanes::Reduce(Reduce::Min),
            "reduce_and" => Lanes::Reduce(Reduce::Op(Op::And)),
            "reduce_or" => Lanes::Reduce(Reduce::Op(Op::Or)),
            "reduce_xor" => Lanes::Reduce(Reduce::Op(Op::Xor)),
            "bitmask" => Lanes::Bitmask,
            "cast" | "as" => Lanes::Cast,
            "extract" | "extract_dyn" => Lanes::Extract,
            "insert" | "insert_dyn" => Lanes::Insert,
            "select" => Lanes::Select,
            "shuffle" => Lanes::Shuffle,
            "splat" => Lanes::Splat,
            _ => return None,
        })
    }
}

/// A vector in memory.
#[derive(Clone, Copy)]
struct Vector<R> {
    mem: Mem<R>,
    lane: Prim,
    lanes: u64,
    size: u64,
}

impl<R: Copy> Vector<R> {
    fn lane(&self, index: u64) -> Result<Mem<R>> {
        self.mem.plus((index * u64::from(self.lane.bytes)) as i64)
    }
}

impl<'p, M: Machine> Walk<'_, 'p, M> {
    fn vector(&self, at: At<M::Reg>) -> Result<Vector<M::Reg>> {
        let layout = self.layout(at.ty)?;
        let AbiRepr::Vector { of, lanes } = layout.repr else { return Err(Skip("an unusual vector")) };
        let lane = Prim::of(of.kind);
        if lane.bytes > 8 || lane.float() && lane.bytes < 4 {
            return Err(Skip("a vector of unusual numbers"));
        }
        Ok(Vector { mem: at.mem, lane, lanes, size: layout.size })
    }

    /// Finds an operand that is a vector. If its address needs a register, it is `through`.
    fn vector_operand(&mut self, operand: &'p Operand, through: M::Reg) -> Result<Vector<M::Reg>> {
        let (source, ty) = self.source(operand, M::FROM)?;
        let Source::At(mut mem) = source else { return Err(Skip("a vector that is a number")) };
        if mem.base != M::FRAME && mem.base != through {
            self.m.copy(through, mem.base)?;
            mem.base = through;
        }
        self.vector(At { mem, ty, metadata: Metadata::None })
    }

    fn lane_to(&mut self, vector: Vector<M::Reg>, index: u64, second: bool) -> Result {
        let (int, float) = if second { (M::B.ints[0], M::B.floats[0]) } else { (M::A.ints[0], M::A.floats[0]) };
        self.load_part(&Source::At(vector.lane(index)?), 0, vector.lane, int, float)
    }

    fn lane_from(&mut self, vector: Vector<M::Reg>, index: u64) -> Result {
        let (mem, bytes) = (vector.lane(index)?, vector.lane.bytes);
        if vector.lane.float() {
            self.m.store_float(mem, M::A.floats[0], bytes)
        } else {
            self.m.store(mem, M::A.ints[0], bytes)
        }
    }

    pub fn lanes(&mut self, op: Lanes, args: &'p [Operand], result: &'p Place) -> Result {
        let (a, b, sum) = (M::A.ints[0], M::B.ints[0], M::A.ints[1]);
        // `source` may use both registers of `FROM`, so what has to stay goes elsewhere, and the first operand is last.
        let second = M::TO[1];
        let first = M::FROM[0];
        match (op, args) {
            (Lanes::Compare(cond), [x, y]) => {
                let to = self.place(result, M::TO).and_then(|at| self.vector(at))?;
                let (y, x) = (self.vector_operand(y, second)?, self.vector_operand(x, first)?);
                for index in 0..to.lanes {
                    self.lane_to(x, index, false)?;
                    self.lane_to(y, index, true)?;
                    if x.lane.float() {
                        self.m.float_compare(cond, a, M::A.floats[0], M::B.floats[0], x.lane.bytes)?;
                    } else {
                        self.m.compare(a, b, x.lane.bytes)?;
                        self.m.set(a, if x.lane.signed() { cond } else { unsigned(cond) })?;
                    }
                    self.m.negate(a, 8)?;
                    self.m.store(to.lane(index)?, a, to.lane.bytes)?;
                }
                Ok(())
            }
            (Lanes::Two(_) | Lanes::Saturating { .. }, [x, y]) => {
                let to = self.place(result, M::TO).and_then(|at| self.vector(at))?;
                let (y, x) = (self.vector_operand(y, second)?, self.vector_operand(x, first)?);
                for index in 0..to.lanes {
                    self.lane_to(x, index, false)?;
                    self.lane_to(y, index, true)?;
                    match op {
                        Lanes::Saturating { add } => self.saturate(x.lane, add)?,
                        Lanes::Two(op) if x.lane.float() => {
                            let op = match op {
                                Op::Add => FloatOp::Add,
                                Op::Sub => FloatOp::Sub,
                                Op::Mul => FloatOp::Mul,
                                Op::Div => FloatOp::Div,
                                _ => return Err(Skip("an unusual operation on vectors of floats")),
                            };
                            self.m.float(op, M::A.floats[0], M::B.floats[0], x.lane.bytes)?;
                        }
                        Lanes::Two(op) => self.m.binary(op, a, b, x.lane.bytes, x.lane.signed())?,
                        _ => {}
                    }
                    self.lane_from(to, index)?;
                }
                Ok(())
            }
            (Lanes::One(op), [x]) => {
                let to = self.place(result, M::TO).and_then(|at| self.vector(at))?;
                let mut x = self.vector_operand(x, first)?;
                let float = x.lane.float();
                // Counting wants zeros above the value, and the sign of a float is a bit like others.
                x.lane.kind = PrimKind::Unsigned;
                let bytes = x.lane.bytes;
                for index in 0..to.lanes {
                    if op == One::Root {
                        self.m.load_float(M::A.floats[0], x.lane(index)?, bytes)?;
                        self.m.float_root(M::A.floats[0], bytes)?;
                        self.m.store_float(to.lane(index)?, M::A.floats[0], bytes)?;
                        continue;
                    }
                    self.lane_to(x, index, false)?;
                    let sign = 1 << (8 * u32::from(bytes) - 1);
                    match op {
                        One::Neg if float => self.m.binary_constant(Op::Xor, a, sign, bytes, false)?,
                        One::Neg => self.m.negate(a, bytes)?,
                        One::Abs => self.m.binary_constant(Op::And, a, sign - 1, bytes, false)?,
                        One::Ones => self.m.ones(a, bytes)?,
                        // These use the first register that the address may be in.
                        _ if x.mem.base == first => {
                            return Err(Skip("an unusual operation on vectors behind a pointer"));
                        }
                        One::Leading => self.m.leading_zeros(a, bytes)?,
                        One::Trailing => self.m.trailing_zeros(a, bytes)?,
                        One::SwapBytes => self.m.swap_bytes(a, bytes)?,
                        One::ReverseBits => self.m.reverse_bits(a, bytes)?,
                        One::Root => {}
                    }
                    self.m.store(to.lane(index)?, a, bytes)?;
                }
                Ok(())
            }
            (Lanes::Reduce(op), [x]) => {
                let x = self.vector_operand(x, first)?;
                if x.lane.float() {
                    return Err(Skip("an unusual operation on vectors of floats"));
                }
                self.lane_to(x, 0, false)?;
                for index in 1..x.lanes {
                    self.lane_to(x, index, true)?;
                    match op {
                        Reduce::All => self.m.binary(Op::And, a, b, 8, false)?,
                        Reduce::Any => self.m.binary(Op::Or, a, b, 8, false)?,
                        Reduce::Op(op) => self.m.binary(op, a, b, 8, false)?,
                        Reduce::Max | Reduce::Min => {
                            let cond = if op == Reduce::Max { Cond::Gt } else { Cond::Lt };
                            self.m.compare(a, b, x.lane.bytes)?;
                            self.m.select(a, if x.lane.signed() { cond } else { unsigned(cond) }, a, b)?;
                        }
                    }
                }
                if let Reduce::All | Reduce::Any = op {
                    self.m.binary_constant(Op::And, a, 1, 4, false)?;
                }
                self.store_int(result)
            }
            (Lanes::Bitmask, [x]) => {
                let mut x = self.vector_operand(x, first)?;
                x.lane.kind = PrimKind::Unsigned;
                if x.lanes > 64 {
                    return Err(Skip("a mask of more than 64 bits"));
                }
                self.m.constant(sum, 0)?;
                for index in (0..x.lanes).rev() {
                    self.lane_to(x, index, false)?;
                    let last = 8 * u64::from(x.lane.bytes) - 1;
                    self.m.binary_constant(Op::Shr, a, last, x.lane.bytes, false)?;
                    self.m.binary_constant(Op::Shl, sum, 1, 8, false)?;
                    self.m.binary(Op::Or, sum, a, 8, false)?;
                }
                let to = self.place(result, M::TO)?;
                let bytes = self.class(to.ty)?.size;
                if !matches!(bytes, 1 | 2 | 4 | 8) {
                    return Err(Skip("a mask of an unusual size"));
                }
                self.m.store(to.mem, sum, bytes as u8)
            }
            (Lanes::Cast, [x]) => {
                let to = self.place(result, M::TO).and_then(|at| self.vector(at))?;
                let x = self.vector_operand(x, first)?;
                let float = M::A.floats[0];
                for index in 0..to.lanes {
                    self.lane_to(x, index, false)?;
                    match (x.lane.float(), to.lane.float()) {
                        (false, false) => {}
                        (true, true) if x.lane.bytes == to.lane.bytes => {}
                        (true, true) => self.m.float_resize(float, float, to.lane.bytes)?,
                        (true, false) => {
                            self.m.float_to_int(a, float, x.lane.bytes, to.lane.bytes, to.lane.signed())?;
                        }
                        (false, true) => {
                            self.m.int_to_float(float, a, to.lane.bytes, x.lane.bytes, x.lane.signed())?;
                        }
                    }
                    self.lane_from(to, index)?;
                }
                Ok(())
            }
            (Lanes::Extract, [x, index]) => {
                let index = self.lane_index(index)?;
                let x = self.vector_operand(x, first)?;
                let to = self.place(result, M::TO)?;
                self.m.copy_memory(to.mem, x.lane(index)?, x.lane.bytes.into())
            }
            (Lanes::Insert, [x, index, value]) => {
                let index = self.lane_index(index)?;
                let to = self.place(result, M::TO).and_then(|at| self.vector(at))?;
                let x = self.vector_operand(x, first)?;
                self.m.copy_memory(to.mem, x.mem, x.size)?;
                let ty = self.operand_ty(value)?;
                self.put(At { mem: to.lane(index)?, ty, metadata: Metadata::None }, value)
            }
            (Lanes::Select, [mask, yes, no]) => {
                let to = self.place(result, M::TO).and_then(|at| self.vector(at))?;
                let no = self.vector_operand(no, M::B.ints[1])?;
                let yes = self.vector_operand(yes, second)?;
                let mask = self.vector_operand(mask, first)?;
                let lane = Prim { kind: PrimKind::Unsigned, ..to.lane };
                for index in 0..to.lanes {
                    self.lane_to(Vector { lane, ..yes }, index, false)?;
                    self.lane_to(Vector { lane, ..no }, index, true)?;
                    // The sign of a lane tells.
                    self.m.load(sum, mask.lane(index)?, mask.lane.bytes, true)?;
                    self.m.compare_constant(sum, 0, 8)?;
                    self.m.select(a, Cond::Lt, a, b)?;
                    self.m.store(to.lane(index)?, a, lane.bytes)?;
                }
                Ok(())
            }
            (Lanes::Shuffle, [x, y, indices]) => {
                let indices = self.indices(indices)?;
                let to = self.place(result, M::TO).and_then(|at| self.vector(at))?;
                let (y, x) = (self.vector_operand(y, second)?, self.vector_operand(x, first)?);
                // The result may be one of the operands.
                let room = Vector { mem: self.m.slot(to.size, 16)?, ..to };
                for (index, from) in (0..to.lanes).zip(indices) {
                    let from = u64::from(from);
                    let lane = if from < x.lanes { x.lane(from)? } else { y.lane(from - x.lanes)? };
                    self.m.load(a, lane, x.lane.bytes, false)?;
                    self.m.store(room.lane(index)?, a, x.lane.bytes)?;
                }
                self.m.copy_memory(to.mem, room.mem, to.size)
            }
            (Lanes::Splat, [value]) => {
                let at = self.place(result, M::TO)?;
                let to = self.vector(at)?;
                let ty = self.operand_ty(value)?;
                self.put(At { ty, ..at }, value)?;
                self.m.repeat(to.mem, to.lane.bytes.into(), to.size)
            }
            _ => Err(Skip("a vector intrinsic with other arguments than expected")),
        }
    }

    fn lane_index(&self, operand: &Operand) -> Result<u64> {
        self.number(operand).map(|(index, _)| index).ok_or(Skip("a lane that is not constant"))
    }

    /// The numbers of a constant vector.
    fn indices(&self, operand: &Operand) -> Result<Vec<u32>> {
        const NONE: Skip = Skip("a shuffle that is not constant");
        let Operand::Const { value } = operand else { return Err(NONE) };
        let constant = &self.p.consts[self.filled.consts[value.index()].index()];
        let ConstValue::Memory { at, offset } = constant.value else { return Err(NONE) };
        let Alloc::Memory { data, .. } = self.p.allocs[at.index()] else { return Err(NONE) };
        let bytes = self.p.export.bytes(data).map_err(|_| NONE)?;
        let bytes = bytes.get(offset as usize..).ok_or(NONE)?;
        Ok(bytes.as_chunks::<4>().0.iter().map(|four| u32::from_le_bytes(*four)).collect())
    }
}

/// The same comparison for numbers without a sign.
pub fn unsigned(cond: Cond) -> Cond {
    match cond {
        Cond::Lt => Cond::Below,
        Cond::Le => Cond::BelowEq,
        Cond::Gt => Cond::Above,
        Cond::Ge => Cond::AboveEq,
        other => other,
    }
}
