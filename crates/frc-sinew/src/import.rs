//! Makes bodies out of what `rustc` hands to its own back end, as Igor exports it.
//!
//! One body for each instance, in the state [`Concrete`](crate::State::Concrete). A local that is assigned once and
//! whose address nobody takes becomes a value, all others get memory in the frame.
//!
//! What a construct means follows the part of `rustc` that makes instructions for LLVM from the same bodies, at
//! 6f5af70d5 (MIT or Apache-2.0):
//! - `compiler/rustc_codegen_llvm/src/intrinsic.rs`
//! - `compiler/rustc_codegen_ssa/src/mir/analyze.rs`
//! - `compiler/rustc_codegen_ssa/src/mir/block.rs`
//! - `compiler/rustc_codegen_ssa/src/mir/intrinsic.rs`
//! - `compiler/rustc_codegen_ssa/src/mir/mod.rs`
//! - `compiler/rustc_codegen_ssa/src/mir/operand.rs`
//! - `compiler/rustc_codegen_ssa/src/mir/place.rs`
//! - `compiler/rustc_codegen_ssa/src/mir/rvalue.rs`
//! - `compiler/rustc_codegen_ssa/src/mir/statement.rs`
//! - `compiler/rustc_codegen_ssa/src/size_of_val.rs`
//! - `compiler/rustc_const_eval/src/util/check_validity_requirement.rs`
//! - `compiler/rustc_mir_transform/src/remove_noop_landing_pads.rs`
//!
//! Nothing is skipped in silence: a construct without a meaning here stops the import of its instance, and [`Missing`]
//! says which one it is. The one exception costs no program its meaning: variables for debuggers are not imported yet.

mod assembly;
mod calls;
mod flow;
mod function;
mod intrinsics;
mod llvm;
mod locals;
mod program;
mod symbols;
mod vectors;

use std::borrow::Cow;
use std::fmt;

use frc_export as x;
use frc_export::{AbiId, AllocId, DefId, InstId, SpanId, TyId};

use crate::assembly::Assembly;
use crate::body::{Body, Edge, NONE, Range, Signature, SignatureData, Value};
use crate::types::Type;
use calls::Argument;
use flow::Flow;
use function::{Held, Home};
use locals::Kind;
pub use program::Program;
pub use symbols::{Owner, Symbols};

/// Something that the importer does not know, by its name.
#[derive(Clone, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub struct Missing(pub Cow<'static, str>);

impl fmt::Display for Missing {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for Missing {}

type Result<T = ()> = std::result::Result<T, Missing>;

const fn missing(what: &'static str) -> Missing {
    Missing(Cow::Borrowed(what))
}

/// What a number in [`Body::links`] of an imported body stands for.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Target {
    Instance(InstId),
    /// Constant memory.
    Memory(AllocId),
    Static(DefId),
    /// A `core::panic::Location` that says where this is.
    Place(SpanId),
    /// A function of the C library: twice its row in [`LIBRARY`], and one more for `f64`.
    Library(u32),
    /// One of [`Import::assembly`]. Only the operation of that name leads there.
    Assembly(u32),
}

/// The functions of the C library that intrinsics stand for, each for `f32` and for `f64`.
pub const LIBRARY: [[&str; 2]; 10] = [
    ["cosf", "cos"],
    ["expf", "exp"],
    ["exp2f", "exp2"],
    ["logf", "log"],
    ["log10f", "log10"],
    ["log2f", "log2"],
    ["powf", "pow"],
    ["__powisf2", "__powidf2"],
    ["scalbnf", "scalbn"],
    ["sinf", "sin"],
];

impl Target {
    pub fn number(self) -> u32 {
        let (kind, id) = match self {
            Target::Instance(InstId(id)) => (0, id),
            Target::Memory(AllocId(id)) => (1, id),
            Target::Static(DefId(id)) => (2, id),
            Target::Place(SpanId(id)) => (3, id),
            Target::Library(id) => (4, id),
            Target::Assembly(id) => (5, id),
        };
        assert!(id < 1 << 29, "more than half a billion of one thing in a crate");
        id << 3 | kind
    }

    /// The opposite of [`Target::number`]. Nothing for a number that it never returns.
    pub fn of(number: u32) -> Option<Target> {
        let id = number >> 3;
        Some(match number & 7 {
            0 => Target::Instance(InstId(id)),
            1 => Target::Memory(AllocId(id)),
            2 => Target::Static(DefId(id)),
            3 => Target::Place(SpanId(id)),
            4 => Target::Library(id),
            5 => Target::Assembly(id),
            _ => return None,
        })
    }
}

/// An imported body, and what its numbers mean that lead out of it.
#[derive(Clone, PartialEq, Eq, Default, Debug)]
pub struct Import {
    /// Its links are numbers of [`Target`]s.
    pub body: Body,
    /// [`Inst::at`](crate::Inst::at) counts these from 1. The scope tells which inlined function the code belongs to. The
    /// first one is the function itself.
    pub places: Vec<(SpanId, x::Scope)>,
    /// What to call if something unwinds that [aborts](crate::ops::Flags::ABORTS) then. It gets no arguments.
    pub abort: Option<InstId>,
    pub assembly: Vec<Assembly>,
}

/// Imports one body after the other, and keeps the memory that this needs.
pub struct Importer<'p, 'a> {
    program: &'p Program<'a>,
    scratch: Scratch,
}

/// Vectors that the import of every body fills anew.
#[derive(Default)]
struct Scratch {
    flow: Flow,
    kinds: Vec<Kind>,
    homes: Vec<Home>,
    /// The new block for each old one, or [`NONE`].
    blocks: Vec<u32>,
    /// For each slot the block that last asked for its address, and the address.
    slots: Vec<(u32, Value)>,
    /// Ranges that the body has already.
    ranges: Vec<((u128, u128), Range)>,
    /// Signatures that it has already, and the types of their results.
    signatures: Vec<(AbiId, Signature, Type)>,

    // What a single construct needs.
    described: Option<SignatureData>,
    args: Vec<Argument>,
    values: Vec<Value>,
    parts: Vec<(u64, Held, TyId)>,
    cases: Vec<(u128, Edge)>,
    numbers: Vec<u32>,
}

impl Scratch {
    /// Makes room for a body with so many blocks, whose locals are of the kinds that were found.
    fn start(&mut self, blocks: usize) {
        self.blocks.clear();
        self.blocks.resize(blocks, NONE);
        self.homes.clear();
        self.homes.extend(self.kinds.iter().map(|kind| match kind {
            Kind::Empty => Home::Value(Held::Nothing),
            Kind::Memory | Kind::Unused | Kind::Value(_) => Home::Pending,
        }));
        self.slots.clear();
        self.ranges.clear();
        self.signatures.clear();
    }
}

impl<'p, 'a> Importer<'p, 'a> {
    pub fn new(program: &'p Program<'a>) -> Importer<'p, 'a> {
        Importer { program, scratch: Scratch::default() }
    }

    /// Makes the body of an instance. It takes the memory of an old one.
    pub fn import(&mut self, inst: InstId, old: Import) -> Result<Import> {
        let instance = self.program.instance(inst);
        let filled = instance.filled.as_ref().ok_or(missing("a function of another crate"))?;
        let source = Source { p: self.program, instance, filled, body: &self.program.body(filled.body)? };
        self.scratch.flow.find(&source);
        locals::find(&source, &self.scratch.flow, &mut self.scratch.kinds)?;
        function::import(source, &mut self.scratch, old)
    }
}

/// The instance that is imported.
struct Source<'f, 'a> {
    p: &'f Program<'a>,
    instance: &'f x::Instance,
    filled: &'f x::Filled,
    body: &'f x::Body,
}

impl Clone for Source<'_, '_> {
    fn clone(&self) -> Self {
        *self
    }
}

impl Copy for Source<'_, '_> {}

impl<'f> Source<'f, '_> {
    fn slot_ty(&self, slot: x::TySlot) -> TyId {
        self.filled.types[slot.index()]
    }

    fn local_ty(&self, local: x::Local) -> TyId {
        self.slot_ty(self.body.locals[local.index()].ty)
    }

    fn link(&self, slot: x::LinkSlot) -> &'f x::Link {
        &self.filled.links[slot.index()]
    }

    fn constant(&self, slot: x::ConstSlot) -> &'f x::Const {
        self.p.constant(self.filled.consts[slot.index()])
    }

    /// How the function itself is called.
    fn abi(&self) -> Result<&'f x::Abi> {
        self.instance.abi.map(|abi| self.p.abi(abi)).ok_or(missing("a function without a calling convention"))
    }

    fn check(&self, which: x::RuntimeCheck) -> bool {
        let meta = &self.p.meta;
        match which {
            x::RuntimeCheck::UndefinedBehaviour => meta.debug_assertions,
            x::RuntimeCheck::Overflow => meta.overflow_checks,
            x::RuntimeCheck::Contracts => false,
        }
    }

    /// The number of an operand that does not depend on what the program does.
    fn known(&self, operand: &x::Operand) -> Option<u128> {
        match operand {
            x::Operand::Const { value } => match self.constant(*value).value {
                x::ConstValue::Bits { bits, .. } => Some(bits),
                _ => None,
            },
            x::Operand::Check { which } => Some(self.check(*which).into()),
            _ => None,
        }
    }

    /// The one way that a switch goes, if a constant decides it.
    fn chosen(&self, on: &x::Operand, values: &[u128], targets: &[x::Block]) -> Option<x::Block> {
        let value = self.known(on)?;
        Some(targets[values.iter().position(|one| *one == value).unwrap_or(values.len())])
    }

    /// Whether it is certain that an assertion holds, or nobody wants to know.
    fn passes(&self, cond: &x::Operand, expected: bool, why: &x::Assertion) -> bool {
        let optional = match why {
            x::Assertion::NegOverflow { .. } => true,
            x::Assertion::Overflow { op, .. } => {
                matches!(op, x::Binary::Add | x::Binary::Sub | x::Binary::Mul | x::Binary::Shl | x::Binary::Shr)
            }
            _ => false,
        };
        optional && !self.p.meta.overflow_checks || self.known(cond) == Some(expected.into())
    }

    fn local(&self, place: &x::Place) -> Option<x::Local> {
        place.projection.is_empty().then_some(place.local)
    }

    /// The type of a part of a place.
    fn step(&self, ty: TyId, step: &x::Projection) -> Result<TyId> {
        Ok(match step {
            x::Projection::Deref => self.p.pointee(ty)?,
            x::Projection::Field { ty, .. }
            | x::Projection::Subslice { ty, .. }
            | x::Projection::OpaqueCast { ty }
            | x::Projection::UnwrapBinder { ty } => self.slot_ty(*ty),
            x::Projection::Index { .. } | x::Projection::ConstantIndex { .. } => self.p.elements(ty)?.0,
            x::Projection::Downcast { .. } => ty,
            x::Projection::PhantomDeref | x::Projection::MaybeDangling | x::Projection::View { .. } => {
                return Err(missing("a projection that no final body has"));
            }
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn numbers_of_targets_lead_back() {
        for target in [
            Target::Instance(InstId(0)),
            Target::Memory(AllocId(7)),
            Target::Static(DefId((1 << 29) - 1)),
            Target::Place(SpanId(12_345)),
            Target::Library(9),
            Target::Assembly(2),
        ] {
            assert_eq!(Target::of(target.number()), Some(target));
        }
        assert_eq!(Target::of(6), None);
    }
}
