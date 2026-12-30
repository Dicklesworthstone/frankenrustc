//! One crate's export, decoded, with what the importer asks for all the time in tables that a number leads into.

use std::collections::HashMap;

use frc_export as x;
use frc_export::{AbiId, AllocId, BodyId, ConstId, DefId, Export, Fault, InstId, Record, TyId};

use super::{Result, Target, missing};
use crate::types::{Scalar, Type};

/// One piece of a value that travels in a register.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Part {
    pub ty: Type,
    pub signed: bool,
    /// The first and the last possible number, if not every one is possible. They may go on from zero.
    pub valid: Option<(u128, u128)>,
    /// Whether some of its bytes may have no value.
    pub partial: bool,
}

/// How a value is held while the instructions are written that use it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Shape {
    /// It has no bytes.
    Nothing,
    One(Part),
    /// The second part begins at this offset.
    Two(Part, Part, u64),
    /// It stays in memory.
    Memory,
}

/// A crate that bodies are imported from. Threads can share it.
pub struct Program<'a> {
    export: Export<'a>,
    meta: x::Meta,
    types: Vec<x::Type>,
    layouts: Vec<Option<x::Layout>>,
    adts: HashMap<DefId, x::Adt>,
    consts: Vec<x::Const>,
    allocs: Vec<x::Alloc>,
    abis: Vec<x::Abi>,
    /// Only bodies in their final form. The others leave a gap.
    bodies: Vec<Option<x::Body>>,
    instances: Vec<x::Instance>,
    /// The names of intrinsics. Empty for all other instances.
    names: Vec<&'a str>,
    bool_: Option<TyId>,
}

fn all<T: Record>(export: &Export<'_>) -> std::result::Result<Vec<T>, Fault> {
    export.table::<T>().iter().collect()
}

impl<'a> Program<'a> {
    /// Takes an export whose references lead somewhere, which [`Export::check`] shows.
    pub fn new(export: Export<'a>) -> std::result::Result<Program<'a>, Fault> {
        let types = all::<x::Type>(&export)?;
        let mut layouts = Vec::new();
        layouts.resize_with(types.len(), || None);
        for layout in all::<x::Layout>(&export)? {
            let at = layout.ty.index();
            layouts[at] = Some(layout);
        }
        let instances = all::<x::Instance>(&export)?;
        let names = instances.iter().map(|instance| name(&export, instance)).collect::<std::result::Result<_, _>>()?;
        let bodies = all::<x::Body>(&export)?.into_iter().map(|body| (body.phase == x::Phase::Runtime).then_some(body));
        Ok(Program {
            meta: export.meta()?,
            bool_: types.iter().position(|ty| *ty == x::Type::Bool).map(|at| TyId(at as u32)),
            types,
            layouts,
            adts: all::<x::Adt>(&export)?.into_iter().map(|adt| (adt.def, adt)).collect(),
            consts: all(&export)?,
            allocs: all(&export)?,
            abis: all(&export)?,
            bodies: bodies.collect(),
            instances,
            names,
            export,
        })
    }

    pub fn export(&self) -> &Export<'a> {
        &self.export
    }

    pub fn meta(&self) -> &x::Meta {
        &self.meta
    }

    /// The instances that this crate has the code of.
    pub fn here(&self) -> impl Iterator<Item = InstId> {
        (0..).map(InstId).zip(&self.instances).filter(|(_, instance)| instance.filled.is_some()).map(|(id, _)| id)
    }

    pub fn instance(&self, id: InstId) -> &x::Instance {
        &self.instances[id.index()]
    }

    pub fn allocs(&self) -> &[x::Alloc] {
        &self.allocs
    }

    pub fn alloc(&self, id: AllocId) -> &x::Alloc {
        &self.allocs[id.index()]
    }

    /// What a pointer to this leads to. Only the number of some addresses counts: that of a type's identity, and that of
    /// memory without a single byte. There `rustc` takes the alignment, and programs can see that.
    pub fn target(&self, id: AllocId) -> std::result::Result<Target, u64> {
        match *self.alloc(id) {
            x::Alloc::Memory { data: x::Bytes { len: 0, .. }, align, .. } => Err(align),
            x::Alloc::Memory { .. } => Ok(Target::Memory(id)),
            x::Alloc::Vtable { memory, .. } => Ok(Target::Memory(memory)),
            x::Alloc::Function { inst } => Ok(Target::Instance(inst)),
            x::Alloc::Static { def } => Ok(Target::Static(def)),
            x::Alloc::TypeId { .. } => Err(0),
        }
    }

    pub(super) fn body(&self, id: BodyId) -> Result<&x::Body> {
        self.bodies[id.index()].as_ref().ok_or(missing("a body in an early form"))
    }

    pub(super) fn abi(&self, id: AbiId) -> &x::Abi {
        &self.abis[id.index()]
    }

    pub(super) fn ty(&self, id: TyId) -> &x::Type {
        &self.types[id.index()]
    }

    pub(super) fn bool_(&self) -> Result<TyId> {
        self.bool_.ok_or(missing("bool in a crate without the type"))
    }

    /// The last part of an intrinsic's path.
    pub(super) fn name(&self, id: InstId) -> &'a str {
        self.names[id.index()]
    }

    pub(super) fn str(&self, id: x::StrId) -> &'a str {
        self.export.str(id).unwrap_or("")
    }

    pub(super) fn constant(&self, id: ConstId) -> &x::Const {
        &self.consts[id.index()]
    }

    pub fn layout(&self, ty: TyId) -> Result<&x::Layout> {
        self.layouts[ty.index()].as_ref().ok_or(missing("a type without a layout"))
    }

    pub(super) fn shape(&self, ty: TyId) -> Result<Shape> {
        shape(self.layout(ty)?)
    }

    /// The alignment that no field of a `repr(packed)` struct exceeds.
    pub(super) fn pack(&self, ty: TyId) -> Option<u64> {
        match self.ty(ty) {
            x::Type::Adt { def, .. } => self.adts.get(def).and_then(|adt| adt.repr.pack),
            _ => None,
        }
    }

    /// What a reference or raw pointer points to.
    pub(super) fn pointee(&self, ty: TyId) -> Result<TyId> {
        match *self.ty(ty) {
            x::Type::Ref { to, .. } | x::Type::RawPtr { to, .. } => Ok(to),
            _ => Err(missing("a pointer of another type")),
        }
    }

    /// What a `Box` points to.
    pub(super) fn boxed(&self, ty: TyId) -> Option<TyId> {
        let x::Type::Adt { def, args } = self.ty(ty) else { return None };
        self.adts.get(def).filter(|adt| adt.flags.is_box)?;
        args.iter().find_map(|arg| if let x::Arg::Type { ty } = arg { Some(*ty) } else { None })
    }

    /// The discriminant that a variant was declared with.
    pub(super) fn declared(&self, ty: TyId, variant: u32) -> u128 {
        match self.ty(ty) {
            x::Type::Adt { def, .. } => self.adts.get(def).and_then(|adt| adt.variants.get(variant as usize)),
            _ => None,
        }
        .map_or(variant.into(), |variant| variant.discriminant)
    }

    /// Whether a panic unwinds. Otherwise it ends the program.
    pub(super) fn unwinds(&self) -> bool {
        self.meta.personality.is_some()
    }

    /// What an array or slice consists of, how far its elements are apart and how many it has.
    pub(super) fn elements(&self, ty: TyId) -> Result<(TyId, u64, u64)> {
        match self.layout(ty)?.shape {
            x::Shape::Array { stride, count, of } => Ok((of, stride, count)),
            _ => Err(missing("an element of something else than an array")),
        }
    }

    /// Where the fields of a variant lie, or of a type without variants. Nothing for a variant that no value can have.
    pub(super) fn fields(&self, ty: TyId, variant: Option<u32>) -> Result<Option<&[x::Placed]>> {
        let layout = self.layout(ty)?;
        Ok(match (&layout.variants, variant, &layout.shape) {
            (x::Variants::Many { all, .. }, Some(variant), _) => all.get(variant as usize).map(|one| &one.fields[..]),
            (x::Variants::None, Some(_), _) => None,
            (x::Variants::One { index }, Some(variant), _) if *index != variant => None,
            (_, _, x::Shape::Struct { fields }) => Some(fields),
            _ => return Err(missing("a field of something without fields")),
        })
    }

    /// Where a field begins. Code for a variant that no value can have never runs, so any offset will do.
    pub(super) fn field(&self, ty: TyId, variant: Option<u32>, index: u32) -> Result<u64> {
        if let x::Shape::Union { .. } = self.layout(ty)?.shape {
            return Ok(0);
        }
        let Some(fields) = self.fields(ty, variant)? else { return Ok(0) };
        fields.get(index as usize).map(|field| field.offset).ok_or(missing("a field that the type does not have"))
    }

    /// Whether the last field of the last field, and so on, is a trait object. Then only its vtable knows its alignment.
    pub(super) fn ends_in_object(&self, mut ty: TyId) -> bool {
        loop {
            match (self.ty(ty), &self.layouts[ty.index()]) {
                (x::Type::Dyn { .. }, _) => return true,
                (_, Some(x::Layout { sized: false, shape: x::Shape::Struct { fields }, .. })) if !fields.is_empty() => {
                    ty = fields[fields.len() - 1].ty;
                }
                _ => return false,
            }
        }
    }

    /// What stands in constant memory. The address of an object there, if one begins at this offset.
    pub(super) fn read(&self, at: AllocId, offset: u64, size: u64) -> Result<Read> {
        let x::Alloc::Memory { data, pointers, holes, .. } = self.alloc(at) else {
            return Err(missing("a constant that is no memory"));
        };
        let end = offset + size;
        let bytes = self.export.bytes(*data).ok().and_then(|bytes| bytes.get(offset as usize..end as usize));
        let bytes = bytes.ok_or(missing("a constant beyond the end of its memory"))?;
        let first = pointers.partition_point(|pointer| pointer.at + 8 <= offset);
        let pointer = pointers.get(first).filter(|pointer| pointer.at < end);
        // Holes and pointers stand in the order of their offsets.
        let hole = holes.get(holes.partition_point(|hole| hole.end <= offset)).filter(|hole| hole.start < end);
        Ok(match (pointer, hole) {
            (None, None) => Read::Number(number(bytes)),
            (None, Some(hole)) if hole.start <= offset && hole.end >= end => Read::Undefined,
            (Some(pointer), None) if pointer.at == offset && size == 8 => {
                Read::Pointer { to: pointer.to, offset: number(bytes) as u64 }
            }
            _ => Read::Mixed,
        })
    }

    /// The bytes of constant memory, if all of them have a value and none belongs to an address.
    pub(super) fn bytes(&self, at: AllocId) -> Option<&'a [u8]> {
        match self.alloc(at) {
            x::Alloc::Memory { data, pointers, holes, .. } if pointers.is_empty() && holes.is_empty() => {
                self.export.bytes(*data).ok()
            }
            _ => None,
        }
    }
}

/// What a few bytes of constant memory are.
pub(super) enum Read {
    Number(u128),
    Pointer {
        to: AllocId,
        offset: u64,
    },
    Undefined,
    /// Something of each, or only a part of an address.
    Mixed,
}

fn number(bytes: &[u8]) -> u128 {
    bytes.iter().rev().fold(0, |bits, byte| bits << 8 | u128::from(*byte))
}

fn name<'a>(export: &Export<'a>, instance: &x::Instance) -> std::result::Result<&'a str, Fault> {
    let (x::Code::Intrinsic { def } | x::Code::LlvmIntrinsic { def }) = instance.code else { return Ok("") };
    let path = export.str(export.table::<x::Def>().get(def.0)?.path)?;
    Ok(path.rsplit("::").next().unwrap_or(path))
}

pub(super) fn scalar(kind: x::ScalarKind) -> Result<Scalar> {
    let of = match kind {
        x::ScalarKind::Bool => Some(Scalar::Bool),
        x::ScalarKind::Int { bytes, .. } => Scalar::int(bytes.into()),
        x::ScalarKind::Float { bytes } => float(bytes.into()),
        x::ScalarKind::Pointer { space: 0 } => Some(Scalar::Address),
        x::ScalarKind::Pointer { .. } => return Err(missing("an address of another address space")),
    };
    of.ok_or(missing("a number of an unusual size"))
}

/// The float of this size.
pub(super) fn float(bytes: u64) -> Option<Scalar> {
    [Scalar::F16, Scalar::F32, Scalar::F64, Scalar::F128].into_iter().find(|float| float.bytes() == bytes)
}

pub(super) fn part(of: x::Scalar) -> Result<Part> {
    let scalar = scalar(of.kind)?;
    let most = u128::MAX >> (128 - 8 * scalar.bytes());
    // A bool has only two values anyway.
    let limited = |valid: &x::Range| scalar != Scalar::Bool && valid.end.wrapping_add(1) & most != valid.start;
    Ok(Part {
        ty: Type::scalar(scalar),
        signed: matches!(of.kind, x::ScalarKind::Int { signed: true, .. }),
        valid: of.valid.filter(limited).map(|valid| (valid.start, valid.end)),
        partial: of.valid.is_none(),
    })
}

pub(super) fn shape(layout: &x::Layout) -> Result<Shape> {
    if layout.size == 0 && layout.sized {
        return Ok(Shape::Nothing);
    }
    Ok(match layout.repr {
        x::AbiRepr::Memory => Shape::Memory,
        x::AbiRepr::Scalar { value } => Shape::One(part(value)?),
        x::AbiRepr::Pair { a, b, b_offset } => Shape::Two(part(a)?, part(b)?, b_offset),
        x::AbiRepr::Vector { of, lanes } => {
            let Some(count) = u32::try_from(lanes).ok().filter(|lanes| (1..1 << 16).contains(lanes)) else {
                return Err(missing("a vector of so many lanes"));
            };
            let of = part(of)?;
            Shape::One(Part {
                ty: Type::vector(of.ty.as_scalar().expect("a part has a scalar"), count),
                valid: None,
                ..of
            })
        }
        x::AbiRepr::ScalableVector { .. } => return Err(missing("a vector whose size only the processor knows")),
    })
}
