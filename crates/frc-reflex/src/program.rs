//! One crate's export, decoded, with the answers that code generation asks for all the time in dense tables.

use std::collections::{HashMap, HashSet};

use frc_export::*;

use crate::intrinsics::Known;
use crate::machine::Distance;

/// A value that fits into one register, or into two if it has 16 bytes.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Prim {
    pub bytes: u8,
    pub kind: PrimKind,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PrimKind {
    /// Pointers, `bool` and `char` as well.
    Unsigned,
    Signed,
    Float,
    /// A vector of 16 bytes. It only travels in a register between functions.
    Vector,
}

impl Prim {
    pub const WORD: Prim = Prim { bytes: 8, kind: PrimKind::Unsigned };
    pub const BOOL: Prim = Prim { bytes: 1, kind: PrimKind::Unsigned };

    pub fn signed(self) -> bool {
        self.kind == PrimKind::Signed
    }

    /// Whether it goes into a float register.
    pub fn float(self) -> bool {
        matches!(self.kind, PrimKind::Float | PrimKind::Vector)
    }

    pub fn of(kind: ScalarKind) -> Prim {
        match kind {
            ScalarKind::Bool => Prim::BOOL,
            ScalarKind::Int { bytes, signed: true } => Prim { bytes: bytes as u8, kind: PrimKind::Signed },
            ScalarKind::Int { bytes, signed: false } => Prim { bytes: bytes as u8, kind: PrimKind::Unsigned },
            ScalarKind::Float { bytes } => Prim { bytes: bytes as u8, kind: PrimKind::Float },
            ScalarKind::Pointer { .. } => Prim::WORD,
        }
    }
}

/// How a value is held while it is worked on.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Value {
    /// It has no bytes.
    Nothing,
    One(Prim),
    /// The second part starts at this offset.
    Two(Prim, Prim, i32),
    /// It stays in memory.
    Memory,
}

/// What code generation needs to know of nearly every type.
#[derive(Clone, Copy, Debug)]
pub struct Class {
    pub size: u64,
    pub align: u64,
    pub sized: bool,
    pub uninhabited: bool,
    pub value: Value,
}

/// What a call to an instance turns into.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Callee {
    Function,
    /// Through this entry of the vtable that the first argument carries.
    Virtual(u32),
    Intrinsic(Known),
    /// An intrinsic that this crate does not know.
    Unknown,
}

/// Where debug information says that code comes from. Line and column count from 1, and 0 stands for nowhere.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Shown {
    pub file: Option<FileId>,
    pub line: u32,
    pub column: u32,
}

pub struct Program<'a> {
    pub export: Export<'a>,
    pub meta: Meta,
    pub types: Vec<Type>,
    classes: Vec<Option<Class>>,
    layouts: Vec<Option<Layout>>,
    adts: HashMap<DefId, Adt>,
    pub consts: Vec<Const>,
    pub allocs: Vec<Alloc>,
    pub abis: Vec<Abi>,
    /// Only bodies in their final form. The others leave a gap.
    bodies: Vec<Option<Body>>,
    pub instances: Vec<Instance>,
    pub callees: Vec<Callee>,
    pub statics: HashMap<DefId, Static>,
    open: Open,
    pub callers: HashMap<SpanId, Point>,
    /// These two are empty if there is no debug information to write.
    pub files: Vec<File>,
    spans: Vec<Span>,
}

/// What this crate defines and the linker or the loader may still take from somewhere else, so that its address has to come
/// from a table: a library may become a part of a shared one, and there every name that others see can be replaced. For
/// the rule, see `should_assume_dso_local` in `compiler/rustc_codegen_llvm/src/mono_item.rs`.
#[derive(Default)]
struct Open {
    functions: HashSet<InstId>,
    statics: HashSet<DefId>,
}

impl Open {
    fn new(x: &Export<'_>, is_program: bool) -> Result<Self, Fault> {
        let mut open = Open::default();
        for item in all::<Unit>(x)?.into_iter().flat_map(|unit| unit.items) {
            let is_open = match item.linkage {
                Linkage::Internal => false,
                Linkage::AvailableExternally | Linkage::ExternalWeak => true,
                _ => item.visibility == Visibility::Default && !is_program,
            };
            match item.item {
                Item::Fn { inst } if is_open => _ = open.functions.insert(inst),
                Item::Static { def } if is_open => _ = open.statics.insert(def),
                _ => {}
            }
        }
        Ok(open)
    }
}

fn is_program(x: &Export<'_>, meta: &Meta) -> bool {
    meta.crate_types.iter().all(|kind| x.str(*kind) == Ok("bin"))
}

fn all<T: Record>(x: &Export<'_>) -> Result<Vec<T>, Fault> {
    x.table::<T>().iter().collect()
}

impl<'a> Program<'a> {
    pub fn new(export: Export<'a>) -> Result<Self, Fault> {
        let types = all::<Type>(&export)?;
        let mut layouts = Vec::new();
        layouts.resize_with(types.len(), || None);
        for layout in all::<Layout>(&export)? {
            let at = layout.ty.index();
            layouts[at] = Some(layout);
        }
        let instances = all::<Instance>(&export)?;
        let callees = instances.iter().map(|instance| callee(&export, instance)).collect::<Result<_, _>>()?;
        let bodies = all::<Body>(&export)?.into_iter().map(|body| (body.phase == Phase::Runtime).then_some(body));
        let meta = export.meta()?;
        let (files, spans) = match meta.debug {
            Some(_) => (all(&export)?, all(&export)?),
            None => (Vec::new(), Vec::new()),
        };
        Ok(Program {
            open: Open::new(&export, is_program(&export, &meta))?,
            meta,
            files,
            spans,
            classes: layouts.iter().map(|layout| layout.as_ref().map(class)).collect(),
            layouts,
            adts: all::<Adt>(&export)?.into_iter().map(|adt| (adt.def, adt)).collect(),
            consts: all(&export)?,
            allocs: all(&export)?,
            abis: all(&export)?,
            bodies: bodies.collect(),
            callees,
            statics: all::<Static>(&export)?.into_iter().map(|one| (one.def, one)).collect(),
            callers: all::<Caller>(&export)?.into_iter().map(|caller| (caller.span, caller.at)).collect(),
            types,
            instances,
            export,
        })
    }

    pub fn body(&self, id: BodyId) -> Option<&Body> {
        self.bodies.get(id.index())?.as_ref()
    }

    pub fn class(&self, ty: TyId) -> Option<Class> {
        self.classes[ty.index()]
    }

    pub fn layout(&self, ty: TyId) -> Option<&Layout> {
        self.layouts[ty.index()].as_ref()
    }

    /// The alignment that no field of a `repr(packed)` struct exceeds.
    pub fn pack(&self, ty: TyId) -> Option<u64> {
        match &self.types[ty.index()] {
            Type::Adt { def, .. } => self.adts.get(def).and_then(|adt| adt.repr.pack),
            _ => None,
        }
    }

    /// What a reference or raw pointer points to.
    pub fn pointee(&self, ty: TyId) -> Option<TyId> {
        match self.types[ty.index()] {
            Type::Ref { to, .. } | Type::RawPtr { to, .. } => Some(to),
            _ => None,
        }
    }

    /// The discriminant that the only possible variant of a type has.
    pub fn only_discriminant(&self, ty: TyId, variant: u32) -> u128 {
        match &self.types[ty.index()] {
            Type::Adt { def, .. } => self.adts.get(def).and_then(|adt| adt.variants.get(variant as usize)),
            _ => None,
        }
        .map_or(0, |variant| variant.discriminant)
    }

    /// Whether a panic unwinds. Otherwise it ends the program.
    pub fn unwinds(&self) -> bool {
        self.meta.personality.is_some()
    }

    /// Whether this crate's code ends up in a program, where the thread-locals of all libraries lie at fixed distances.
    pub fn is_program(&self) -> bool {
        is_program(&self.export, &self.meta)
    }

    /// Where the code of an instance is, as seen from this crate.
    pub fn distance(&self, inst: InstId) -> Distance {
        let is_here = self.instances[inst.index()].here && !self.open.functions.contains(&inst);
        if is_here { Distance::Here } else { Distance::Elsewhere }
    }

    /// The same for the memory of a static. A thread-local one in a library needs [`Distance::Loaded`] instead.
    pub fn static_distance(&self, def: DefId) -> Distance {
        let is_defined = self.statics.get(&def).is_some_and(|one| one.memory.is_some());
        let is_here = is_defined && !self.open.statics.contains(&def);
        if is_here { Distance::Here } else { Distance::Elsewhere }
    }

    /// The name of an instance's or static's symbol.
    pub fn str(&self, id: StrId) -> &'a str {
        self.export.str(id).unwrap_or("")
    }

    /// The name of a function for the linker. A mark at the start only tells LLVM that the name is complete.
    pub fn symbol(&self, id: StrId) -> &'a str {
        let name = self.str(id);
        name.strip_prefix('\u{1}').unwrap_or(name)
    }

    /// The path of an item, starting with the crate.
    pub fn path(&self, def: DefId) -> String {
        let Ok(def) = self.export.table::<Def>().get(def.0) else { return String::new() };
        let path = self.str(def.path);
        // Paths into this crate lack its name. Methods of trait implementations have no path from the crate.
        if def.local && !path.starts_with('<') {
            format!("{}::{path}", self.str(self.meta.crate_name))
        } else {
            path.to_string()
        }
    }

    /// Where a debugger shows code with this span, if it belongs to a body with the span `within`.
    ///
    /// Ported from `walk_chain_collapsed` in `compiler/rustc_span/src/hygiene.rs` and `lookup_debug_loc` in
    /// `compiler/rustc_codegen_llvm/src/debuginfo/mod.rs` of rustc 6f5af70d5, which is available under MIT or Apache-2.0.
    pub fn shown(&self, span: SpanId, within: SpanId) -> Shown {
        let nowhere = Shown { file: None, line: 0, column: 0 };
        let span_of = |id: SpanId| self.spans.get(id.index());
        let end = span_of(within).and_then(|span| span.call_site);
        let (mut at, mut found) = (span, span);
        while let Some(&Span { call_site: Some(outer), collapsed, .. }) = span_of(at) {
            if Some(outer) == end {
                break;
            }
            if collapsed {
                found = outer;
            }
            at = outer;
        }
        let Some(&Span { file: Some(id), start, .. }) = span_of(found) else { return nowhere };
        let Some(file) = self.files.get(id.index()) else { return nowhere };
        let line = file.lines.partition_point(|line| *line <= start);
        let column = line.checked_sub(1).map_or(0, |before| start - file.lines[before] + 1);
        Shown { file: Some(id), line: line as u32, column }
    }

    /// The instances that this crate generates code for.
    pub fn here(&self) -> impl Iterator<Item = InstId> {
        (0..).map(InstId).zip(&self.instances).filter(|(_, instance)| instance.filled.is_some()).map(|(id, _)| id)
    }
}

fn callee(x: &Export<'_>, instance: &Instance) -> Result<Callee, Fault> {
    Ok(match &instance.code {
        Code::Virtual { index, .. } => Callee::Virtual(*index),
        Code::Intrinsic { def } | Code::LlvmIntrinsic { def } => {
            let path = x.str(x.table::<Def>().get(def.0)?.path)?;
            let name = path.rsplit("::").next().unwrap_or(path);
            Known::named(name).map_or(Callee::Unknown, Callee::Intrinsic)
        }
        _ => Callee::Function,
    })
}

fn class(layout: &Layout) -> Class {
    let value = match layout.repr {
        _ if layout.size == 0 => Value::Nothing,
        AbiRepr::Scalar { value } => Value::One(Prim::of(value.kind)),
        AbiRepr::Pair { a, b, b_offset } => match (Prim::of(a.kind), Prim::of(b.kind)) {
            // There are not enough registers for three words.
            (Prim { bytes: 16, .. }, _) | (_, Prim { bytes: 16, .. }) => Value::Memory,
            (a, b) => Value::Two(a, b, b_offset as i32),
        },
        AbiRepr::Memory | AbiRepr::Vector { .. } | AbiRepr::ScalableVector { .. } => Value::Memory,
    };
    let Layout { size, align, sized, uninhabited, .. } = *layout;
    Class { size, align, sized, uninhabited, value }
}
