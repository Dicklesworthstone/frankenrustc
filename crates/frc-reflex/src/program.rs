//! One crate's export, decoded, with the answers that code generation asks for all the time in dense tables.

use std::collections::{HashMap, HashSet};
use std::ops::Deref;

use frc_export::*;
use frc_sinew::import;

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
    /// The same crate, as Sinew's importer sees it. It has the tables.
    pub source: import::Program<'a>,
    classes: Vec<Option<Class>>,
    pub callees: Vec<Callee>,
    pub statics: HashMap<DefId, Static>,
    open: Open,
    pub callers: HashMap<SpanId, Point>,
    /// These two are empty if there is no debug information to write.
    pub files: Vec<File>,
    spans: Vec<Span>,
}

impl<'a> Deref for Program<'a> {
    type Target = Tables<'a>;

    fn deref(&self) -> &Tables<'a> {
        &self.source
    }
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
        for item in x.all::<Unit>()?.into_iter().flat_map(|unit| unit.items) {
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

impl<'a> Program<'a> {
    /// Takes an export that comes straight from Igor.
    pub fn new(export: Export<'a>) -> Result<Self, Fault> {
        Program::of(import::Program::new(export)?)
    }

    /// Takes an export from a file, if it keeps to every [`Rule`].
    pub fn checked(export: Export<'a>) -> Result<Self, Flaw> {
        Program::checked_by(export, |checker| checker.all().map(drop))
    }

    /// The same, for callers that have several threads for the bodies.
    pub fn checked_by(
        export: Export<'a>,
        bodies: impl FnOnce(&Checker<'_, 'a>) -> Result<(), Flaw>,
    ) -> Result<Self, Flaw> {
        Ok(Program::of(import::Program::checked_by(export, bodies)?)?)
    }

    fn of(source: import::Program<'a>) -> Result<Self, Fault> {
        let export = source.export;
        let callees = source.instances.iter().map(|instance| callee(&export, instance)).collect::<Result<_, _>>()?;
        let types = (0..source.types.len() as u32).map(TyId);
        let (files, spans) = match source.meta.debug {
            Some(_) => (export.all()?, export.all()?),
            None => (Vec::new(), Vec::new()),
        };
        Ok(Program {
            open: Open::new(&export, is_program(&export, &source.meta))?,
            files,
            spans,
            classes: types.map(|ty| Tables::layout(&source, ty).map(class)).collect(),
            callees,
            statics: export.all::<Static>()?.into_iter().map(|one| (one.def, one)).collect(),
            callers: export.all::<Caller>()?.into_iter().map(|caller| (caller.span, caller.at)).collect(),
            source,
        })
    }

    pub fn class(&self, ty: TyId) -> Option<Class> {
        self.classes[ty.index()]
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
