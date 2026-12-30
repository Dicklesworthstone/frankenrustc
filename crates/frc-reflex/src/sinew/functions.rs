//! The functions of a crate on their way through Sinew: each body is imported from the export, verified, and becomes code.

use std::borrow::Cow;
use std::collections::HashSet;

use frc_export::{Alloc, DefId, InstId, Item, Linkage, Scope, Unit, Visibility};
use frc_sinew::import::{Import, Importer, LIBRARY, Program as Source, Target};
use frc_sinew::{Body, Link, verify};

use super::{Code, Generator, Links};
use crate::debug::Row;
use crate::machine::{Distance, Symbol};
use crate::program::Program;

/// Why a function has no code from here.
pub type Why = Cow<'static, str>;

/// Makes one function after the other, and keeps the memory that this takes.
pub struct Functions<'s, 'p> {
    p: &'p Program<'p>,
    open: Open,
    importer: Importer<'s, 'p>,
    generator: Generator,
    import: Import,
    /// Where the code of the last function comes from.
    pub rows: Vec<Row>,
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
    fn new(p: &Program<'_>) -> Self {
        let mut open = Open::default();
        // Whoever writes the object reads these again, and says so if one is broken.
        for item in p.export.table::<Unit>().iter().flatten().flat_map(|unit| unit.items) {
            let is_open = match item.linkage {
                Linkage::Internal => false,
                Linkage::AvailableExternally | Linkage::ExternalWeak => true,
                _ => item.visibility == Visibility::Default && !p.is_program(),
            };
            match item.item {
                Item::Fn { inst } if is_open => _ = open.functions.insert(inst),
                Item::Static { def } if is_open => _ = open.statics.insert(def),
                _ => {}
            }
        }
        open
    }
}

/// The export has other numbers for the same things.
struct ToExport<'f> {
    p: &'f Program<'f>,
    open: &'f Open,
    body: &'f Body,
    abort: Option<InstId>,
}

impl Links for ToExport<'_> {
    fn link(&self, link: Link) -> (Symbol, Distance) {
        let near = |is_here| if is_here { Distance::Here } else { Distance::Elsewhere };
        let is_here = |inst: InstId| self.p.instances[inst.index()].here && !self.open.functions.contains(&inst);
        let target = Target::of(self.body.links[link.index()]).expect("the importer made this number");
        match target {
            Target::Instance(inst) => (Symbol::Function(inst), near(is_here(inst))),
            Target::Memory(alloc) => match self.p.allocs[alloc.index()] {
                Alloc::Vtable { memory, .. } => (Symbol::Memory(memory), Distance::Here),
                Alloc::Function { inst } => (Symbol::Function(inst), near(is_here(inst))),
                Alloc::Static { def } => self.link_static(def),
                Alloc::Memory { .. } | Alloc::TypeId { .. } => (Symbol::Memory(alloc), Distance::Here),
            },
            Target::Static(def) => self.link_static(def),
            Target::Place(span) => (Symbol::Caller(span), Distance::Here),
            Target::Library(row) => (Symbol::Runtime(LIBRARY[row as usize / 2][row as usize % 2]), Distance::Elsewhere),
        }
    }

    fn thread_local(&self, link: Link) -> (Symbol, Distance) {
        let (symbol, distance) = self.link(link);
        (symbol, if self.p.is_program() { distance } else { Distance::Loaded })
    }

    fn abort(&self) -> Option<Symbol> {
        self.abort.map(Symbol::Function)
    }
}

impl ToExport<'_> {
    fn link_static(&self, def: DefId) -> (Symbol, Distance) {
        let is_defined = self.p.statics.get(&def).is_some_and(|one| one.memory.is_some());
        let is_here = is_defined && !self.open.statics.contains(&def);
        (Symbol::Static(def), if is_here { Distance::Here } else { Distance::Elsewhere })
    }
}

impl<'s, 'p> Functions<'s, 'p> {
    /// `source` is the same crate, as the importer sees it.
    pub fn new(p: &'p Program<'p>, source: &'s Source<'p>) -> Self {
        let (importer, generator, import) = (Importer::new(source), Generator::default(), Import::default());
        Functions { p, open: Open::new(p), importer, generator, import, rows: Vec::new() }
    }

    /// The code of a function for x86-64.
    pub fn code(&mut self, inst: InstId) -> Result<Code, Why> {
        let instance = &self.p.instances[inst.index()];
        let attributes = &instance.attributes;
        if attributes.naked {
            return Err("a naked function".into());
        }
        if attributes.section.is_some() {
            return Err("a function in a section of its own".into());
        }
        let old = std::mem::take(&mut self.import);
        self.import = self.importer.import(inst, old).map_err(|missing| missing.0)?;
        let body = &self.import.body;
        if let Err(flaw) = verify(body) {
            return Err(format!("a body that the verifier refuses: {flaw:?}").into());
        }
        let links = ToExport { p: self.p, open: &self.open, body, abort: self.import.abort };
        let code = self.generator.x64(body, &links).map_err(|skip| skip.0)?;

        self.rows.clear();
        let whole = instance.filled.as_ref().and_then(|filled| self.p.body(filled.body)).map(|body| body.span);
        let whole = whole.ok_or("a function without a body")?;
        self.rows.extend(code.places.iter().map(|&(at, place)| {
            let (span, scope) = match place.checked_sub(1) {
                Some(place) => self.import.places[place as usize],
                None => (whole, Scope(0)),
            };
            Row { at, span, scope }
        }));
        Ok(code)
    }
}
