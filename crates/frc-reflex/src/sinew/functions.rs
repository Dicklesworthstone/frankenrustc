//! The functions of a crate on their way through Sinew: each body is imported from the export, verified, and becomes code.

use std::borrow::Cow;

use frc_export::{Alloc, InstId, Scope};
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
    importer: Importer<'s, 'p>,
    generator: Generator,
    import: Import,
    /// Where the code of the last function comes from.
    pub rows: Vec<Row>,
}

/// The export has other numbers for the same things.
struct ToExport<'f> {
    p: &'f Program<'f>,
    body: &'f Body,
    abort: Option<InstId>,
}

impl Links for ToExport<'_> {
    fn link(&self, link: Link) -> (Symbol, Distance) {
        let near = |is_here| if is_here { Distance::Here } else { Distance::Elsewhere };
        let is_here = |inst: InstId| self.p.instances[inst.index()].here;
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

    fn abort(&self) -> Option<Symbol> {
        self.abort.map(Symbol::Function)
    }
}

impl ToExport<'_> {
    fn link_static(&self, def: frc_export::DefId) -> (Symbol, Distance) {
        let is_here = self.p.statics.get(&def).is_some_and(|one| one.memory.is_some());
        (Symbol::Static(def), if is_here { Distance::Here } else { Distance::Elsewhere })
    }
}

impl<'s, 'p> Functions<'s, 'p> {
    /// `source` is the same crate, as the importer sees it.
    pub fn new(p: &'p Program<'p>, source: &'s Source<'p>) -> Self {
        let (importer, generator, import) = (Importer::new(source), Generator::default(), Import::default());
        Functions { p, importer, generator, import, rows: Vec::new() }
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
        if attributes.align.is_some_and(|align| align > 16) {
            return Err("a function with an alignment of its own".into());
        }
        let old = std::mem::take(&mut self.import);
        self.import = self.importer.import(inst, old).map_err(|missing| missing.0)?;
        let body = &self.import.body;
        if let Err(flaw) = verify(body) {
            return Err(format!("a body that the verifier refuses: {flaw:?}").into());
        }
        let links = ToExport { p: self.p, body, abort: self.import.abort };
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
