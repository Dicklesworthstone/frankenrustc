//! The functions of a crate on their way through Sinew: each body is imported from the export, verified, and becomes code.

use std::borrow::Cow;

use frc_export::{Alloc, InstId};
use frc_sinew::assembly::Assembly;
use frc_sinew::import::{Import, Importer, LIBRARY, Target};
use frc_sinew::{Body, Link, verify};

use super::x64::assembly::{TEXT, why_not};
use super::{Code, Generator, Links};
use crate::debug::Row;
use crate::machine::{Distance, Symbol};
use crate::program::Program;

/// Why a function has no code from here.
pub type Why = Cow<'static, str>;

/// Makes one function after the other, and keeps the memory that this takes.
pub struct Functions<'p> {
    p: &'p Program<'p>,
    importer: Importer<'p, 'p>,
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
    assembly: &'f [Assembly],
}

impl Links for ToExport<'_> {
    fn link(&self, link: Link) -> (Symbol, Distance) {
        let function = |inst| (Symbol::Function(inst), self.p.distance(inst));
        let a_static = |def| (Symbol::Static(def), self.p.static_distance(def));
        let target = Target::of(self.body.links[link.index()]).expect("the importer made this number");
        match target {
            Target::Instance(inst) => function(inst),
            Target::Memory(alloc) => match self.p.allocs[alloc.index()] {
                Alloc::Vtable { memory, .. } => (Symbol::Memory(memory), Distance::Here),
                Alloc::Function { inst } => function(inst),
                Alloc::Static { def } => a_static(def),
                Alloc::Memory { .. } | Alloc::TypeId { .. } => (Symbol::Memory(alloc), Distance::Here),
            },
            Target::Static(def) => a_static(def),
            Target::Place(span) => (Symbol::Caller(span), Distance::Here),
            Target::Library(row) => (Symbol::Runtime(LIBRARY[row as usize / 2][row as usize % 2]), Distance::Elsewhere),
            Target::Assembly(_) => unreachable!("the importer never asks where a piece of assembly is"),
        }
    }

    fn assembly(&self, link: Link) -> Option<&Assembly> {
        let Some(Target::Assembly(at)) = Target::of(self.body.links[link.index()]) else { return None };
        self.assembly.get(at as usize)
    }

    fn thread_local(&self, link: Link) -> (Symbol, Distance) {
        let (symbol, distance) = self.link(link);
        (symbol, if self.p.is_program() { distance } else { Distance::Loaded })
    }

    fn abort(&self) -> Option<Symbol> {
        self.abort.map(Symbol::Function)
    }
}

impl<'p> Functions<'p> {
    pub fn new(p: &'p Program<'p>) -> Self {
        let (importer, generator, import) = (Importer::new(&p.source), Generator::default(), Import::default());
        Functions { p, importer, generator, import, rows: Vec::new() }
    }

    /// The code of a function for x86-64.
    pub fn code(&mut self, inst: InstId) -> Result<Code, Why> {
        let instance = &self.p.instances[inst.index()];
        if instance.attributes.naked {
            return Err("a naked function".into());
        }
        let old = std::mem::take(&mut self.import);
        self.import = self.importer.import(inst, old).map_err(|missing| missing.0)?;
        let body = &self.import.body;
        if let Err(flaw) = verify(body) {
            return Err(format!("a body that the verifier refuses: {flaw:?}").into());
        }
        let Import { abort, assembly, .. } = &self.import;
        let links = ToExport { p: self.p, body, abort: *abort, assembly };
        let code = self.generator.x64(body, &links).map_err(|skip| {
            let of_text = if skip == TEXT { assembly.iter().find_map(why_not) } else { None };
            of_text.map_or(Why::from(skip.0), Why::from)
        })?;

        self.rows.clear();
        self.rows.extend(code.places.iter().map(|&(at, place)| {
            // What comes from no place belongs to the function itself.
            let (span, scope) = self.import.places[place.saturating_sub(1) as usize];
            Row { at, span, scope }
        }));
        Ok(code)
    }
}
