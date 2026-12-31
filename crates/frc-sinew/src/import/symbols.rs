//! Who has what in a program of several crates. They know each other's functions and statics by their symbols, as for a
//! linker.

use std::collections::HashMap;

use frc_export as x;
use frc_export::{DefId, Fault, InstId, StrId};

use super::Program;

/// The functions and statics that the crates of a program have. A crate goes by its place in the list.
#[derive(Default)]
pub struct Symbols<'a> {
    code: HashMap<&'a str, (u32, InstId)>,
    memory: HashMap<&'a str, (u32, DefId)>,
    /// What `rustc` adds to a program: symbols that stand for another one, or for a function that does nothing.
    shims: HashMap<&'a str, Option<&'a str>>,
}

/// Where a symbol leads.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Owner<'a> {
    /// To an instance with a body.
    Code(u32, InstId),
    /// To a static with its memory.
    Memory(u32, DefId),
    /// To a function that only calls this one, or does nothing.
    Shim(Option<&'a str>),
    /// To something that only the system has, if anybody.
    Outside,
}

impl<'a> Symbols<'a> {
    /// If several crates have the same function, the first one counts. They got it from the same source.
    pub fn new<'p>(programs: impl IntoIterator<Item = &'p Program<'a>>) -> Result<Self, Fault>
    where
        'a: 'p,
    {
        let mut all = Symbols::default();
        for (at, program) in (0..).zip(programs) {
            for inst in program.here() {
                if let Some(symbol) = program.instance(inst).symbol {
                    all.code.entry(program.symbol(symbol)).or_insert((at, inst));
                }
            }
            for one in program.export().table::<x::Static>().iter() {
                let one = one?;
                if one.memory.is_some() {
                    all.memory.entry(program.symbol(one.symbol)).or_insert((at, one.def));
                }
            }
            for shim in &program.meta().shims {
                all.shims.insert(program.symbol(shim.symbol), shim.to.map(|to| program.symbol(to)));
            }
        }
        Ok(all)
    }

    pub fn find(&self, name: &str) -> Owner<'a> {
        if let Some(&to) = self.shims.get(name) {
            return Owner::Shim(to);
        }
        if let Some(&(program, inst)) = self.code.get(name) {
            return Owner::Code(program, inst);
        }
        self.memory.get(name).map_or(Owner::Outside, |&(program, def)| Owner::Memory(program, def))
    }
}

impl<'a> Program<'a> {
    /// The name of a function or a static for the linker. A mark at the start only tells LLVM that the name is complete.
    pub fn symbol(&self, id: StrId) -> &'a str {
        let name = self.str(id);
        name.strip_prefix('\u{1}').unwrap_or(name)
    }
}
