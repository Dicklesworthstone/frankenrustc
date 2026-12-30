//! Which constants are equal.
//!
//! In code from `rustc`, equal constants of a unit have the same address: `static_addr_of_impl`,
//! see `compiler/rustc_codegen_llvm/src/consts.rs`. Programs compare addresses: `Waker::will_wake` says no if they differ.

use std::collections::HashMap;

use crate::{Alloc, AllocId, DefId, Export, InstId};

/// Finds for a constant the one that stands for all with the same contents. The memory of a static is none of them: it has
/// an address of its own, whatever is in it.
pub struct Equal<'a> {
    export: &'a Export<'a>,
    allocs: &'a [Alloc],
    /// The one that stands for each, if anybody has asked.
    known: Vec<Option<AllocId>>,
    by_content: HashMap<Content<'a>, AllocId>,
}

/// What a constant consists of: bytes, alignment, ranges without a value, and what it points to at which place.
type Content<'a> = (&'a [u8], u64, Vec<(u64, u64)>, Vec<(u64, To)>);

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum To {
    Memory(AllocId),
    Function(InstId),
    Static(DefId),
}

impl<'a> Equal<'a> {
    /// For all constants of an export.
    pub fn new(export: &'a Export<'a>, allocs: &'a [Alloc]) -> Self {
        Equal { export, allocs, known: vec![None; allocs.len()], by_content: HashMap::new() }
    }

    /// The constant that stands for this one and all equal ones.
    pub fn find(&mut self, alloc: AllocId) -> AllocId {
        if let Some(known) = self.known[alloc.index()] {
            return known;
        }
        // What a constant points to comes before it. Each stands for itself until then, so this also ends for a damaged
        // export where one points to itself.
        let mut open = vec![(alloc, false)];
        while let Some((one, are_others_done)) = open.pop() {
            let Alloc::Memory { data, align, mutable: false, pointers, holes } = &self.allocs[one.index()] else {
                self.known[one.index()] = Some(one);
                continue;
            };
            let to = pointers.iter().filter_map(|pointer| Some((pointer.at, self.to(pointer.to)?)));
            if are_others_done {
                let holes = holes.iter().map(|hole| (hole.start, hole.end)).collect();
                let content = (self.export.bytes(*data).unwrap_or(&[]), *align, holes, to.collect());
                self.known[one.index()] = Some(*self.by_content.entry(content).or_insert(one));
            } else if self.known[one.index()].is_none() {
                open.push((one, true));
                open.extend(to.filter_map(|(_, to)| if let To::Memory(to) = to { Some((to, false)) } else { None }));
                self.known[one.index()] = Some(one);
            }
        }
        self.known[alloc.index()].unwrap_or(alloc)
    }

    /// What a pointer to an allocation leads to. The number of a type is no address. It is in the bytes already.
    fn to(&self, alloc: AllocId) -> Option<To> {
        let memory = |alloc: AllocId| To::Memory(self.known[alloc.index()].unwrap_or(alloc));
        Some(match self.allocs[alloc.index()] {
            Alloc::Memory { .. } => memory(alloc),
            Alloc::Vtable { memory: of, .. } => memory(of),
            Alloc::Function { inst } => To::Function(inst),
            Alloc::Static { def } => To::Static(def),
            Alloc::TypeId { .. } => return None,
        })
    }
}
