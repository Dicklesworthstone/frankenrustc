//! Modules of other crates.
//!
//! Such a module never changes, and most of its names are not used. So its table is made once and can serve all crates of a
//! build, and a crate makes a declaration only of what it asks for.

use std::ops::Range;
use std::sync::Arc;

use super::{Child, DeclId, Def, Key, ModuleId, Name, Names, Space, Vis, World, is_trait};
use crate::hygiene::{Expansion, Hygiene};

/// The names in a module of another crate.
pub struct Children {
    /// Those with the same name stand together.
    list: Vec<Child>,
    /// Each name with its first place in the list, where the hash says or behind it. At most half of it is used.
    index: Vec<(Name, u32)>,
}

const FREE: u32 = u32::MAX;

fn hash(name: Name) -> usize {
    (u64::from(name.0).wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 32) as usize
}

impl Children {
    /// If a name is there twice, the later one counts.
    pub fn new(mut children: Vec<Child>, hygiene: &Hygiene) -> Children {
        for child in &mut children {
            child.name.context = hygiene.of_macros(child.name.context);
        }
        children.sort_by_key(|child| child.name.name);
        let mut list: Vec<Child> = Vec::with_capacity(children.len());
        for child in children {
            let same_name = list.iter_mut().rev().take_while(|other| other.name.name == child.name.name);
            let mut same = same_name.filter(|other| other.name == child.name && other.space == child.space);
            match same.next() {
                Some(other) if child.name.name != Name::UNDERSCORE => *other = child,
                _ => list.push(child),
            }
        }
        let names = list.chunk_by(|a, b| a.name.name == b.name.name);
        let mut index = vec![(Name::ROOT, FREE); (names.clone().count() * 2).next_power_of_two()];
        let mask = index.len() - 1;
        let mut first = 0;
        for same in names {
            let mut at = hash(same[0].name.name) & mask;
            while index[at].1 != FREE {
                at = (at + 1) & mask;
            }
            index[at] = (same[0].name.name, first);
            first += same.len() as u32;
        }
        Children { list, index }
    }

    /// The places of a name.
    pub(super) fn named(&self, name: Name) -> Range<usize> {
        let mask = self.index.len() - 1;
        let mut at = hash(name) & mask;
        loop {
            let (known, first) = self.index[at];
            if first == FREE {
                return 0..0;
            }
            if known == name {
                let first = first as usize;
                let len = self.list[first..].iter().take_while(|child| child.name.name == name).count();
                return first..first + len;
            }
            at = (at + 1) & mask;
        }
    }

    /// All traits with their names, also those that another glob there disagrees about.
    pub(super) fn traits(&self) -> impl Iterator<Item = (Name, Def)> {
        self.list.iter().filter_map(|child| {
            let rival = child.rival.map(|(rival, _)| rival);
            let def = [Some(child.def), rival].into_iter().flatten().find(|&def| is_trait(def))?;
            Some((child.name.name, def))
        })
    }

    pub(super) fn has_value(&self, name: Name) -> bool {
        self.list[self.named(name)].iter().any(|child| child.space == Space::Values)
    }

    /// All names, those that stand for several things more than once.
    pub(super) fn names(&self) -> impl Iterator<Item = Name> {
        self.list.iter().map(|child| child.name.name)
    }
}

/// What a crate has seen of a module of another one.
#[derive(Clone)]
pub(super) struct Foreign {
    pub children: Arc<Children>,
    /// The declarations that were made of them so far.
    decls: Vec<Option<DeclId>>,
}

impl<W: World> Names<W> {
    /// Gets the names of a module of another crate, once.
    pub(super) fn load(&mut self, module: ModuleId) {
        if self.module(module).foreign.is_none() {
            let children = self.world.children(self.module(module).def, &mut self.contexts);
            let decls = vec![None; children.list.len()];
            self.module_mut(module).foreign = Some(Foreign { children, decls });
        }
    }

    /// The names of a module of another crate that was asked before.
    pub(super) fn children(&self, module: ModuleId) -> &Children {
        &self.module(module).foreign.as_ref().expect("it was loaded before").children
    }

    /// What a name in a module of another crate stands for.
    pub(super) fn foreign(&mut self, module: ModuleId, key: Key, space: Space) -> Option<DeclId> {
        self.load(module);
        let children = self.children(module);
        let is_it = |&at: &usize| children.list[at].name.context == key.context && children.list[at].space == space;
        let at = children.named(key.name).find(is_it)?;
        Some(self.foreign_decl(module, at).0)
    }

    /// Everything with this name in a module of another crate.
    pub(super) fn foreign_named(&mut self, module: ModuleId, name: Name) -> Vec<(DeclId, Key, Space)> {
        self.load(module);
        self.children(module).named(name).map(|at| self.foreign_decl(module, at)).collect()
    }

    /// All macros in a module of another crate.
    pub(super) fn foreign_macros(&mut self, module: ModuleId) -> Vec<(DeclId, Key, Space)> {
        self.load(module);
        let list = &self.children(module).list;
        let macros: Vec<_> = (0..list.len()).filter(|&at| list[at].space == Space::Macros).collect();
        macros.into_iter().map(|at| self.foreign_decl(module, at)).collect()
    }

    fn foreign_decl(&mut self, module: ModuleId, at: usize) -> (DeclId, Key, Space) {
        let foreign = self.module(module).foreign.as_ref().expect("it was loaded before");
        let (child, known) = (foreign.children.list[at], foreign.decls[at]);
        let key = Key { name: child.name.name, context: child.name.context };
        if let Some(known) = known {
            return (known, key, child.space);
        }
        let vis = child.seen_in.map_or(Vis::Public, |seen_in| Vis::In(self.module_of(seen_in)));
        let decl = self.add_decl(child.def, vis, Some(module), Expansion::ROOT);
        if let Some((rival, seen_in)) = child.rival {
            let vis = seen_in.map_or(Vis::Public, |seen_in| Vis::In(self.module_of(seen_in)));
            let rival = self.add_decl(rival, vis, Some(module), Expansion::ROOT);
            self.decl_mut(decl).rival = Some((rival, true));
        }
        let foreign = self.module_mut(module).foreign.as_mut().expect("it was loaded before");
        foreign.decls[at] = Some(decl);
        (decl, key, child.space)
    }
}
