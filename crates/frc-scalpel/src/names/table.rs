//! What each name stands for so far: in each module, and in the whole crate.

use super::{DeclId, ImportId, ModuleId, Name, Space};
use crate::hygiene::Context;

/// A name as it is looked up: its context has only the calls of `macro`s.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Key {
    pub name: Name,
    pub context: Context,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) struct Slot {
    pub module: ModuleId,
    pub key: Key,
    pub space: Space,
    /// Tells the `_` of a module apart. 0 for all other names, and for every lookup.
    pub number: u32,
}

impl Slot {
    fn hash(&self) -> u32 {
        let words = [
            u64::from(self.module.0) << 32 | u64::from(self.key.name.0),
            u64::from(self.key.context.0) << 32 | u64::from(self.number) << 2 | self.space as u64,
        ];
        let mixed = words[0].wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ words[1].wrapping_mul(0xc2b2_ae3d_27d4_eb4f);
        (mixed ^ mixed >> 29).wrapping_mul(0x1656_67b1_9e37_79f9).wrapping_shr(32) as u32
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) struct EntryId(pub u32);

/// A name in a module.
#[derive(Clone)]
pub(super) struct Entry {
    pub slot: Slot,
    /// The entry before it with the same name, in any module.
    before: Option<EntryId>,
    /// What an item or an import by name declares.
    pub explicit: Option<DeclId>,
    /// What a glob brings.
    pub glob: Option<DeclId>,
    /// Imports by name that may still declare it.
    pub singles: Vec<ImportId>,
}

impl Entry {
    /// What the name stands for, unless an import can still change it.
    pub fn certain(&self) -> Option<DeclId> {
        self.explicit.or(if self.singles.is_empty() { self.glob } else { None })
    }

    pub fn best(&self) -> Option<DeclId> {
        self.explicit.or(self.glob)
    }
}

/// What the whole crate has for a name. One look at it settles most places where a lookup would search.
#[derive(Clone, Copy, Default)]
pub(super) struct OfName {
    /// The last entry with this name in any module.
    last: Option<EntryId>,
    /// How many of the noted globs have brought the name, or do not have it.
    pub brought: u32,
    /// Whether there is a `macro_rules!` with this name, and an attribute of a derive.
    pub has_rules: bool,
    pub has_helper: bool,
    /// The macro that `#[macro_use] extern crate` brings.
    pub macro_use: Option<DeclId>,
    /// The attribute of the compiler.
    pub attribute: Option<DeclId>,
    pub primitive: Option<DeclId>,
}

/// The entries of all modules of the crate.
#[derive(Clone, Default)]
pub(super) struct Table {
    pub entries: Vec<Entry>,
    /// Numbers of entries plus one, at the place that the hash says or behind it. 0 is free.
    index: Vec<u32>,
    /// By the number of the name.
    names: Vec<OfName>,
}

impl Table {
    pub fn of_name(&self, name: Name) -> OfName {
        self.names.get(name.0 as usize).copied().unwrap_or_default()
    }

    pub fn of_name_mut(&mut self, name: Name) -> &mut OfName {
        let at = name.0 as usize;
        if self.names.len() <= at {
            self.names.resize((at + 1).next_power_of_two(), OfName::default());
        }
        &mut self.names[at]
    }

    /// Everything with this name in a module that no import can change now, in the order in which it came.
    pub fn certain_named(&self, module: ModuleId, name: Name) -> Vec<(DeclId, Key, Space)> {
        let mut all = Vec::new();
        let mut next = self.of_name(name).last;
        while let Some(id) = next {
            let entry = self.entry(id);
            if entry.slot.module == module
                && let Some(decl) = entry.certain()
            {
                all.push((decl, entry.slot.key, entry.slot.space));
            }
            next = entry.before;
        }
        all.reverse();
        all
    }

    /// Whether a module has a value with this name.
    pub fn has_value(&self, module: ModuleId, name: Name) -> bool {
        let mut next = self.of_name(name).last;
        while let Some(id) = next {
            let Entry { slot, before, .. } = *self.entry(id);
            if slot.module == module && slot.space == Space::Values {
                return true;
            }
            next = before;
        }
        false
    }

    pub fn get(&self, slot: Slot) -> Option<EntryId> {
        self.of_name(slot.key.name).last?;
        let mask = self.index.len() - 1;
        let mut at = slot.hash() as usize & mask;
        loop {
            let id = self.index[at].checked_sub(1)?;
            if self.entries[id as usize].slot == slot {
                return Some(EntryId(id));
            }
            at = (at + 1) & mask;
        }
    }

    /// The entry, and whether it is new.
    pub fn get_or_add(&mut self, slot: Slot) -> (EntryId, bool) {
        if let Some(known) = self.get(slot) {
            return (known, false);
        }
        // It stays at most two thirds full.
        if self.entries.len() * 3 >= self.index.len() * 2 {
            let len = (self.index.len() * 2).max(256);
            self.index = vec![0; len];
            for id in 0..self.entries.len() as u32 {
                self.enter(EntryId(id));
            }
        }
        let id = EntryId(self.entries.len() as u32);
        let before = self.of_name_mut(slot.key.name).last.replace(id);
        self.entries.push(Entry { slot, before, explicit: None, glob: None, singles: Vec::new() });
        self.enter(id);
        (id, true)
    }

    fn enter(&mut self, id: EntryId) {
        let mask = self.index.len() - 1;
        let mut at = self.entries[id.0 as usize].slot.hash() as usize & mask;
        while self.index[at] != 0 {
            at = (at + 1) & mask;
        }
        self.index[at] = id.0 + 1;
    }

    pub fn entry(&self, id: EntryId) -> &Entry {
        &self.entries[id.0 as usize]
    }

    pub fn entry_mut(&mut self, id: EntryId) -> &mut Entry {
        &mut self.entries[id.0 as usize]
    }
}
