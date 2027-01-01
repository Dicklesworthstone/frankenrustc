//! Globs that import a module of another crate, such as `use std::arch::x86_64::*;`.
//!
//! Such a module can have thousands of names, of which a crate uses a few. So they are not copied into the module with the
//! glob. The glob is only noted, and a name is brought when somebody asks for it for the first time, in any module of the
//! crate. What a name stands for depends on nothing with another name. So it does not matter when it is brought, as long as
//! the globs bring it in the same order and see the same: first those of an earlier round, and in a round first all look
//! and then each writes, in the order of the imports. The same holds for globs of modules that have such a glob themselves.

use super::imports::Brought;
use super::{ImportId, ModuleId, Name, Names, World};

/// A glob whose names are brought later.
#[derive(Clone, Copy)]
pub(super) struct Noted {
    /// The round of [`Names::resolve_imports`] that resolved it.
    round: u32,
    import: ImportId,
    /// The module that it imports.
    module: ModuleId,
}

/// All of these globs, in the order in which they count.
#[derive(Clone, Default)]
pub(super) struct Globs {
    noted: Vec<Noted>,
    /// The modules of other crates among them, each once.
    foreign: Vec<ModuleId>,
}

impl<W: World> Names<W> {
    /// Brings a name to all modules that have it from a noted glob. This has to come before anything that reads or changes
    /// what the name stands for in a module of this crate.
    pub(super) fn bring(&mut self, name: Name) {
        if self.globs.noted.is_empty() {
            return;
        }
        let brought = self.table.of_name(name).brought as usize;
        if brought < self.globs.noted.len() {
            self.bring_since(name, brought);
        }
    }

    fn bring_since(&mut self, name: Name, brought: usize) {
        let len = self.globs.noted.len();
        self.table.of_name_mut(name).brought = len as u32;
        // Most names are in none of the modules.
        if self.globs.foreign.iter().all(|&module| self.children(module).named(name).is_empty()) {
            return;
        }
        let now = self.round;
        let mut at = brought;
        while at < len {
            let round = self.globs.noted[at].round;
            let same = self.globs.noted[at..].iter().take_while(|noted| noted.round == round).count();
            let found: Vec<_> = (at..at + same).map(|at| self.brings(self.globs.noted[at], name)).collect();
            self.round = round;
            for (at, brought) in (at..).zip(found) {
                self.write_glob(self.globs.noted[at].import, brought);
            }
            at += same;
        }
        self.round = now;
    }

    /// What a noted glob brings under this name.
    fn brings(&mut self, noted: Noted, name: Name) -> Vec<Brought> {
        let all = if self.module(noted.module).is_local {
            self.table.certain_named(noted.module, name)
        } else {
            self.foreign_named(noted.module, name)
        };
        self.all_through(noted.import, noted.module, all)
    }

    /// Notes the globs of a round, with what each brings at once. The names that this round changes, `changed`, are written
    /// together with all others, so what they get from modules of other crates is added.
    pub(super) fn note(&mut self, globs: &mut [(ImportId, ModuleId, &mut Vec<Brought>)], changed: &[Name]) {
        let before = self.globs.noted.len();
        let mut added = Vec::new();
        for (at, &mut (import, module, _)) in globs.iter_mut().enumerate() {
            let is_local = self.module(module).is_local;
            if is_local && !self.module(module).has_noted {
                continue;
            }
            self.globs.noted.push(Noted { round: self.round, import, module });
            if !is_local {
                added.push(at);
                if !self.globs.foreign.contains(&module) {
                    self.load(module);
                    self.globs.foreign.push(module);
                }
            }
        }
        let len = self.globs.noted.len();
        if len == before {
            return;
        }
        for &name in changed {
            let brought = std::mem::replace(&mut self.table.of_name_mut(name).brought, len as u32) as usize;
            if brought == len {
                continue;
            }
            debug_assert_eq!(brought, before);
            for &at in &added {
                let (import, module) = (globs[at].0, globs[at].1);
                let all = self.foreign_named(module, name);
                globs[at].2.extend(self.all_through(import, module, all));
            }
        }
    }

    /// Whether a module has names that nobody has asked for. That concerns the globs of later rounds that import it.
    pub(super) fn mark_noted(&mut self) {
        for at in (0..self.globs.noted.len()).rev() {
            let Noted { round, import, .. } = self.globs.noted[at];
            if round != self.round {
                break;
            }
            self.mark(self.import(import).place.module);
        }
    }

    fn mark(&mut self, module: ModuleId) {
        if !std::mem::replace(&mut self.module_mut(module).has_noted, true) {
            for at in 0..self.module(module).importers.len() {
                self.mark(self.import(self.module(module).importers[at]).place.module);
            }
        }
    }

    /// Brings all traits, because `a.b()` can use one that nobody has asked for.
    pub(super) fn bring_traits(&mut self) {
        for at in 0..self.globs.foreign.len() {
            let names: Vec<_> = self.children(self.globs.foreign[at]).traits().map(|(name, _)| name).collect();
            for name in names {
                self.bring(name);
            }
        }
    }

    /// Brings every name.
    pub(super) fn bring_all(&mut self) {
        for at in 0..self.globs.foreign.len() {
            let names: Vec<_> = self.children(self.globs.foreign[at]).names().collect();
            for name in names {
                self.bring(name);
            }
        }
    }
}
