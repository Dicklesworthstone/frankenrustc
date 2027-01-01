//! What is wrong with the names of the crate, and what every module has in the end.
//!
//! Everything was looked up while macros were still being expanded. Here it is looked up once more. If the answer is
//! another one now, or if there are two, then the crate is wrong.

use super::lookup::{Check, How, Path, Range};
use super::{
    DeclId, Def, DefKind, Found, ImportId, ImportKind, Key, Lint, Module, ModuleId, ModuleKind, Name, Names, Space,
    Use, Vis, What, Within, World,
};

/// A name in a module of the crate.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Named {
    pub key: Key,
    pub space: Space,
    pub meaning: Meaning,
    /// What another glob brings under the same name. Nobody can use the name then.
    pub rival: Option<Meaning>,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Meaning {
    pub def: Def,
    pub vis: Vis,
    /// The imports that lead there, beginning with the one in this module. An item of this module has none.
    pub chain: Vec<Link>,
}

/// An import. The numbers are those that the caller gave.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Link {
    Single(u32),
    Glob(u32),
    Crate(u32),
    MacroUse,
    MacroExport,
}

const CHECK: Check = Check { says_private: true, import: None, is_late: false };

impl<W: World> Names<W> {
    /// The modules, enums and traits of the crate, with what is in each. That is for comparisons: it also brings all that
    /// nobody asked for, so later questions take longer. If [`Names::finish`] found an import that failed, then this is how
    /// things were before that.
    pub fn modules(&mut self) -> Vec<(Def, Vec<Named>)> {
        if let Some(before) = &self.before_failure {
            return before.clone();
        }
        self.bring_all();
        let own = self.modules.iter().enumerate().filter(|&(at, module)| {
            module.is_local && module.kind != ModuleKind::Block && at != ModuleId::EMPTY.0 as usize
        });
        let named = |module: &Module| module.entries.iter().filter_map(|&entry| self.named(entry)).collect();
        own.map(|(_, module)| (module.def, named(module))).collect()
    }

    /// The types that stand in a trait of this crate.
    pub(crate) fn types_in(&self, of_trait: Def) -> impl Iterator<Item = Def> {
        let module = self.known_module(of_trait).map(|module| self.module(module));
        let entries = module.into_iter().flat_map(|module| &module.entries);
        let defs = entries.filter_map(|&entry| Some(self.decl(self.table.entry(entry).best()?).def));
        defs.filter(|def| def.kind == DefKind::MemberType)
    }

    fn named(&self, entry: super::EntryId) -> Option<Named> {
        let entry = self.table.entry(entry);
        let best = entry.best().filter(|&best| self.decl(best).def != Def::ERROR)?;
        let slot = entry.slot;
        let mut meaning = self.meaning(best);
        if self.is_embed_exception(slot.module, best) {
            meaning.vis = Vis::Public;
        }
        let rival = self.first_rival(best).map(|(main, rival)| {
            meaning.chain = self.meaning(main).chain;
            self.meaning(rival)
        });
        Some(Named { key: slot.key, space: slot.space, meaning, rival })
    }

    /// The first declaration on the way that another glob disagrees with, and what that one brings.
    pub(super) fn first_rival(&self, mut decl: DeclId) -> Option<(DeclId, DeclId)> {
        loop {
            let data = self.decl(decl);
            if let Some((rival, _)) = data.rival {
                return Some((decl, rival));
            }
            decl = data.import?.1;
        }
    }

    fn meaning(&self, decl: DeclId) -> Meaning {
        let mut chain = Vec::new();
        let mut next = self.decl(decl).import;
        while let Some((import, source)) = next {
            let import = self.import(import);
            chain.push(match import.kind {
                ImportKind::Single { .. } => Link::Single(import.number),
                ImportKind::Glob => Link::Glob(import.number),
                ImportKind::Crate => Link::Crate(import.number),
                ImportKind::MacroUse { .. } => Link::MacroUse,
                ImportKind::MacroExport => Link::MacroExport,
            });
            next = self.decl(source).import;
        }
        Meaning { def: self.decl(decl).def, vis: self.vis(decl), chain }
    }

    /// `pub use RustEmbed as Embed;` may export a macro that `#[macro_use]` brought, if a glob exports it as well.
    fn is_embed_exception(&self, module: ModuleId, decl: DeclId) -> bool {
        let Some((import, source)) = self.decl(decl).import else { return false };
        let ImportKind::Single { source: name, .. } = self.import(import).kind else { return false };
        let is_from_macro_use = self
            .decl(source)
            .import
            .is_some_and(|(import, _)| matches!(self.import(import).kind, ImportKind::MacroUse { .. }));
        name.name == Name::RUST_EMBED
            && is_from_macro_use
            && self.table.of_name(name.name).macro_use.is_some()
            && self
                .table
                .get(Self::slot(module, self.key(name), Space::Macros))
                .and_then(|entry| self.table.entry(entry).best())
                .is_some_and(|best| self.is_glob(best) && self.vis(best) == Vis::Public)
    }

    /// What each import by name stands for, with the caller's number. After [`Names::finish`], those that are wrong stand for
    /// nothing.
    pub fn imports(&self) -> impl Iterator<Item = (u32, [Option<Def>; 3])> {
        let singles = self.imports.iter().filter(|import| matches!(import.kind, ImportKind::Single { .. }));
        singles.map(|import| (import.number, import.found.map(|found| Some(self.decl(found.decl()?).def))))
    }

    /// Looks everything up again. Afterwards [`Names::faults`] has all that is wrong, and [`Names::lints`] all that is wrong
    /// unless the crate allows it.
    pub fn finish(&mut self) {
        // No glob brings anything new now.
        for module in &mut self.modules {
            if module.is_local {
                module.globs = Vec::new();
            }
        }
        let done = std::mem::take(&mut self.done);
        let open = std::mem::take(&mut self.open);
        for (is_open, import) in done.iter().map(|&id| (false, id)).chain(open.iter().map(|&id| (true, id))) {
            let is_nothing = self.import(import).found.into_iter().all(|found| found.decl().is_none());
            if !self.check_import(import) {
                self.import_mut(import).found = [Found::Known(None); 3];
            }
            if is_open || is_nothing {
                // What stands there instead keeps later lookups quiet. It can also make the name of a glob certain, which
                // then goes on to other modules, and nobody wrote that. Only imports by name leave something.
                let is_single = matches!(self.import(import).kind, ImportKind::Single { .. });
                if is_single && self.before_failure.is_none() {
                    self.before_failure = Some(self.modules());
                }
                self.plant_nothing(import);
            }
            // `use a;` can stay open in one space. If it is open in all of them, it was found wrong above. rustc also says
            // nothing about `use a::b;` if both names have the same span, as in what a procedural macro makes.
            let path = &self.paths[self.import(import).path.start as usize..self.import(import).path.end as usize];
            if is_open && path.iter().any(|part| part.name != Name::ROOT) {
                self.fault(What::Unclear, Name::ROOT);
            }
        }
        self.check_exports();
        self.check_macros();
    }

    /// Whether the import still brings something.
    fn check_import(&mut self, id: ImportId) -> bool {
        let import = self.import(id);
        let (kind, place, before, found, vis) = (import.kind, import.place, import.within, import.found, import.vis);
        let path = self.paths[import.path.start as usize..import.path.end as usize].to_vec();
        let name = match kind {
            ImportKind::Single { source, .. } => source.name,
            _ => path.last().map_or(Name::ROOT, |last| last.name),
        };
        let faults = self.faults.len();
        let but_not = found[Space::Types as usize].decl();
        let how = How { check: Some(CHECK), but_not, without: Some(id), ..How::default() };
        let within = match self.path(&path, None, &place, how) {
            Path::Module(within) => within,
            // That has a fault already.
            Path::Def(..) => return false,
            missing => {
                // If the glob has no module because of the last name in its path, then rustc says nothing about bodies.
                let is_clear = self.faults[faults..].iter().all(|fault| fault.what != What::Ambiguous);
                let is_last = matches!(missing, Path::Missing { is_last: true });
                self.failed_glob |= is_last && is_clear && matches!(kind, ImportKind::Glob);
                self.fault(What::Import, name);
                return false;
            }
        };
        let is_other = before.is_some_and(|before| before != within && !self.may_change);
        if before.is_none() || is_other && self.faults.len() == faults {
            self.fault(What::Unclear, name);
        }
        let ImportKind::Single { source, .. } = kind else {
            if within == Within::Module(place.module) {
                self.failed_glob = true;
                self.fault(What::Import, name);
            }
            return true;
        };
        let mut is_found = false;
        for space in Space::ALL {
            let but_not = found[space as usize].decl();
            let check = Check { says_private: false, import: Some(id), is_late: false };
            let how = How { check: Some(check), but_not, without: Some(id), ..How::default() };
            let Ok(now) = self.in_module(within, source, space, &place, how) else { continue };
            is_found |= but_not.is_some();
            let now = self.decl(now).def;
            if now == Def::ERROR || self.faults.iter().any(|fault| fault.what == What::Ambiguous) {
                continue;
            }
            match but_not {
                Some(before) if self.decl(before).def == now || self.may_change => {}
                _ => self.fault(What::Unclear, name),
            }
        }
        if !is_found {
            let how = How { check: Some(CHECK), ..How::default() };
            let mut is_nowhere = true;
            for space in Space::ALL {
                is_nowhere &= self.in_module(within, source, space, &place, how).is_err();
            }
            // Otherwise it is private, and that was said.
            if is_nowhere {
                self.fault(What::Import, name);
            }
            return false;
        }
        // An import shows something to others if it can do so with one of the things that it brings.
        let mut brought = found.into_iter().filter_map(Found::decl);
        if !brought.any(|decl| !self.is_greater(vis, self.vis(decl))) {
            self.fault(What::Reexport, name);
        }
        true
    }

    /// Looks for imports that others can see better than what they import. That takes odd cases, as mostly the visibility of
    /// an import is cut down to that of what it imports.
    fn check_exports(&mut self) {
        for at in 0..self.table.entries.len() {
            let entry = &self.table.entries[at];
            let (name, decls) = (entry.slot.key.name, [entry.explicit, entry.glob]);
            for decl in decls.into_iter().flatten() {
                let data = self.decl(decl);
                let Some((import, source)) = data.import else { continue };
                if data.most_visible.is_some() || !self.module(entry_module(data.module)).is_local {
                    continue;
                }
                let order = self.compare(self.vis(source), self.vis(decl));
                if !matches!(order, None | Some(std::cmp::Ordering::Less)) {
                    continue;
                }
                if self.is_private_crate(source, self.import(import)) {
                    self.lint(Lint::PrivateCrate, name);
                } else {
                    self.fault(What::Reexport, name);
                }
            }
        }
    }

    /// Looks up all macros again, also the attributes that are none.
    fn check_macros(&mut self) {
        let how = How { check: Some(CHECK), ..How::default() };
        let checks = std::mem::take(&mut self.checks);
        for check in &checks.macros {
            let &[first, ..] = check.path.as_slice() else { continue };
            let faults = self.faults.len();
            let now = if check.path.len() > 1 {
                match self.path(&check.path, Some(Space::Macros), &check.place, how) {
                    Path::Def(def, 0) => Some(def),
                    _ => None,
                }
            } else {
                let how = How { derives: &check.derives, ..how };
                let found = self.find(first, Range::Macros(check.how), &check.place, how);
                if let (Ok(_), Some(before)) = (found, check.decl) {
                    self.note_use(before, self.key(first));
                }
                found.ok().map(|decl| self.decl(decl).def)
            };
            if now.is_some_and(|now| now.kind == DefKind::EarlyHelper) {
                self.lint(Lint::EarlyHelper, first.name);
            }
            match now {
                None => self.fault(What::Macro, first.name),
                Some(now) if check.found != Some(now) && self.faults.len() == faults => {
                    self.fault(What::Unclear, first.name);
                }
                Some(_) => {}
            }
        }
        for (name, place) in checks.attributes {
            let _ = self.find(name, Range::Macros(Use::Attribute), &place, how);
        }
        // Looking up derives has noted them again.
        self.checks.macros.clear();
    }
}

fn entry_module(module: Option<ModuleId>) -> ModuleId {
    module.expect("an import stands in a module")
}

impl Found {
    pub(super) fn decl(self) -> Option<DeclId> {
        match self {
            Found::Known(decl) => decl,
            Found::NotYet => None,
        }
    }
}
