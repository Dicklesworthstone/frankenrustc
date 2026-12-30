//! What imports stand for, while macros are still being expanded.
//!
//! Each round looks at every import that is not done, and only then writes down what it found. So the result does not depend
//! on the order of the imports in a round. The rounds end when one finds nothing new.

use super::lookup::{How, Miss, Path};
use super::table::EntryId;
use super::{
    Context, Decl, DeclId, Def, DefKind, Found, Import, ImportId, ImportKind, Key, ModuleId, Name, Names, Space, What,
    Within, World,
};

/// What a round finds out about an import.
enum Answer {
    /// What its path stands for is not known yet.
    NotYet,
    /// Its path leads nowhere.
    Nothing,
    Single(Within, [Found; 3]),
    Glob(Within, Vec<Brought>),
}

/// A declaration that a glob imports, and the name that it gets where the glob stands.
pub(super) type Brought = (DeclId, Key, Space);

impl Answer {
    /// How much of it is open.
    fn open(&self) -> usize {
        match self {
            Answer::NotYet => 3,
            Answer::Nothing | Answer::Glob(..) => 0,
            Answer::Single(_, found) => found.iter().filter(|&&found| found == Found::NotYet).count(),
        }
    }
}

impl<W: World> Names<W> {
    /// Finds out what the imports stand for, as far as that is known without the calls that are not expanded.
    pub fn resolve_imports(&mut self) {
        let mut before = usize::MAX;
        let mut now = self.open.len() * 3;
        while now < before {
            before = now;
            now = 0;
            self.round += 1;
            let imports = std::mem::take(&mut self.open);
            let mut answers: Vec<Answer> = imports.iter().map(|&import| self.look_at(import)).collect();
            self.look_at_globs(&imports, &mut answers);
            for (&import, answer) in imports.iter().zip(&answers) {
                self.enter_module(import, answer);
            }
            self.mark_noted();
            for (import, answer) in imports.into_iter().zip(answers) {
                let open = answer.open();
                now += open;
                if open > 0 { &mut self.open } else { &mut self.done }.push(import);
                self.write(import, answer);
            }
            // These two are wrong even if nobody uses them.
            self.bring(Name::CFG);
            self.bring(Name::CFG_ATTR);
        }
    }

    /// Finds out what the globs of a round bring, as far as that is not left for later.
    fn look_at_globs(&mut self, imports: &[ImportId], answers: &mut [Answer]) {
        let mut changed = Vec::new();
        let mut globs = Vec::new();
        for (&import, answer) in imports.iter().zip(answers) {
            match answer {
                Answer::Single(..) => {
                    let ImportKind::Single { target, .. } = self.import(import).kind else { unreachable!("it is one") };
                    changed.push(target.name);
                }
                &mut Answer::Glob(Within::Module(module), ref mut brought)
                    if module != self.import(import).place.module =>
                {
                    let entries = self.module(module).entries.iter();
                    changed.extend(entries.map(|&entry| self.table.entry(entry).slot.key.name));
                    globs.push((import, module, brought));
                }
                _ => {}
            }
        }
        if globs.is_empty() {
            return;
        }
        for &name in &changed {
            self.bring(name);
        }
        for (import, module, brought) in &mut globs {
            **brought = self.all_in(*import, *module);
        }
        self.note(&mut globs, &changed);
    }

    /// Finds out about one import, without changing any names.
    fn look_at(&mut self, id: ImportId) -> Answer {
        let import = self.import(id);
        let (kind, place, within, path) = (import.kind, import.place, import.within, import.path.clone());
        let mut found = import.found;
        let how = How { without: Some(id), ..How::default() };
        let within = match within {
            Some(within) => within,
            None => {
                let path = self.paths[path.start as usize..path.end as usize].to_vec();
                match self.path(&path, None, &place, how) {
                    Path::Module(within) => within,
                    Path::NotYet => return Answer::NotYet,
                    Path::Def(..) | Path::Missing { .. } => return Answer::Nothing,
                }
            }
        };
        let ImportKind::Single { source, .. } = kind else { return Answer::Glob(within, Vec::new()) };
        for space in Space::ALL {
            if found[space as usize] == Found::NotYet {
                found[space as usize] = match self.in_module(within, source, space, &place, how) {
                    Ok(decl) => Found::Known(Some(decl)),
                    Err(Miss::Nothing) => Found::Known(None),
                    Err(Miss::NotYet) => Found::NotYet,
                };
            }
        }
        Answer::Single(within, found)
    }

    /// Everything that a glob brings from a module of this crate, as far as it is certain.
    fn all_in(&mut self, id: ImportId, module: ModuleId) -> Vec<Brought> {
        let entries = self.module(module).entries.iter().map(|&entry| self.table.entry(entry));
        let all = entries.filter_map(|entry| Some((entry.certain()?, entry.slot.key, entry.slot.space))).collect();
        self.all_through(id, module, all)
    }

    /// Those of the declarations in a module that can be seen through a glob.
    pub(super) fn all_through(&mut self, id: ImportId, module: ModuleId, all: Vec<Brought>) -> Vec<Brought> {
        let glob = self.import(id);
        let (importer, context) = (glob.place.module, glob.context);
        let through =
            |(decl, key, space)| Some((decl, self.through_glob(module, key, importer, context, decl)?, space));
        all.into_iter().filter_map(through).collect()
    }

    /// The name that a declaration in a module gets where a glob imports it. `None` if it cannot be seen there.
    fn through_glob(
        &mut self,
        module: ModuleId,
        mut key: Key,
        importer: ModuleId,
        glob: Context,
        decl: DeclId,
    ) -> Option<Key> {
        let made_by = self.module(module).expansion;
        let from = match self.contexts.adjust_from_glob(&mut key.context, made_by, glob)? {
            Some(taken) => self.home(taken),
            None => importer,
        };
        self.can_see(self.vis(decl), from).then_some(key)
    }

    /// Writes down what the path of an import stands for.
    fn enter_module(&mut self, id: ImportId, answer: &Answer) {
        let &(Answer::Single(within, _) | Answer::Glob(within, _)) = answer else { return };
        let round = self.round;
        let import = self.import_mut(id);
        (import.within, import.round) = (Some(within), round);
        if matches!(answer, Answer::Glob(..))
            && let Within::Module(module) = within
            && module != self.import(id).place.module
            && self.module(module).is_local
        {
            self.module_mut(module).importers.push(id);
        }
    }

    /// Writes down what an import stands for.
    fn write(&mut self, id: ImportId, answer: Answer) {
        match answer {
            Answer::NotYet | Answer::Nothing => {}
            Answer::Single(_, found) => {
                let ImportKind::Single { target, .. } = self.import(id).kind else { unreachable!("it was one before") };
                let key = self.key(target);
                for space in Space::ALL {
                    if self.import(id).found[space as usize] != Found::NotYet {
                        continue;
                    }
                    let now = match found[space as usize] {
                        Found::NotYet => continue,
                        Found::Known(None) => {
                            self.forget_single(id, key, space);
                            None
                        }
                        Found::Known(Some(source)) => {
                            let decl = self.import_decl(source, id);
                            if self.decl(decl).def.kind == DefKind::Member && !self.imports_members {
                                self.fault(What::Unstable, target.name);
                            }
                            self.plant(key, space, decl);
                            Some(decl)
                        }
                    };
                    self.import_mut(id).found[space as usize] = Found::Known(now);
                }
            }
            Answer::Glob(Within::Module(module), all) => {
                if self.module(module).kind == super::ModuleKind::Trait && !self.imports_members {
                    self.fault(What::Unstable, Name::ROOT);
                }
                self.write_glob(id, all);
            }
            // `use ::*` does not bring all crates.
            Answer::Glob(..) => self.fault(What::Import, Name::ROOT),
        }
    }

    pub(super) fn write_glob(&mut self, id: ImportId, all: Vec<Brought>) {
        for (source, key, space) in all {
            let decl = self.import_decl(source, id);
            self.try_plant(key, space, decl);
        }
    }

    /// An import by name that will not declare the name in this space.
    pub(super) fn forget_single(&mut self, id: ImportId, key: Key, space: Space) {
        // Nothing waits for `_`.
        if key.name == Name::UNDERSCORE {
            return;
        }
        let module = self.import(id).place.module;
        self.update(module, key, space, |names, entry| {
            let singles = &mut names.table.entry_mut(entry).singles;
            if let Some(at) = singles.iter().position(|&single| single == id) {
                singles.swap_remove(at);
            }
        });
    }

    /// The declaration that an import makes of another one.
    pub(super) fn import_decl(&mut self, source: DeclId, id: ImportId) -> DeclId {
        let vis = self.import_vis(source, id, false);
        let Import { place, .. } = *self.import(id);
        self.decls.push(Decl {
            def: self.decl(source).def,
            import: Some((id, source)),
            vis,
            module: Some(place.module),
            expansion: place.expansion,
            rival: None,
            most_visible: None,
            least_visible: None,
        });
        DeclId(self.decls.len() as u32 - 1)
    }

    /// Puts a declaration into its module, and into all modules that import it by a glob. Returns whether there was room.
    pub(super) fn try_plant(&mut self, key: Key, space: Space, decl: DeclId) -> bool {
        let Decl { def, module, .. } = *self.decl(decl);
        self.check_reserved(key.name, def);
        let is_glob = self.is_glob(decl);
        let module = module.expect("only what stands in a module is planted");
        self.update(module, key, space, |names, id| {
            let entry = names.table.entry(id);
            // What could not be found hides nothing.
            if def == Def::ERROR && entry.best().is_some_and(|old| names.decl(old).def != Def::ERROR) {
                return true;
            }
            if is_glob {
                let decl = match entry.glob {
                    Some(old) => names.choose_glob(old, decl),
                    None => decl,
                };
                names.table.entry_mut(id).glob = Some(decl);
                return true;
            }
            let is_free = entry.explicit.is_none();
            if is_free {
                names.table.entry_mut(id).explicit = Some(decl);
            }
            is_free
        })
    }

    /// Changes the entry of a name. If that makes something else certain, the globs that import the module get it as well.
    fn update<T>(
        &mut self,
        module: ModuleId,
        key: Key,
        space: Space,
        change: impl FnOnce(&mut Names<W>, EntryId) -> T,
    ) -> T {
        let entry = self.new_entry(module, key, space);
        let state = |names: &Self| names.table.entry(entry).certain().map(|decl| (decl, names.vis(decl)));
        let before = state(self);
        let result = change(self, entry);
        let after = state(self);
        if let Some((decl, _)) = after
            && after != before
            // Two modules can import each other. Then the inner change does not go round again.
            && !std::mem::replace(&mut self.module_mut(module).is_passing_on, true)
        {
            for at in 0..self.module(module).importers.len() {
                let id = self.module(module).importers[at];
                let glob = self.import(id);
                // A name that is brought late does not go through globs that came after the one that brings it. Those are
                // noted too.
                if glob.round > self.round {
                    continue;
                }
                let (importer, context) = (glob.place.module, glob.context);
                if let Some(key) = self.through_glob(module, key, importer, context, decl) {
                    let decl = self.import_decl(decl, id);
                    self.try_plant(key, space, decl);
                }
            }
            self.module_mut(module).is_passing_on = false;
        }
        result
    }

    /// Which of two globs a name comes from. The other one is noted if it matters.
    fn choose_glob(&mut self, old: DeclId, new: DeclId) -> DeclId {
        let (mut old_source, mut new_source) = (old, new);
        while let (Some((old_import, old_next)), Some((new_import, new_next))) =
            (self.decl(old_source).import, self.decl(new_source).import)
            && old_import == new_import
        {
            (old_source, new_source) = (old_next, new_next);
        }
        if new_source != new {
            // The same glob brings something else now, because what it imports has changed.
            if let (Some((rival, _)), None) = (self.decl(old).rival, self.decl(new).rival) {
                self.decl_mut(new).rival = Some((rival, true));
            }
            return new;
        }
        let (old_vis, new_vis) = (self.vis(old), self.vis(new));
        if self.decl(old).def != self.decl(new).def {
            // rustc only warns for four old crates, which it knows by the paths in them. Here they have a fault like others.
            self.decl_mut(old).rival = Some((new, false));
        } else if old_vis != new_vis {
            let least = self.least_vis(old);
            if self.is_greater(new_vis, old_vis) {
                self.decl_mut(old).most_visible = Some(new);
            } else if least != new_vis && self.is_greater(least, new_vis) {
                self.decl_mut(old).least_visible = Some(new);
            }
        } else if self.has_rival(new) && !self.has_rival(old) {
            self.decl_mut(old).rival = Some((new, true));
        }
        old
    }

    /// Stands for an import that failed, so that nothing else fails because of it.
    pub(super) fn plant_nothing(&mut self, id: ImportId) {
        let ImportKind::Single { target, .. } = self.import(id).kind else { return };
        let decl = self.import_decl(self.nothing, id);
        let key = self.key(target);
        for space in Space::ALL {
            self.try_plant(key, space, decl);
            self.forget_single(id, key, space);
        }
    }
}
