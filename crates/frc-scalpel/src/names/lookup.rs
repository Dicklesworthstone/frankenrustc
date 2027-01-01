//! What a name stands for at a place.
//!
//! While macros are still being expanded, an answer may have to wait, because a call or an import that is not done can add
//! a name that hides the one that was found. rustc keeps this apart in the same way. Where a name from a macro or a glob
//! would hide one from further outside, which would make the answer depend on the order, that is an error, and
//! [`Names::finish`] finds it by looking everything up once more.

use super::table::Slot;
use super::{
    DeclId, Def, DefKind, Expansion, Found, Ident, ImportId, ImportKind, Key, Lint, Module, ModuleId, ModuleKind, Name,
    Names, Place, Rules, RulesId, Space, Use, Vis, What, Within, World,
};
use crate::hygiene::Context;

/// Why there is no answer.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Miss {
    /// There is no such name, and there will be none.
    Nothing,
    NotYet,
}

impl Miss {
    fn unless(is_sure: bool) -> Miss {
        if is_sure { Miss::Nothing } else { Miss::NotYet }
    }
}

/// Where a miss leads.
enum Next {
    /// The name may stand further outside.
    Outside(Miss),
    /// The search ends here.
    Stop(Miss),
}

/// What to look through.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Range {
    All(Space),
    Module(Space, ModuleId),
    ModuleAndCrates(Space, ModuleId),
    Crates,
    /// Everything where macros are.
    Macros(Use),
}

/// One part of it, from the inside to the outside.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Scope {
    /// The attributes of derives around the call.
    Helpers(Expansion),
    /// Those of derives that stand behind the attribute.
    EarlyHelpers,
    Rules(RulesId),
    Explicit(ModuleId),
    Globs(ModuleId),
    /// What `#[macro_use] extern crate` brings.
    MacroUse,
    Attributes,
    /// `extern crate` in the root.
    CrateItems,
    CrateFlags,
    Tools,
    Prelude,
    Primitives,
}

/// How far a search has come.
struct Way {
    context: Context,
    uses_prelude: bool,
    is_late: bool,
    /// Whether it now sees something only because old derives were written like that.
    is_fallback: bool,
}

/// How a lookup is done.
#[derive(Clone, Copy, Default)]
pub(super) struct How<'a> {
    /// Set when everything is expanded and the answer is checked.
    pub check: Option<Check>,
    /// An import does not find itself.
    pub but_not: Option<DeclId>,
    pub without: Option<ImportId>,
    /// The derives behind the attribute that is looked up.
    pub derives: &'a [Vec<Ident>],
}

#[derive(Clone, Copy)]
pub(super) struct Check {
    /// Whether to say that something is private. Otherwise it is as if it were not there.
    pub says_private: bool,
    /// The import that is checked, to compare from where it and its rivals can be seen.
    pub import: Option<ImportId>,
    /// For signatures and bodies. There the innermost meaning counts, even if a glob or a macro made it.
    pub is_late: bool,
}

/// What a path stands for.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Path {
    Module(Within),
    /// Something else, and how many parts of the path are left.
    Def(Def, usize),
    NotYet,
    /// Nothing, and whether only the last part is missing.
    Missing {
        is_last: bool,
    },
}

impl<W: World> Names<W> {
    /// The module that a path leads to, if that is known.
    pub(super) fn module_at(&mut self, path: &[Ident], place: &Place) -> Option<Within> {
        match self.path(path, None, place, How::default()) {
            Path::Module(module) => Some(module),
            _ => None,
        }
    }

    pub(super) fn lookup_in(
        &mut self,
        within: Within,
        ident: Ident,
        space: Space,
        place: &Place,
    ) -> Result<DeclId, Miss> {
        self.in_module(within, ident, space, place, How::default())
    }

    /// The first scope, and whether the prelude counts at the start.
    fn first_scope(&self, range: Range, place: &Place) -> (Scope, ModuleId) {
        let module = match range {
            Range::Module(_, module) | Range::ModuleAndCrates(_, module) => module,
            _ => self.around_items(place.module),
        };
        let first = match range {
            Range::All(Space::Macros) | Range::Macros(_) => Scope::Helpers(place.expansion),
            Range::Crates => Scope::CrateItems,
            _ => Scope::Explicit(module),
        };
        (first, module)
    }

    /// Enums and traits are no scopes for what stands in them.
    pub(super) fn around_items(&self, module: ModuleId) -> ModuleId {
        let data = self.module(module);
        match data.kind {
            ModuleKind::Enum | ModuleKind::Trait => data.parent.expect("it stands in a module"),
            _ => module,
        }
    }

    /// The scope after this one. The context changes when the search leaves a macro.
    fn next_scope(
        &mut self,
        scope: Scope,
        range: Range,
        start: ModuleId,
        place: &Place,
        way: &mut Way,
    ) -> Option<Scope> {
        let space = range.space();
        let is_module_only = matches!(range, Range::Module(..));
        let with_crates = matches!(range, Range::ModuleAndCrates(..));
        Some(match scope {
            Scope::Helpers(Expansion::ROOT) => Scope::EarlyHelpers,
            Scope::Helpers(expansion) => {
                let origin = self.contexts.origin(expansion);
                match origin.how {
                    // What a call or derive makes does not see them.
                    Some(Use::Call | Use::Derive) => Scope::EarlyHelpers,
                    _ => Scope::Helpers(origin.parent),
                }
            }
            Scope::EarlyHelpers => Scope::Rules(place.rules),
            Scope::Rules(rules) => match self.rules[rules.0 as usize] {
                Rules::Nothing => Scope::Explicit(start),
                Rules::Macro { before, .. } => Scope::Rules(before),
                Rules::Call(expansion) => Scope::Rules(self.call_site(expansion).place.rules),
            },
            Scope::Explicit(module) => Scope::Globs(module),
            Scope::Globs(_) if is_module_only => return None,
            Scope::Globs(_) if with_crates => {
                if space != Space::Types {
                    return None;
                }
                self.contexts.adjust(&mut way.context, Expansion::ROOT);
                Scope::CrateItems
            }
            Scope::Globs(module) => {
                way.uses_prelude = !self.module(module).no_prelude;
                way.is_fallback = false;
                if let Some(parent) = self.outside(module, way) {
                    Scope::Explicit(parent)
                } else {
                    self.contexts.adjust(&mut way.context, Expansion::ROOT);
                    match space {
                        Space::Types => Scope::CrateItems,
                        Space::Values => Scope::Prelude,
                        Space::Macros => Scope::MacroUse,
                    }
                }
            }
            Scope::MacroUse | Scope::Tools => Scope::Prelude,
            Scope::CrateItems => Scope::CrateFlags,
            Scope::CrateFlags if with_crates || range == Range::Crates => return None,
            Scope::CrateFlags => Scope::Tools,
            Scope::Prelude => match space {
                Space::Types => Scope::Primitives,
                Space::Values => return None,
                Space::Macros => Scope::Attributes,
            },
            Scope::Attributes | Scope::Primitives => return None,
        })
    }

    /// The module around this one, as far as names can be seen through it: from a block, and from what a `macro` wrote.
    pub(super) fn module_outside(&mut self, module: ModuleId, context: &mut Context) -> Option<ModuleId> {
        let data = self.module(module);
        let last = self.contexts.last(*context);
        if last != Expansion::ROOT && !self.contexts.is_inside(data.expansion, last) {
            let taken = self.contexts.take_last(context);
            return Some(self.home(taken));
        }
        if data.kind == ModuleKind::Block {
            return Some(self.around_items(data.parent.expect("a block stands in a module")));
        }
        None
    }

    /// The same for a lookup that also knows old derives.
    fn outside(&mut self, module: ModuleId, way: &mut Way) -> Option<ModuleId> {
        if let Some(outside) = self.module_outside(module, &mut way.context) {
            return Some(outside);
        }
        let data = self.module(module);
        let last = self.contexts.last(way.context);
        // Old derives make a module without `use super::*;` and still name things from outside of it.
        if way.is_late
            && data.expansion != Expansion::ROOT
            && let Some(parent) = data.parent
            && let around = self.module(parent).expansion
            && data.expansion != around
            && self.contexts.is_inside(data.expansion, around)
            && self.contexts.origin(data.expansion).how == Some(Use::Derive)
            && self.contexts.is_inside(around, last)
        {
            way.is_fallback = true;
            return Some(parent);
        }
        None
    }

    /// Skips calls that were expanded since, so that long chains are walked only once.
    fn follow(&mut self, rules: RulesId) -> Rules {
        let mut now = self.rules[rules.0 as usize];
        while let Rules::Call(expansion) = now
            && let Some(next) = self.call_site(expansion).rules
        {
            now = self.rules[next.0 as usize];
        }
        self.rules[rules.0 as usize] = now;
        now
    }

    /// Whether a call before this place can still make `macro_rules!`. A call that is done never becomes open again, so
    /// nobody has to pass it twice.
    fn has_open_call(&mut self, rules: RulesId) -> bool {
        let mut at = self.passed[rules.0 as usize];
        let is_open = loop {
            match self.follow(at) {
                Rules::Nothing => break false,
                Rules::Macro { before, .. } => at = self.passed[before.0 as usize],
                Rules::Call(_) => break true,
            }
        };
        self.passed[rules.0 as usize] = at;
        is_open
    }

    /// Looks a name up, from the inside to the outside.
    pub(super) fn find(&mut self, ident: Ident, range: Range, place: &Place, how: How) -> Result<DeclId, Miss> {
        self.find_key(self.key(ident), ident.context, range, place, how)
    }

    /// `written` is the context of the name with all calls.
    fn find_key(&mut self, key: Key, written: Context, range: Range, place: &Place, how: How) -> Result<DeclId, Miss> {
        if key.name.is_path_word() {
            return Err(Miss::Nothing);
        }
        let (mut scope, start) = self.first_scope(range, place);
        let mut way = Way {
            context: key.context,
            uses_prelude: !self.module(start).no_prelude,
            is_late: how.check.is_some_and(|check| check.is_late),
            is_fallback: false,
        };
        let mut miss = Miss::Nothing;
        // What was found, from the inside. The first is the answer, but if it is a weak one, which a glob or a macro made,
        // it must not hide another one.
        let mut found: Vec<(DeclId, Scope)> = Vec::new();
        let of_name = self.table.of_name(key.name);
        if matches!(scope, Scope::Helpers(_)) && !of_name.has_helper {
            scope = Scope::EarlyHelpers;
        }
        loop {
            if let Scope::Rules(rules) = scope
                && !of_name.has_rules
            {
                // Only a call that is not done could still make one.
                if self.has_open_call(rules) {
                    miss = Miss::NotYet;
                }
                scope = Scope::Explicit(start);
            }
            if self.is_visited(scope, range, place, way.uses_prelude, written) {
                let key = Key { name: key.name, context: way.context };
                // What is further outside is not used, so nobody has to say that it is private.
                let check = how.check.filter(|_| found.is_empty());
                match self.find_in(scope, key, written, range, place, way.uses_prelude, How { check, ..how }) {
                    Ok(decl) if range.matches(self.decl(decl).def) => {
                        if way.is_fallback {
                            self.lint(Lint::DeriveFallback, key.name);
                        }
                        let Some(check) = how.check.filter(|check| !check.is_late) else { return Ok(decl) };
                        self.compare_globs(decl, check, key.name);
                        if !found.is_empty()
                            && self.is_ambiguous(key, written, range, place, decl, scope, &found, check)
                        {
                            return Ok(found[0].0);
                        }
                        found.push((decl, scope));
                    }
                    Err(Next::Stop(why)) if found.is_empty() => return Err(why),
                    Err(Next::Stop(Miss::NotYet) | Next::Outside(Miss::NotYet)) => miss = Miss::NotYet,
                    _ => {}
                }
            }
            match self.next_scope(scope, range, start, place, &mut way) {
                Some(next) => scope = next,
                None => break,
            }
        }
        found.first().map(|&(decl, _)| decl).ok_or(miss)
    }

    fn is_visited(&mut self, scope: Scope, range: Range, place: &Place, uses_prelude: bool, written: Context) -> bool {
        match scope {
            // The derives of an item do not see each other's attributes.
            Scope::Helpers(expansion) => !(expansion == place.expansion && range == Range::Macros(Use::Derive)),
            Scope::Rules(rules) => {
                self.follow(rules);
                true
            }
            Scope::MacroUse => uses_prelude || self.is_2015(written),
            Scope::CrateItems | Scope::CrateFlags => {
                uses_prelude || matches!(range, Range::ModuleAndCrates(..) | Range::Crates)
            }
            Scope::Prelude => uses_prelude || range.space() == Space::Macros,
            _ => true,
        }
    }

    /// Looks a name up in one scope.
    #[expect(clippy::too_many_arguments, reason = "each scope needs some of them")]
    fn find_in(
        &mut self,
        scope: Scope,
        key: Key,
        written: Context,
        range: Range,
        place: &Place,
        uses_prelude: bool,
        how: How,
    ) -> Result<DeclId, Next> {
        let nothing = Next::Outside(Miss::Nothing);
        let space = range.space();
        let of = |decl: Option<DeclId>| decl.ok_or(Next::Outside(Miss::Nothing));
        match scope {
            Scope::Helpers(expansion) => {
                let site = self.calls.get(expansion.0 as usize).and_then(Option::as_ref);
                of(site.and_then(|site| site.helpers.iter().rfind(|known| known.0 == key)).map(|known| known.1))
            }
            Scope::EarlyHelpers => {
                let mut miss = Miss::Nothing;
                for path in how.derives {
                    match self.macro_at(path, Use::Derive, place, false, How { derives: &[], check: None, ..how }) {
                        Ok(def) if matches!(def.kind, DefKind::Macro(_)) => {
                            if self.world.helpers(def).contains(&key.name) {
                                return Ok(self.of_language(Def { kind: DefKind::EarlyHelper, number: 0 }));
                            }
                        }
                        Ok(_) | Err(Miss::Nothing) => {}
                        Err(Miss::NotYet) => miss = Miss::NotYet,
                    }
                }
                Err(Next::Outside(miss))
            }
            Scope::Rules(rules) => match self.rules[rules.0 as usize] {
                Rules::Macro { key: known, decl, .. } if known == key => Ok(decl),
                Rules::Call(_) => Err(Next::Outside(Miss::NotYet)),
                _ => Err(nothing),
            },
            Scope::Explicit(module) | Scope::Globs(module) => {
                let is_restricted = !matches!(range, Range::Module(..));
                // Names in the module itself are seen from where the search started, all others from there.
                let from = match range {
                    Range::Module(..) | Range::ModuleAndCrates(..) => place.module,
                    _ => module,
                };
                let place = &Place { module: from, ..*place };
                if matches!(scope, Scope::Explicit(_)) {
                    self.explicit(module, key, space, place, is_restricted, how)
                } else if self.module(module).is_local {
                    self.globs(module, key, written, space, place, is_restricted, how)
                } else {
                    // What globs bring into modules of other crates counts as explicit.
                    Err(nothing)
                }
            }
            Scope::MacroUse => {
                let is_sure = self.module(ModuleId::ROOT).open_calls == 0;
                self.table.of_name(key.name).macro_use.ok_or(Next::Outside(Miss::unless(is_sure)))
            }
            Scope::Attributes => of(self.table.of_name(key.name).attribute),
            Scope::CrateItems => {
                let is_sure = self.module(ModuleId::ROOT).open_calls == 0;
                let item = self.crates.get(&key).and_then(|known| known.item);
                if let (Some((decl, _)), Some(_)) = (item, how.check) {
                    self.note_use(decl, key);
                }
                item.map(|(decl, _)| decl).ok_or(Next::Outside(Miss::unless(is_sure)))
            }
            Scope::CrateFlags => {
                let found = self.crate_by_flag(key);
                // An error is said once, and then the name counts as known.
                let is_flag = self.crates.get(&key).is_some_and(|known| known.flag.is_some());
                of(found.or((is_flag && how.check.is_some()).then_some(self.nothing)))
            }
            Scope::Tools => of(self.tools.get(&key).copied()),
            Scope::Prelude => {
                let Some(prelude) = self.prelude else { return Err(nothing) };
                let how = How { check: None, ..how };
                let found = self.find_key(key, written, Range::Module(space, prelude), place, how);
                // The macros of the compiler are there even without a prelude.
                let is_there = |names: &mut Self, decl| {
                    let def = names.decl(decl).def;
                    uses_prelude || matches!(def.kind, DefKind::Macro(_)) && names.world.builtin(def).is_some()
                };
                match found {
                    Ok(decl) if is_there(self, decl) => Ok(decl),
                    _ => Err(nothing),
                }
            }
            Scope::Primitives => of(self.table.of_name(key.name).primitive),
        }
    }

    /// The crate that `--extern` has for this name.
    pub(super) fn crate_by_flag(&mut self, key: Key) -> Option<DeclId> {
        let known = self.crates.get(&key)?;
        let found = match known.flag? {
            Found::Known(found) => found,
            Found::NotYet if known.is_open => {
                Some(self.of_language(Def { kind: DefKind::OpenCrate, number: key.name.0 }))
            }
            Found::NotYet => self.world.crate_named(key.name).map(|def| self.of_language(def)),
        };
        self.crates.get_mut(&key).expect("it was there").flag = Some(Found::Known(found));
        found
    }

    pub(super) fn slot(module: ModuleId, key: Key, space: Space) -> Slot {
        Slot { module, key, space, number: 0 }
    }

    /// Looks among the items and single imports of a module.
    fn explicit(
        &mut self,
        module: ModuleId,
        key: Key,
        space: Space,
        place: &Place,
        is_restricted: bool,
        how: How,
    ) -> Result<DeclId, Next> {
        let slot = Self::slot(module, key, space);
        let (entry, decl) = if self.module(module).is_local {
            self.bring(key.name);
            let entry = self.table.get(slot);
            (entry, entry.and_then(|entry| self.table.entry(entry).explicit))
        } else {
            (None, self.foreign(module, key, space))
        };
        let decl = decl.filter(|&decl| Some(decl) != how.but_not);
        if let Some(check) = how.check {
            return self.checked(decl, key, place, is_restricted, check);
        }
        if let Some(decl) = decl {
            // Nothing hides it.
            return if self.can_see(self.vis(decl), place.module) { Ok(decl) } else { Err(Next::Stop(Miss::Nothing)) };
        }
        if let Some(entry) = entry {
            if self.running.contains(&slot) {
                return Err(Next::Outside(Miss::Nothing));
            }
            self.running.push(slot);
            let can_come = self.can_single_import(entry, None, space, place, how);
            self.running.pop();
            if can_come {
                return Err(Next::Stop(Miss::NotYet));
            }
        }
        Err(Next::Outside(Miss::unless(self.module(module).open_calls == 0)))
    }

    /// Looks among what globs bring into a module.
    #[expect(clippy::too_many_arguments, reason = "they are those of the search")]
    fn globs(
        &mut self,
        module: ModuleId,
        key: Key,
        written: Context,
        space: Space,
        place: &Place,
        is_restricted: bool,
        how: How,
    ) -> Result<DeclId, Next> {
        self.bring(key.name);
        let slot = Self::slot(module, key, space);
        let entry = self.table.get(slot);
        let decl = entry.and_then(|entry| self.table.entry(entry).glob).filter(|&decl| Some(decl) != how.but_not);
        if let Some(check) = how.check {
            return self.checked(decl, key, place, is_restricted, check);
        }
        if self.running.contains(&slot) {
            return Err(Next::Outside(Miss::Nothing));
        }
        self.running.push(slot);
        let found = self.globs_unless_running(module, key, written, space, place, is_restricted, how, decl);
        self.running.pop();
        found
    }

    #[expect(clippy::too_many_arguments, reason = "they are those of the search")]
    fn globs_unless_running(
        &mut self,
        module: ModuleId,
        key: Key,
        written: Context,
        space: Space,
        place: &Place,
        is_restricted: bool,
        how: How,
        decl: Option<DeclId>,
    ) -> Result<DeclId, Next> {
        if let Some(entry) = self.table.get(Self::slot(module, key, space))
            && self.can_single_import(entry, decl, space, place, how)
        {
            return Err(Next::Stop(Miss::NotYet));
        }
        if let Some(decl) = decl {
            // Macros cannot make a name that hides this one where they would be wrong, so nobody has to wait for them.
            // For macros themselves that is no rule, but waiting would stop too much.
            if space != Space::Macros && !is_restricted && !self.is_final(decl) {
                return Err(Next::Stop(Miss::NotYet));
            }
            return if self.can_see(self.vis(decl), place.module) { Ok(decl) } else { Err(Next::Stop(Miss::Nothing)) };
        }
        if self.module(module).open_calls > 0 {
            return Err(Next::Outside(Miss::NotYet));
        }
        for at in 0..self.module(module).globs.len() {
            let id = self.module(module).globs[at];
            let glob = self.import(id);
            let (importer, context) = (glob.place.module, glob.context);
            if how.without == Some(id) || !self.can_see(glob.vis, place.module) {
                continue;
            }
            let source = match glob.within {
                Some(Within::Module(source)) => source,
                Some(_) => continue,
                None => return Err(Next::Outside(Miss::NotYet)),
            };
            let mut key = key;
            // rustc asks for the module with the glob in it here, and not for the one that is imported.
            let made_by = self.module(source).expansion;
            let from = match self.contexts.adjust_for_glob(&mut key.context, made_by, context) {
                Some(Some(taken)) => self.home(taken),
                Some(None) => place.module,
                None => continue,
            };
            let how = How { check: None, ..how };
            let place = Place { module: from, ..*place };
            match self.find_key(key, written, Range::Module(space, source), &place, how) {
                Err(Miss::Nothing) => {}
                Ok(decl) if !self.can_see(self.vis(decl), importer) => {}
                Ok(_) | Err(Miss::NotYet) => return Err(Next::Outside(Miss::NotYet)),
            }
        }
        Err(Next::Outside(Miss::Nothing))
    }

    /// Whether no call can still hide it.
    fn is_final(&self, mut decl: DeclId) -> bool {
        while let Some((import, source)) = self.decl(decl).import
            && let import = self.import(import)
            && matches!(import.kind, ImportKind::Glob)
        {
            if self.module(import.place.module).open_calls > 0 {
                return false;
            }
            decl = source;
        }
        true
    }

    /// Whether an import by name that is not done may still declare the name.
    fn can_single_import(
        &mut self,
        entry: super::EntryId,
        glob: Option<DeclId>,
        space: Space,
        place: &Place,
        how: How,
    ) -> bool {
        for at in 0..self.table.entry(entry).singles.len() {
            let (id, explicit) = (self.table.entry(entry).singles[at], self.table.entry(entry).explicit);
            let is_of = |names: &Self, decl: Option<DeclId>| {
                decl.and_then(|decl| names.decl(decl).import).is_some_and(|(import, _)| import == id)
            };
            // It has declared it already, or does not count.
            if is_of(self, explicit) || how.without == Some(id) || is_of(self, how.but_not) {
                continue;
            }
            let import = self.import(id);
            let (within, place_of_import, found) = (import.within, import.place, import.found);
            if !self.can_see(import.vis, place.module) {
                continue;
            }
            let Some(within) = within else { return true };
            let ImportKind::Single { source, target } = import.kind else { unreachable!("only those are entered") };
            if source != target {
                let is_nothing = |found: Found| matches!(found, Found::NotYet | Found::Known(None));
                if found.into_iter().all(is_nothing) || is_nothing(found[space as usize]) && glob.is_some() {
                    return true;
                }
            }
            let how = How { check: None, without: None, ..how };
            match self.in_module(within, source, space, &place_of_import, how) {
                Err(Miss::Nothing) => {}
                Ok(decl) if !self.can_see(self.vis(decl), place_of_import.module) => {}
                Ok(_) | Err(Miss::NotYet) => return true,
            }
        }
        false
    }

    /// What a lookup says when everything is expanded.
    fn checked(
        &mut self,
        decl: Option<DeclId>,
        key: Key,
        place: &Place,
        is_restricted: bool,
        check: Check,
    ) -> Result<DeclId, Next> {
        let Some(decl) = decl else { return Err(Next::Outside(Miss::Nothing)) };
        if !self.can_see(self.vis(decl), place.module) {
            if !check.says_private {
                return Err(Next::Stop(Miss::Nothing));
            }
            self.fault(What::Private, key.name);
        }
        // A macro that a macro made with `#[macro_export]` cannot be named by its path. That is a lint, but one that stops
        // the crate unless somebody turned it off.
        if !is_restricted
            && let &super::Decl { import: Some((import, _)), expansion, .. } = self.decl(decl)
            && expansion != Expansion::ROOT
            && matches!(self.import(import).kind, ImportKind::MacroExport)
        {
            self.lint(Lint::MacroByPath, key.name);
        }
        self.note_use(decl, key);
        Ok(decl)
    }

    /// Some things are allowed as long as nobody uses the name.
    pub(super) fn note_use(&mut self, mut decl: DeclId, key: Key) {
        loop {
            let data = self.decl(decl);
            let next = data.import;
            match data.rival {
                Some((_, false)) => self.fault(What::Ambiguous, key.name),
                Some((_, true)) => self.lint(Lint::AmbiguousGlobs, key.name),
                None => {}
            }
            let Some((import, source)) = next else { return };
            if matches!(self.import(import).kind, ImportKind::MacroUse { is_private: true }) && !self.is_in_prelude(key)
            {
                self.lint(Lint::PrivateMacro, key.name);
            }
            decl = source;
        }
    }

    /// Whether the prelude has a macro with this name.
    fn is_in_prelude(&mut self, key: Key) -> bool {
        let Some(prelude) = self.prelude else { return false };
        let place = Place { module: ModuleId::EMPTY, expansion: Expansion::ROOT, rules: RulesId(0) };
        let name = Ident { name: key.name, context: key.context };
        self.lookup_in(Within::Module(prelude), name, Space::Macros, &place).is_ok()
    }

    /// Notes if globs bring the same thing with different visibility, so that it matters which one counts.
    fn compare_globs(&mut self, decl: DeclId, check: Check, name: Name) {
        let Some(import) = check.import else { return };
        if self.import_vis(decl, import, false) != self.import_vis(decl, import, true) {
            self.lint(Lint::AmbiguousVis, name);
        }
    }

    /// Whether the answer from further inside may not hide this one.
    #[expect(clippy::too_many_arguments, reason = "they are those of the search")]
    fn is_ambiguous(
        &mut self,
        key: Key,
        written: Context,
        range: Range,
        place: &Place,
        decl: DeclId,
        scope: Scope,
        found: &[(DeclId, Scope)],
        check: Check,
    ) -> bool {
        let (inner, inner_scope) = found[0];
        let (def, inner_def) = (self.decl(decl).def, self.decl(inner).def);
        let is_lint = def == inner_def;
        if is_lint {
            let Some(import) = check.import else { return false };
            if self.import_vis(decl, import, false) == self.import_vis(inner, import, false) {
                return false;
            }
        }
        let module_only = matches!(range, Range::Module(..));
        let is_module = |scope| matches!(scope, Scope::Explicit(_) | Scope::Globs(_));
        let is_builtin = |def: Def| def.kind == DefKind::Builtin;
        let same_module = match (inner_scope, scope) {
            (Scope::Explicit(a), Scope::Globs(b)) => a == b,
            _ => false,
        };
        let is_wrong = is_builtin(inner_def)
            || is_builtin(def)
            || inner_def.kind == DefKind::EarlyHelper
            || matches!(inner_scope, Scope::Rules(_)) && is_module(scope) && !self.is_same_macro_place(inner, decl)
            || self.is_glob(inner)
            || !module_only && self.may_come_later(inner, place.expansion, decl)
            || self.decl(inner).expansion != Expansion::ROOT
                && (!module_only || range.space() == Space::Macros)
                && same_module;
        if !is_wrong {
            return false;
        }
        // Two exceptions of rustc for old code: the answer stays, but another lookup may find something else.
        let is_flag = scope == Scope::CrateFlags
            && found[1..].iter().any(|&(other, scope)| scope == Scope::CrateItems && other != inner);
        let is_glob_of_same = match scope {
            Scope::Globs(module) => found[1..].iter().any(|&(_, scope)| scope == Scope::Explicit(module)),
            _ => false,
        };
        if is_flag || is_glob_of_same {
            self.may_change = true;
            return false;
        }
        // `panic!` of `core` and of `std` do nearly the same.
        let is_panic = key.name == Name::PANIC
            && scope == Scope::Prelude
            && matches!(inner_scope, Scope::Globs(_))
            && self.contexts.hygiene.edition(written) <= crate::lex::Edition::E2024
            && self.is_other_panic(def, inner_def);
        if is_lint {
            self.lint(Lint::AmbiguousVis, key.name);
        } else if is_panic {
            self.lint(Lint::AmbiguousPanic, key.name);
        } else {
            self.fault(What::Ambiguous, key.name);
        }
        true
    }

    fn is_other_panic(&mut self, a: Def, b: Def) -> bool {
        let mut names = [a, b].map(|def| match def.kind {
            DefKind::Macro(_) => self.world.builtin(def),
            _ => None,
        });
        names.sort();
        names == [Some(Name::CORE_PANIC), Some(Name::STD_PANIC)]
    }

    /// `macro_rules!` and a macro with a path may have the same name if the first stands in the module of the second.
    fn is_same_macro_place(&self, rules: DeclId, other: DeclId) -> bool {
        let modules = [rules, other].map(|decl| self.decl(decl).module.expect("both are declared in modules"));
        let [mut inner, outer] = modules;
        if self.module(inner).nearest != self.module(outer).nearest {
            return false;
        }
        loop {
            if inner == outer {
                return true;
            }
            match self.module(inner).parent {
                Some(parent) => inner = parent,
                None => return false,
            }
        }
    }

    /// Whether `inner` can come from a later call than the lookup and `outer`.
    fn may_come_later(&self, inner: DeclId, lookup: Expansion, outer: DeclId) -> bool {
        let made_by = self.decl(inner).expansion;
        let outer = self.decl(outer).expansion;
        !(self.contexts.is_inside(outer, made_by) || self.contexts.is_inside(lookup, made_by))
    }

    /// The module that `self` stands for in this context.
    fn own_module(&mut self, context: &mut Context, module: ModuleId) -> ModuleId {
        let mut module = self.module(module).nearest;
        while self.module(module).context != *context {
            let parent = match self.module(module).parent {
                Some(parent) => parent,
                None => {
                    let taken = self.contexts.take_last(context);
                    self.home(taken)
                }
            };
            module = self.module(parent).nearest;
        }
        module
    }

    fn module_above(&mut self, ident: Ident, module: Option<ModuleId>, place: &Place) -> Option<ModuleId> {
        let mut context = self.contexts.hygiene.of_macros(ident.context);
        let module = module.unwrap_or_else(|| self.own_module(&mut context, place.module));
        let parent = self.module(module).parent?;
        Some(self.own_module(&mut context, parent))
    }

    /// The root of the crate that `crate`, `$crate` or `::` names.
    /// The crate that `$crate` means.
    pub(crate) fn dollar_crate(&mut self, context: Context) -> Def {
        let root = self.crate_root(Ident { name: Name::DOLLAR_CRATE, context });
        self.def_of(root)
    }

    fn crate_root(&mut self, ident: Ident) -> ModuleId {
        let hygiene = &self.contexts.hygiene;
        let taken = if ident.name == Name::DOLLAR_CRATE {
            let mut marks = Vec::new();
            let mut rest = hygiene.of_macro_rules(ident.context);
            while let Some((parent, expansion, how)) = hygiene.without_last(rest) {
                marks.push((expansion, how));
                rest = parent;
            }
            // From the end, first all calls of a `macro`, then all of `macro_rules!` behind those. The last of them counts.
            use crate::hygiene::Transparency::{Opaque, SemiOpaque};
            let opaque = marks.iter().take_while(|mark| mark.1 == Opaque).count();
            let semi = marks[opaque..].iter().take_while(|mark| mark.1 == SemiOpaque).count();
            marks[..opaque + semi].last().map(|mark| mark.0)
        } else {
            let mut context = hygiene.of_macros(ident.context);
            self.contexts.adjust(&mut context, Expansion::ROOT)
        };
        let Some(taken) = taken else { return ModuleId::ROOT };
        let mut module = self.home(taken);
        while let Some(parent) = self.module(module).parent {
            module = parent;
        }
        if self.module(module).is_local { ModuleId::ROOT } else { module }
    }

    /// The module where the names that a call writes are looked up.
    pub(super) fn home(&mut self, expansion: Expansion) -> ModuleId {
        match self.contexts.origin(expansion).home {
            super::Home::Module(module) => module,
            super::Home::Macro(def) => self.home_of(def),
        }
    }

    pub(super) fn home_of(&mut self, of_macro: Def) -> ModuleId {
        if let Some(&home) = self.homes.get(&of_macro.number) {
            return home;
        }
        let home = self.world.home_of(of_macro);
        let home = self.module_of(home);
        self.homes.insert(of_macro.number, home);
        home
    }

    /// What `self` and the like stand for. Whoever imports that can show it to no more than can see the module.
    fn module_decl(&mut self, module: ModuleId) -> DeclId {
        let &Module { def, vis, parent, expansion, is_local, .. } = self.module(module);
        self.add_decl(def, vis, parent, if is_local { expansion } else { Expansion::ROOT })
    }

    /// Looks up a name behind `::`, or the first one of a path.
    pub(super) fn in_module(
        &mut self,
        within: Within,
        ident: Ident,
        space: Space,
        place: &Place,
        how: How,
    ) -> Result<DeclId, Miss> {
        let is_type = space == Space::Types;
        match within {
            Within::Module(module) => {
                if is_type && ident.name == Name::SELF {
                    return Ok(self.module_decl(module));
                }
                if is_type
                    && ident.name == Name::SUPER
                    && let Some(module) = self.module_above(ident, Some(module), place)
                {
                    return Ok(self.module_decl(module));
                }
                let mut key = self.key(ident);
                let made_by = self.module(module).expansion;
                let from = match self.contexts.adjust(&mut key.context, made_by) {
                    Some(taken) => self.home(taken),
                    None => place.module,
                };
                let place = Place { module: from, ..*place };
                self.find_key(key, ident.context, Range::Module(space, module), &place, how)
            }
            Within::OpenCrate(name) => {
                if !is_type {
                    return Err(Miss::Nothing);
                }
                if ident.name == Name::SELF {
                    return Ok(self.of_language(Def { kind: DefKind::OpenCrate, number: name.0 }));
                }
                let name = self.world.joined(name, ident.name);
                self.crate_by_flag(Key { name, context: Context::ROOT }).ok_or(Miss::Nothing)
            }
            Within::ModuleAndCrates(module) => self.find(ident, Range::ModuleAndCrates(space, module), place, how),
            Within::Crates => {
                if !is_type {
                    return Err(Miss::Nothing);
                }
                let mut key = self.key(ident);
                self.contexts.adjust(&mut key.context, Expansion::ROOT);
                self.find_key(key, ident.context, Range::Crates, place, how)
            }
            Within::Here => {
                if is_type {
                    let mut context = self.contexts.hygiene.of_macros(ident.context);
                    let module = match ident.name {
                        Name::SELF => Some(self.own_module(&mut context, place.module)),
                        Name::SUPER => self.module_above(ident, None, place),
                        Name::CRATE | Name::DOLLAR_CRATE => Some(self.crate_root(ident)),
                        _ if self.is_crate_root(ident) => Some(self.crate_root(ident)),
                        _ => None,
                    };
                    if let Some(module) = module {
                        return Ok(self.module_decl(module));
                    }
                }
                self.find(ident, Range::All(space), place, how)
            }
        }
    }

    /// What a path stands for. Without a space it is the part of an import before the last name.
    pub(super) fn path(&mut self, path: &[Ident], space: Option<Space>, place: &Place, how: How) -> Path {
        self.path_from(path, space, place, how, None)
    }

    /// The same, where the caller has looked up the first name already, unless it is a word of the language.
    pub(super) fn path_from(
        &mut self,
        path: &[Ident],
        space: Option<Space>,
        place: &Place,
        how: How,
        first: Option<Result<DeclId, Miss>>,
    ) -> Path {
        let mut module: Option<Within> = None;
        let mut may_go_up = true;
        for (at, &ident) in path.iter().enumerate() {
            let is_last = at + 1 == path.len();
            let here = if is_last { space.unwrap_or(Space::Types) } else { Space::Types };
            let missing = Path::Missing { is_last: false };
            may_go_up &= here == Space::Types && matches!(ident.name, Name::SELF | Name::SUPER);
            if here == Space::Types {
                if may_go_up && ident.name == Name::SUPER {
                    let above = match module {
                        _ if at == 0 => self.module_above(ident, None, place),
                        Some(Within::Module(module)) => self.module_above(ident, Some(module), place),
                        _ => None,
                    };
                    let Some(above) = above else { return missing };
                    module = Some(Within::Module(above));
                    continue;
                }
                let start = match ident.name {
                    _ if at != 0 => None,
                    Name::SELF => {
                        let mut context = self.contexts.hygiene.of_macros(ident.context);
                        Some(Within::Module(self.own_module(&mut context, place.module)))
                    }
                    Name::ROOT if !self.is_2015(ident.context) => Some(Within::Crates),
                    Name::ROOT if self.edition != crate::lex::Edition::E2015 => {
                        Some(Within::ModuleAndCrates(self.crate_root(ident)))
                    }
                    Name::ROOT | Name::CRATE | Name::DOLLAR_CRATE => Some(Within::Module(self.crate_root(ident))),
                    _ => None,
                };
                if start.is_some() {
                    module = start;
                    continue;
                }
            }
            if ident.name.is_path_word() && at != 0 && !(is_last && ident.name == Name::SELF) {
                return missing;
            }
            let found = match (module, first) {
                (Some(module), _) => self.in_module(module, ident, here, place, how),
                (None, Some(first)) => first,
                (None, None) => self.find(ident, Range::All(here), place, how),
            };
            let decl = match found {
                Ok(decl) => decl,
                Err(Miss::NotYet) if how.check.is_none() => return Path::NotYet,
                Err(_) => {
                    // A name behind an enum or trait may be found by its type.
                    if let Some(Within::Module(module)) = module
                        && space.is_some()
                        && self.module(module).kind != ModuleKind::Module
                    {
                        return Path::Def(self.module(module).def, path.len() - at);
                    }
                    return Path::Missing { is_last };
                }
            };
            let def = self.decl(decl).def;
            // Types can have names behind them that are found later.
            let is_type = space != Some(Space::Macros) && def.kind.is_type();
            module = Some(match def.kind {
                DefKind::OpenCrate => Within::OpenCrate(Name(def.number)),
                _ if def.has_names() => Within::Module(self.module_of(def)),
                DefKind::Tool if !is_last && space.is_some() => {
                    return Path::Def(Def { kind: DefKind::OfTool, number: 0 }, 0);
                }
                DefKind::Error => return Path::Def(def, 0),
                _ if space.is_some() && (is_last || is_type) => return Path::Def(def, path.len() - at - 1),
                _ => return Path::Missing { is_last },
            });
        }
        Path::Module(module.unwrap_or(Within::Here))
    }

    /// What stands in a trait under a name, no matter who can see it.
    pub(super) fn member_of(&mut self, of_trait: ModuleId, name: Ident, space: Space) -> Option<Def> {
        let mut key = self.key(name);
        let made_by = self.module(of_trait).expansion;
        self.contexts.adjust(&mut key.context, made_by);
        let decl = if self.module(of_trait).is_local {
            self.table.get(Self::slot(of_trait, key, space)).and_then(|entry| self.table.entry(entry).best())
        } else {
            self.foreign(of_trait, key, space)
        };
        decl.map(|decl| self.decl(decl).def)
    }

    /// `u8` and the like, whatever else has this name.
    pub(super) fn primitive(&self, name: Name) -> Option<Def> {
        self.table.of_name(name).primitive.map(|decl| self.decl(decl).def)
    }

    /// The visibility that an import gives to what it imports.
    pub(super) fn import_vis(&self, decl: DeclId, import: ImportId, is_least: bool) -> Vis {
        let vis = if is_least { self.least_vis(decl) } else { self.vis(decl) };
        let import = self.import(import);
        // An import cannot show more than there is. If it should, that is an error or a lint later.
        if self.compare(vis, import.vis) == Some(std::cmp::Ordering::Less)
            && self.can_see(vis, import.place.module)
            && !self.is_private_crate(decl, import)
        {
            vis
        } else {
            import.vis
        }
    }

    /// `pub use a;` for a private `extern crate a;` is only a lint.
    pub(super) fn is_private_crate(&self, decl: DeclId, import: &super::Import) -> bool {
        matches!(import.kind, ImportKind::Single { .. })
            && import.vis == Vis::Public
            && self.decl(decl).import.is_some_and(|(import, _)| matches!(self.import(import).kind, ImportKind::Crate))
    }
}

impl Range {
    fn space(self) -> Space {
        match self {
            Range::All(space) | Range::Module(space, _) | Range::ModuleAndCrates(space, _) => space,
            Range::Crates => Space::Types,
            Range::Macros(_) => Space::Macros,
        }
    }

    /// A macro that is called in another way does not count.
    fn matches(self, def: Def) -> bool {
        match (self, def.uses()) {
            (Range::Macros(how), Some(uses)) => uses.hides(how),
            _ => true,
        }
    }
}
