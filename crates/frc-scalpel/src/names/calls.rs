//! Which macro a call means.

use super::lookup::{How, Miss, Path, Range};
use super::{
    CallSite, DeclId, Def, DefKind, Expansion, Ident, Lint, ModuleId, Name, Names, Place, RulesId, Space, Use, What,
    Within, World, put,
};

/// What a call means.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Answer {
    /// A macro, or an attribute that is none.
    Found(Def),
    /// Another call or an import has to be done first.
    NotYet,
    /// Nothing that can be called like this. There is a fault, or there will be one at the end.
    Nothing,
}

/// A macro that was looked up, to be looked up again at the end.
pub(super) struct MacroCheck {
    pub path: Vec<Ident>,
    pub how: Use,
    pub place: Place,
    pub derives: Vec<Vec<Ident>>,
    pub found: Option<Def>,
    /// Where it was found, if the path is only a name.
    pub decl: Option<DeclId>,
}

#[derive(Default)]
pub(super) struct Checks {
    pub macros: Vec<MacroCheck>,
    /// The attributes of the compiler that the crate uses.
    pub attributes: Vec<(Ident, Place)>,
}

impl<W: World> Names<W> {
    /// The place of a call. One that another macro expands for itself stands where that one stands.
    fn place_of(&mut self, call: Expansion, eager: Expansion) -> Place {
        if let Some(Some(site)) = self.calls.get(call.0 as usize) {
            return site.place;
        }
        let &CallSite { place, in_attribute, .. } = self.call_site(eager);
        put(&mut self.calls, call.0, CallSite { in_attribute, ..CallSite::new(place, false) });
        place
    }

    /// Finds the macro of a call. `eager` is the call itself, or the one that wants its arguments expanded. `derives` are
    /// the derives that stand behind an attribute. With `force`, what is not found now counts as not there.
    pub fn resolve_macro(
        &mut self,
        call: Expansion,
        eager: Expansion,
        path: &[Ident],
        how: Use,
        derives: &[Vec<Ident>],
        force: bool,
    ) -> Answer {
        let place = self.place_of(call, eager);
        let found = self.macro_at(path, how, &place, force, How { derives, ..How::default() });
        if let (&[first, .., last], Ok(Def { kind: DefKind::Macro(_), .. })) = (path, found)
            && matches!(how, Use::Attribute | Use::Mark)
            && self.tools.contains_key(&self.key(first))
        {
            // `#[tool::name]` belongs to the tool, so there may be no macro with this path.
            self.fault(What::Macro, last.name);
        }
        if let (&[.., last], Ok(def)) = (path, found)
            && self.procedural.contains(&def)
        {
            self.fault(What::Macro, last.name);
        }
        match found {
            Err(Miss::NotYet) => Answer::NotYet,
            Err(Miss::Nothing) => Answer::Nothing,
            Ok(def)
                if def.uses().is_some_and(|uses| uses.has(how))
                    && !(how == Use::Mark && matches!(def.kind, DefKind::Macro(_))) =>
            {
                if let (&[name], true) = (path, self.call_site(call).in_attribute) {
                    self.check_scope(name, &place, def);
                }
                Answer::Found(def)
            }
            Ok(_) => {
                self.fault(What::Macro, path.last().map_or(Name::ROOT, |last| last.name));
                Answer::Nothing
            }
        }
    }

    /// Finds the macros of `#[derive(…)]`. The answer is `None` as long as one of them is not known. From then on, the
    /// attributes that belong to them can be used on the item.
    pub fn resolve_derives(&mut self, call: Expansion, paths: &[Vec<Ident>], force: bool) -> Option<Vec<Option<Def>>> {
        let place = self.call_site(call).place;
        for (at, path) in paths.iter().enumerate() {
            let site = self.calls[call.0 as usize].as_mut().expect("its place was looked up");
            site.derives.resize(paths.len(), None);
            if site.derives[at].is_none() {
                let found = match self.macro_at(path, Use::Derive, &place, force, How::default()) {
                    Ok(def) => Some(def),
                    Err(Miss::Nothing) => None,
                    Err(Miss::NotYet) => return None,
                };
                self.calls[call.0 as usize].as_mut().expect("it was there").derives[at] = Some(found);
            }
        }
        let found: Vec<Option<Def>> = self.call_site(call).derives.iter().map(|&found| found.flatten()).collect();
        let mut helpers = Vec::new();
        for (path, &def) in paths.iter().zip(&found) {
            let (Some(last), Some(def)) = (path.last(), def) else { continue };
            if !matches!(def.kind, DefKind::Macro(_)) {
                continue;
            }
            for name in self.world.helpers(def) {
                let key = self.key(Ident { name, context: last.context });
                let decl = self.of_language(Def { kind: DefKind::Helper, number: 0 });
                self.decl_mut(decl).expansion = call;
                self.table.of_name_mut(name).has_helper = true;
                helpers.push((key, decl));
            }
        }
        self.calls[call.0 as usize].as_mut().expect("it was there").helpers = helpers;
        Some(found)
    }

    /// Whether there is something with this path, for `#[cfg_accessible(…)]`. `None` if that is not known yet.
    pub fn is_there(&mut self, call: Expansion, path: &[Ident], spaces: &[Space]) -> Option<bool> {
        let place = self.call_site(call).place;
        let mut is_sure = true;
        for &space in spaces {
            match self.path(path, Some(space), &place, How::default()) {
                Path::Module(Within::Module(_)) | Path::Def(_, 0) => return Some(true),
                Path::Missing { is_last: true } => {}
                Path::NotYet => is_sure = false,
                Path::Module(_) | Path::Def(..) | Path::Missing { is_last: false } => {
                    self.fault(What::Path, Name::ROOT);
                    return Some(false);
                }
            }
        }
        is_sure.then_some(false)
    }

    /// Finds a macro, and notes that it was looked up.
    pub(super) fn macro_at(
        &mut self,
        path: &[Ident],
        how: Use,
        place: &Place,
        force: bool,
        lookup: How,
    ) -> Result<Def, Miss> {
        let &[first, ..] = path else { return Err(Miss::Nothing) };
        let mut path = path.to_vec();
        let written_by = self.contexts.last(first.context);
        if how == Use::Call && path.len() == 1 && self.contexts.origin(written_by).is_local_inside {
            path.insert(0, Ident { name: Name::DOLLAR_CRATE, ..first });
        }
        let mut is_imported = true;
        let mut found_at = None;
        let found = if path.len() > 1 {
            match self.path(&path, Some(Space::Macros), place, How { derives: &[], ..lookup }) {
                Path::Def(def, 0) => Ok(def),
                Path::NotYet => Err(Miss::NotYet),
                _ => Err(Miss::Nothing),
            }
        } else {
            self.find(first, Range::Macros(how), place, How { without: None, ..lookup }).map(|decl| {
                found_at = Some(decl);
                let decl = self.decl(decl);
                is_imported = decl.import.is_some();
                decl.def
            })
        };
        let found = match found {
            Err(Miss::NotYet) if !force => return Err(Miss::NotYet),
            Err(_) => None,
            Ok(def) => Some(def),
        };
        if is_imported
            && let Some(def) = found
            && matches!(def.kind, DefKind::Builtin | DefKind::Helper | DefKind::EarlyHelper)
        {
            // Attributes that are no macros cannot be imported.
            self.fault(What::Macro, first.name);
        }
        let derives = lookup.derives.to_vec();
        self.checks.macros.push(MacroCheck { path, how, place: *place, derives, found, decl: found_at });
        found.ok_or(Miss::Nothing)
    }

    /// `#![doc = a!()]` stands before the `macro_rules! a` that it finds in the module.
    fn check_scope(&mut self, name: Ident, place: &Place, found: Def) {
        let is_rules = |names: &Self, decl| {
            let decl = names.decl(decl);
            decl.def == found && decl.import.is_none()
        };
        let Some(check) = self.checks.macros.last() else { return };
        let is_inside = |home: &ModuleId| self.is_in(self.module(*home).nearest, self.module(place.module).nearest);
        if !check.decl.is_some_and(|decl| is_rules(self, decl)) || !self.homes.get(&found.number).is_some_and(is_inside)
        {
            return;
        }
        let place = Place { rules: RulesId(0), ..*place };
        match self.find(name, Range::Macros(Use::Call), &place, How::default()) {
            Ok(decl) if self.decl(decl).def == found => {}
            _ => self.lint(Lint::MacroOutside, name.name),
        }
    }

    /// Notes something that is an error unless the crate allows it.
    pub(super) fn lint(&mut self, lint: Lint, name: Name) {
        self.lints.push((lint, name));
    }
}

impl CallSite {
    pub(super) fn new(place: Place, declares: bool) -> CallSite {
        let (helpers, derives) = (Vec::new(), Vec::new());
        CallSite { place, declares, in_attribute: false, rules: None, helpers, derives }
    }
}
