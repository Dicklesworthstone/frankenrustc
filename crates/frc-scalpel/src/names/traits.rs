//! The traits that `a.b()` and `a::b` can use at a place (plan §9.11).
//!
//! Only types decide which member `b` is, so that is found later. But whether a trait is in scope has nothing to do with
//! types. Here are all traits that can be seen, under whatever name, and that have a value with the name `b`. The rules are
//! those of `traits_in_scope` in `rustc_resolve/src/lib.rs` at 6f5af70d5 (MIT or Apache-2.0).

use std::collections::HashMap;

use super::{Def, DefKind, Ident, ModuleId, Name, Names, Place, Scopes, Space, World, is_trait};
use crate::hygiene::Context;

/// What was found so far. Most places of a module ask for the same names.
pub(super) struct Traits {
    /// Whether all traits are there that globs bring.
    is_complete: bool,
    /// Those that can be seen from a module, or from a block with items.
    seen: HashMap<(ModuleId, Context), Vec<Def>>,
    /// The list for a name there, and for the trait of the `impl` that it stands in.
    known: HashMap<(ModuleId, Context, Name, Option<Def>), u32>,
    /// Each list once. The first one is empty.
    lists: Vec<Vec<Def>>,
    numbers: HashMap<Vec<Def>, u32>,
}

impl Default for Traits {
    fn default() -> Traits {
        Traits {
            is_complete: false,
            seen: HashMap::new(),
            known: HashMap::new(),
            lists: vec![Vec::new()],
            numbers: HashMap::from([(Vec::new(), 0)]),
        }
    }
}

impl<W: World> Scopes<'_, W> {
    /// The traits that the last name of `a.b()` or `a::b` can come from, as the number of a list. The lists are sorted. In
    /// which order rustc has the traits means nothing, because two that fit are an error in any order.
    pub fn traits(&mut self, name: Ident) -> u32 {
        let place = self.place();
        let context = self.names.key(name).context;
        let of_impl = self.impls.last().and_then(|of_impl| of_impl.0);
        let key = (place.module, context, name.name, of_impl);
        if let Some(&known) = self.traits.known.get(&key) {
            return known;
        }
        if !self.traits.is_complete {
            self.traits.is_complete = true;
            self.names.bring_traits();
        }
        let names = &mut *self.names;
        let seen = self.traits.seen.entry((place.module, context)).or_insert_with(|| names.traits_at(context, &place));
        let mut list: Vec<Def> = Vec::new();
        for &def in of_impl.iter().chain(&*seen) {
            if !list.contains(&def) && names.may_have(def, name.name) {
                list.push(def);
            }
        }
        list.sort_unstable();
        let Traits { lists, numbers, known, .. } = &mut self.traits;
        let number = *numbers.entry(list).or_insert_with_key(|list| {
            lists.push(list.clone());
            lists.len() as u32 - 1
        });
        known.insert(key, number);
        number
    }

    /// The lists for the numbers that [`Scopes::traits`] gave.
    pub fn into_traits(self) -> Vec<Vec<Def>> {
        self.traits.lists
    }
}

impl<W: World> Names<W> {
    /// All traits that can be seen from a place, by a name that was written with these calls.
    fn traits_at(&mut self, mut context: Context, place: &Place) -> Vec<Def> {
        let mut found = Vec::new();
        let mut module = self.around_items(place.module);
        loop {
            self.traits_in(module, &mut found);
            let uses_prelude = !self.module(module).no_prelude;
            match self.module_outside(module, &mut context) {
                Some(outside) => module = outside,
                None => {
                    if let Some(prelude) = self.prelude.filter(|_| uses_prelude) {
                        self.traits_in(prelude, &mut found);
                    }
                    return found;
                }
            }
        }
    }

    /// The traits that a module declares or imports, under any name and even under none, as in `use a as _;`.
    fn traits_in(&mut self, module: ModuleId, found: &mut Vec<Def>) {
        if !self.module(module).is_local {
            self.load(module);
            return found.extend(self.children(module).traits().map(|(_, def)| def));
        }
        for &entry in &self.module(module).entries {
            let entry = self.table.entry(entry);
            let mut next = entry.best().filter(|_| entry.slot.space == Space::Types);
            // If two globs disagree, one of them can still bring a trait.
            while let Some(decl) = next {
                let def = self.decl(decl).def;
                if is_trait(def) {
                    found.push(def);
                    break;
                }
                next = self.first_rival(decl).map(|(_, rival)| rival);
            }
        }
    }

    /// Whether a trait has a value with this name. Nobody knows that of an alias.
    fn may_have(&mut self, of_trait: Def, name: Name) -> bool {
        if of_trait.kind == DefKind::TraitAlias {
            return true;
        }
        let module = self.module_of(of_trait);
        if self.module(module).is_local {
            return self.table.has_value(module, name);
        }
        self.load(module);
        self.children(module).has_value(name)
    }
}
