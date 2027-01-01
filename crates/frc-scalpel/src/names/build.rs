//! What the caller says while it walks over a piece of the crate.
//!
//! The order of the walk counts: it is that of rustc's visitor, so an item's attributes come before what it declares, except
//! for modules and the crate, where they come last.

use super::{
    CallSite, Context, CrateName, DeclId, Def, DefKind, Expansion, Found, Ident, Import, ImportId, ImportKind, Key,
    Module, ModuleId, ModuleKind, Name, Names, Place, Rules, RulesId, Space, Use, Uses, Vis, What, Within, World, put,
};

/// The visibility of an item as it is written.
#[derive(Clone, Copy, Debug)]
pub enum WrittenVis<'a> {
    Public,
    /// Nothing is written.
    Inherited,
    /// `pub(crate)`, `pub(in a::b)` and so on. A path that is neither a keyword nor starts with one is relative to the
    /// crate in 2015, and wrong later.
    In(&'a [Ident]),
}

/// What makes a value of a struct or variant without field names.
#[derive(Clone, Copy, Debug)]
pub struct Constructor<'a> {
    pub def: Def,
    /// Those of the fields.
    pub fields: &'a [WrittenVis<'a>],
}

/// What stands behind `use`, or one part of it.
#[derive(Clone, Debug)]
pub struct Tree {
    pub path: Vec<Ident>,
    pub kind: TreeKind,
    /// Who wrote it.
    pub context: Context,
    /// The caller's number for it.
    pub number: u32,
}

#[derive(Clone, Debug)]
pub enum TreeKind {
    /// With the name behind `as`.
    Simple(Option<Ident>),
    /// With the context of the `*`.
    Glob(Context),
    Nested(Vec<Tree>),
}

impl<W: World> Names<W> {
    /// Starts to walk over what a call made, or over the crate itself.
    pub fn start(&self, expansion: Expansion) -> Place {
        Place { expansion, ..self.call_site(expansion).place }
    }

    /// Whether what the call made stands in an attribute of a module.
    pub fn is_in_attribute(&self, expansion: Expansion) -> bool {
        self.call_site(expansion).in_attribute
    }

    /// Ends the walk. `place` is where it ended.
    pub fn end(&mut self, expansion: Expansion, place: Place) {
        let site = self.calls[expansion.0 as usize].as_mut().expect("the walk has started");
        site.rules = Some(place.rules);
        if std::mem::take(&mut site.declares) {
            let module = site.place.module;
            self.module_mut(module).open_calls -= 1;
        }
    }

    /// What the call makes will have no `macro_rules!` for what comes behind it. So that need not wait for it.
    pub fn pass(&mut self, expansion: Expansion) {
        let site = self.calls[expansion.0 as usize].as_mut().expect("the walk has met it");
        site.rules = Some(site.place.rules);
    }

    /// The `macro_rules!` that what stands behind a call gets to see, if that is known.
    pub(crate) fn rules_behind(&self, expansion: Expansion) -> Option<RulesId> {
        self.call_site(expansion).rules
    }

    /// A call that the walk meets. `declares` says whether it can make items of the module, or members of the trait or enum.
    pub fn call(&mut self, place: &Place, expansion: Expansion, declares: bool) {
        if declares {
            self.module_mut(place.module).open_calls += 1;
        }
        let old = put(&mut self.calls, expansion.0, CallSite::new(*place, declares));
        debug_assert!(old.is_none(), "a call stands in two places");
    }

    /// An expression in an attribute of a module or of the crate, as in `#![doc = a!()]`.
    pub fn attribute_call(&mut self, place: &Place, expansion: Expansion) {
        self.call(place, expansion, false);
        self.calls[expansion.0 as usize].as_mut().expect("it was just put there").in_attribute = true;
    }

    /// A call among items or statements. What follows can use the `macro_rules!` that it makes.
    pub fn item_call(&mut self, place: &mut Place, expansion: Expansion) {
        self.call(place, expansion, true);
        place.rules = self.add_rules(Rules::Call(expansion));
    }

    fn add_rules(&mut self, rules: Rules) -> RulesId {
        let id = RulesId(self.rules.len() as u32);
        self.rules.push(rules);
        self.passed.push(id);
        id
    }

    /// The meaning of a visibility.
    pub fn visibility(&mut self, place: &Place, written: WrittenVis) -> Vis {
        self.try_visibility(place, written).unwrap_or_else(|| {
            self.fault(What::Visibility, Name::ROOT);
            Vis::Public
        })
    }

    fn try_visibility(&mut self, place: &Place, written: WrittenVis) -> Option<Vis> {
        let module = self.module(place.module);
        let path = match written {
            WrittenVis::Public => return Some(Vis::Public),
            // What is in an enum or trait is seen like the enum or trait.
            WrittenVis::Inherited if matches!(module.kind, ModuleKind::Enum | ModuleKind::Trait) => {
                return Some(module.vis);
            }
            WrittenVis::Inherited => return Some(Vis::In(module.nearest)),
            WrittenVis::In(path) => path,
        };
        let first = path.first()?;
        let mut full = Vec::with_capacity(path.len() + 1);
        if !first.name.is_path_word() {
            if !self.is_2015(first.context) {
                return None;
            }
            full.push(Ident { name: Name::ROOT, context: first.context });
        }
        full.extend_from_slice(path);
        let Within::Module(module) = self.module_at(&full, place)? else { return None };
        let vis = Vis::In(module);
        (self.module(module).kind == ModuleKind::Module && self.can_see(vis, place.module)).then_some(vis)
    }

    /// Declares a name.
    pub fn declare(&mut self, place: &Place, name: Ident, space: Space, def: Def, vis: Vis) {
        let decl = self.add_decl(def, vis, Some(place.module), place.expansion);
        self.plant(self.key(name), space, decl);
    }

    /// Puts a declaration into its module. Two that exclude each other are a fault.
    pub(super) fn plant(&mut self, key: Key, space: Space, decl: DeclId) {
        if !self.try_plant(key, space, decl) {
            self.fault(What::Twice, key.name);
        }
    }

    /// A struct, or a variant of an enum. Returns nothing, as nobody can look into it.
    pub fn structure(
        &mut self,
        place: &Place,
        name: Ident,
        def: Def,
        vis: Vis,
        is_non_exhaustive: bool,
        constructor: Option<Constructor>,
    ) {
        self.declare(place, name, Space::Types, def, vis);
        let Some(constructor) = constructor else { return };
        let mut seen = if vis == Vis::Public && is_non_exhaustive { Vis::In(ModuleId::ROOT) } else { vis };
        for &field in constructor.fields {
            // The field itself is looked at as well, and what is wrong with it is found then.
            let field = self.try_visibility(place, field).unwrap_or(Vis::Public);
            if self.is_greater(seen, field) {
                seen = field;
            }
        }
        self.declare(place, name, Space::Values, constructor.def, seen);
    }

    /// A module, enum or trait. Walk over what is in it with the result, and put the old one back afterwards.
    ///
    /// `context` says who wrote it.
    pub fn open_module(
        &mut self,
        place: &Place,
        name: Ident,
        def: Def,
        vis: Vis,
        context: Context,
        no_prelude: bool,
    ) -> Place {
        self.declare(place, name, Space::Types, def, vis);
        let kind = match def.kind {
            DefKind::Enum => ModuleKind::Enum,
            DefKind::Trait => ModuleKind::Trait,
            _ => ModuleKind::Module,
        };
        let module = self.add_module(place, kind, def, vis, context, no_prelude);
        self.known.insert(def, module);
        Place { module, ..*place }
    }

    /// A block that has items or calls among its statements.
    pub fn open_block(&mut self, place: &Place, context: Context) -> Place {
        let module = self.add_module(place, ModuleKind::Block, Def::ERROR, Vis::Public, context, false);
        Place { module, ..*place }
    }

    fn add_module(
        &mut self,
        place: &Place,
        kind: ModuleKind,
        def: Def,
        vis: Vis,
        context: Context,
        no_prelude: bool,
    ) -> ModuleId {
        let id = ModuleId(self.modules.len() as u32);
        let parent = self.module(place.module);
        let nearest = if kind == ModuleKind::Module { id } else { parent.nearest };
        let module = Module {
            vis,
            expansion: place.expansion,
            context: self.contexts.hygiene.of_macros(context),
            no_prelude: no_prelude || parent.no_prelude,
            ..Module::new(kind, def, Some(place.module), nearest)
        };
        self.modules.push(module);
        id
    }

    /// After a module with `#[macro_use]`: what follows can use the `macro_rules!` in it.
    pub fn keep_rules(&self, outside: &mut Place, inside: &Place) {
        outside.rules = inside.rules;
    }

    /// `use`. The prelude is imported in another way, by [`Names::use_prelude`].
    pub fn use_item(&mut self, place: &Place, tree: &Tree, vis: Vis) {
        self.use_tree(place, tree, &[], vis);
    }

    /// The path of an import, with the root of the crate before it if the edition says so.
    fn import_path(&self, before: &[Ident], tree: &Tree) -> Vec<Ident> {
        let first = before.first().or(tree.path.first());
        let root = match (first, &tree.kind) {
            (Some(first), _) => (!first.name.is_path_word()).then_some(first.context),
            (None, &TreeKind::Glob(context)) => Some(context),
            _ => None,
        };
        let root = root.filter(|&context| self.is_2015(context)).map(|context| Ident { name: Name::ROOT, context });
        root.into_iter().chain(before.iter().copied()).chain(tree.path.iter().copied()).collect()
    }

    fn use_tree(&mut self, place: &Place, tree: &Tree, before: &[Ident], vis: Vis) {
        let mut path = self.import_path(before, tree);
        match &tree.kind {
            &TreeKind::Simple(rename) => {
                let Some(source) = path.pop() else { return self.fault(What::Path, Name::ROOT) };
                let last = path.last().copied();
                let target = rename.unwrap_or(match last {
                    // `use a::b::{self}` gives the name `b`.
                    Some(last) if source.name == Name::SELF => Ident { name: last.name, context: source.context },
                    _ => source,
                });
                let is_right = match source.name {
                    Name::CRATE | Name::DOLLAR_CRATE => path.is_empty(),
                    Name::SUPER => path
                        .iter()
                        .enumerate()
                        .all(|(at, part)| part.name == Name::SUPER || part.name == Name::SELF && at == 0),
                    Name::SELF => last.is_none_or(|last| last.name != Name::ROOT || self.is_crate_root(last)),
                    _ => true,
                };
                let has_self = path.len() > 1 && last.is_some_and(|last| last.name == Name::SELF);
                if !is_right || has_self || rename.is_none() && target.name.is_path_word() {
                    return self.fault(What::Path, source.name);
                }
                let kind = ImportKind::Single { source, target };
                let import = self.add_import(place, kind, &path, vis, tree);
                if target.name != Name::UNDERSCORE {
                    let key = self.key(target);
                    for space in Space::ALL {
                        let entry = self.new_entry(place.module, key, space);
                        self.table.entry_mut(entry).singles.push(import);
                    }
                }
                self.open.push(import);
            }
            TreeKind::Glob(_) => {
                let import = self.add_import(place, ImportKind::Glob, &path, vis, tree);
                self.module_mut(place.module).globs.push(import);
                self.open.push(import);
            }
            TreeKind::Nested(trees) => {
                for tree in trees {
                    self.use_tree(place, tree, &path, vis);
                }
                // `use a::b::{};` only looks whether `a::b` is there.
                let Some(&last) = path.last() else { return };
                if trees.is_empty() && (path.len() > 1 || last.name != Name::ROOT) {
                    let context = last.context;
                    let tree = Tree {
                        path: vec![Ident { name: Name::SELF, context }],
                        kind: TreeKind::Simple(Some(Ident { name: Name::UNDERSCORE, context })),
                        context: tree.context,
                        number: tree.number,
                    };
                    let vis = Vis::In(self.module(place.module).nearest);
                    self.use_tree(place, &tree, &path, vis);
                }
            }
        }
    }

    fn add_import(&mut self, place: &Place, kind: ImportKind, path: &[Ident], vis: Vis, tree: &Tree) -> ImportId {
        let start = self.paths.len() as u32;
        self.paths.extend_from_slice(path);
        self.new_import(Import {
            kind,
            place: *place,
            path: start..self.paths.len() as u32,
            within: None,
            round: 0,
            found: [Found::NotYet; 3],
            vis,
            context: tree.context,
            number: tree.number,
        })
    }

    fn new_import(&mut self, import: Import) -> ImportId {
        self.imports.push(import);
        ImportId(self.imports.len() as u32 - 1)
    }

    /// `#[prelude_import] use std::prelude::rust_2024::*;`, which the compiler writes into each crate.
    pub fn use_prelude(&mut self, place: &Place, tree: &Tree) {
        let path = self.import_path(&[], tree);
        match self.module_at(&path, place) {
            Some(Within::Module(module)) => self.prelude = Some(module),
            _ => self.fault(What::Crate, Name::ROOT),
        }
    }

    /// `extern crate original as name;`. `macros` are the names in `#[macro_use(…)]`, or none for all of them, and the
    /// outer `None` means that the attribute is not there.
    pub fn extern_crate(
        &mut self,
        place: &Place,
        original: Option<Name>,
        name: Ident,
        vis: Vis,
        macros: Option<Option<&[Ident]>>,
        number: u32,
    ) {
        if original.is_none() && name.name == Name::SELF {
            return self.fault(What::Crate, name.name);
        }
        let module = if original == Some(Name::SELF) {
            Some(ModuleId::ROOT)
        } else {
            let found = self.world.crate_named(original.unwrap_or(name.name));
            found.map(|def| self.module_of(def))
        };
        let source = match module {
            Some(module) => {
                if let Some(macros) = macros {
                    if original == Some(Name::SELF) || self.module(place.module).parent.is_some() {
                        self.fault(What::Crate, name.name);
                    }
                    self.use_macros(place, module, macros);
                }
                let def = self.module(module).def;
                self.add_decl(def, Vis::Public, None, place.expansion)
            }
            None => {
                self.fault(What::Crate, name.name);
                self.nothing
            }
        };
        let import = self.new_import(Import {
            kind: ImportKind::Crate,
            place: *place,
            path: 0..0,
            within: module.map(Within::Module),
            round: 0,
            found: [Found::NotYet; 3],
            vis,
            context: Context::ROOT,
            number,
        });
        let decl = self.import_decl(source, import);
        let key = self.key(name);
        if name.name != Name::UNDERSCORE && place.module == ModuleId::ROOT {
            let is_renamed = original.is_some();
            let is_made = place.expansion != Expansion::ROOT;
            let mut is_wrong = false;
            self.crates
                .entry(key)
                .and_modify(|known| {
                    is_wrong = is_made && is_renamed && known.item.is_none();
                    known.item = known.item.or(Some((decl, is_renamed)));
                })
                .or_insert(CrateName { item: Some((decl, true)), flag: None, is_open: false });
            if is_wrong {
                self.fault(What::Crate, name.name);
            }
        }
        self.plant(key, Space::Types, decl);
    }

    /// Makes macros of another crate known everywhere in this one.
    fn use_macros(&mut self, place: &Place, module: ModuleId, only: Option<&[Ident]>) {
        let may_shadow = place.expansion == Expansion::ROOT;
        let mut found = Vec::new();
        if let Some(only) = only {
            for &name in only {
                match self.lookup_in(Within::Module(module), name, Space::Macros, place) {
                    Ok(decl) => found.push((name.name, decl, false)),
                    Err(_) => self.fault(What::Crate, name.name),
                }
            }
        } else if !self.module(module).is_local {
            for (decl, Key { name, .. }, _) in self.foreign_macros(module) {
                let is_private = !self.can_see(self.vis(decl), place.module);
                // Those that cannot be seen count only where nothing else has the name.
                if !(is_private && self.table.of_name(name).macro_use.is_some()) {
                    found.push((name, decl, is_private));
                }
            }
        }
        for (name, decl, is_private) in found {
            let import = self.new_import(Import {
                kind: ImportKind::MacroUse { is_private },
                place: *place,
                path: 0..0,
                within: Some(Within::Module(module)),
                round: 0,
                found: [Found::NotYet; 3],
                vis: Vis::In(ModuleId::ROOT),
                context: Context::ROOT,
                number: 0,
            });
            let decl = self.import_decl(decl, import);
            if self.table.of_name_mut(name).macro_use.replace(decl).is_some() && !may_shadow {
                self.fault(What::Crate, name);
            }
        }
    }

    /// `macro_rules! name`. `is_exported` stands for `#[macro_export]`.
    pub fn macro_rules(&mut self, place: &mut Place, name: Ident, def: Def, is_exported: bool) {
        self.homes.insert(def.number, place.module);
        let key = self.key(name);
        let vis = if is_exported { Vis::Public } else { Vis::In(ModuleId::ROOT) };
        let decl = self.add_decl(def, vis, Some(place.module), place.expansion);
        if is_exported {
            let import = self.new_import(Import {
                kind: ImportKind::MacroExport,
                place: Place { module: ModuleId::ROOT, ..*place },
                path: 0..0,
                within: None,
                round: 0,
                found: [Found::NotYet; 3],
                vis,
                context: Context::ROOT,
                number: 0,
            });
            let exported = self.import_decl(decl, import);
            self.plant(key, Space::Macros, exported);
        } else {
            self.check_reserved(name.name, def);
        }
        self.table.of_name_mut(name.name).has_rules = true;
        place.rules = self.add_rules(Rules::Macro { key, decl, before: place.rules });
    }

    /// `macro name`.
    pub fn macro_item(&mut self, place: &Place, name: Ident, def: Def, vis: Vis) {
        self.homes.insert(def.number, place.module);
        self.declare(place, name, Space::Macros, def, vis);
    }

    /// A function that is a procedural macro. Only other crates can call it.
    pub fn procedural_macro(&mut self, place: &Place, name: Ident, def: Def, vis: Vis) {
        self.procedural.insert(def);
        self.macro_item(place, name, def, vis);
    }

    pub(super) fn check_reserved(&mut self, name: Name, def: Def) {
        if matches!(name, Name::CFG | Name::CFG_ATTR) && def.uses().is_some_and(|uses| uses.hides(Use::Attribute)) {
            self.fault(What::Reserved, name);
        }
    }

    /// An attribute of the compiler, which nothing else may hide.
    pub fn attribute(&mut self, place: &Place, name: Ident) {
        self.checks.attributes.push((name, *place));
    }

    /// Whether what is written there belongs to 2015.
    pub(super) fn is_2015(&self, context: Context) -> bool {
        self.contexts.hygiene.edition(context) == crate::lex::Edition::E2015
    }

    /// Whether `::` starts at the root of the crate, as in 2015, and not among the crates.
    pub(super) fn is_crate_root(&self, root: Ident) -> bool {
        root.name == Name::ROOT && self.is_2015(root.context) && self.edition == crate::lex::Edition::E2015
    }
}

impl Uses {
    /// The ways in which all of these can be called.
    pub fn and(self, other: Uses) -> Uses {
        Uses(self.0 | other.0)
    }
}
