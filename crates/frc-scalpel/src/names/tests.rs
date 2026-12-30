//! Small crates, written down as the caller would tell them. `tests/resolve.rs` of `frc-igor` compares whole crates with
//! rustc.

use super::*;
use crate::hygiene::{ExpansionData, Transparency};

/// One other crate, `other`, with `pub fn far` and the macro `far_macro`.
struct Other {
    words: Words,
}

const OTHER: Def = Def { kind: DefKind::Module, number: 1000 };
const FAR: Def = Def { kind: DefKind::Item, number: 1001 };

impl World for Other {
    fn crate_named(&mut self, name: Name) -> Option<Def> {
        (self.words.text(name) == "other").then_some(OTHER)
    }

    fn joined(&mut self, _: Name, _: Name) -> Name {
        unreachable!("no crate has such a name")
    }

    fn module(&mut self, _: Def, _: &mut Contexts) -> ForeignModule {
        ForeignModule { parent: None, seen_in: None, expansion: Expansion::ROOT, context: Context::ROOT }
    }

    fn children(&mut self, _: Def, contexts: &mut Contexts) -> Arc<Children> {
        let name = Ident { name: self.words.add("far"), context: Context::ROOT };
        let far = Child { name, space: Space::Values, def: FAR, seen_in: None, rival: None };
        Arc::new(Children::new(vec![far], &contexts.hygiene))
    }

    fn home_of(&mut self, _: Def) -> Def {
        OTHER
    }

    fn helpers(&mut self, _: Def) -> Vec<Name> {
        Vec::new()
    }

    fn builtin(&mut self, _: Def) -> Option<Name> {
        None
    }
}

struct Crate {
    names: Names<Other>,
    last: u32,
}

impl Crate {
    fn new() -> Crate {
        let mut words = Words::default();
        let crates = [words.add("other")];
        let root = Def { kind: DefKind::Module, number: 0 };
        let options = Options {
            edition: Edition::E2021,
            root,
            no_prelude: false,
            crates: &crates,
            open_crates: &[],
            attributes: &[],
            tools: &[],
            primitives: &[],
            imports_members: false,
        };
        Crate { names: Names::new(Other { words }, &options), last: 0 }
    }

    fn ident(&mut self, name: &str) -> Ident {
        Ident { name: self.names.world.words.add(name), context: Context::ROOT }
    }

    fn path(&mut self, path: &str) -> Vec<Ident> {
        path.split("::").map(|name| self.ident(name)).collect()
    }

    fn def(&mut self, kind: DefKind) -> Def {
        self.last += 1;
        Def { kind, number: self.last }
    }

    /// `pub fn name() {}`, or a private one.
    fn function(&mut self, place: &Place, name: &str, vis: WrittenVis) -> Def {
        let (name, def) = (self.ident(name), self.def(DefKind::Item));
        let vis = self.names.visibility(place, vis);
        self.names.declare(place, name, Space::Values, def, vis);
        def
    }

    /// `pub mod name`.
    fn module(&mut self, place: &Place, name: &str) -> Place {
        let (name, def) = (self.ident(name), self.def(DefKind::Module));
        self.names.open_module(place, name, def, Vis::Public, Context::ROOT, false)
    }

    /// `pub use path;`, where a `*` makes it a glob. The number is that of the import.
    fn import(&mut self, place: &Place, path: &str) -> u32 {
        self.last += 1;
        let number = self.last;
        let (path, kind) = match path.strip_suffix("::*") {
            Some(path) => (path, TreeKind::Glob(Context::ROOT)),
            None => (path, TreeKind::Simple(None)),
        };
        let path = self.path(path);
        self.names.use_item(place, &Tree { path, kind, context: Context::ROOT, number }, Vis::Public);
        number
    }

    /// The meanings of a name in a module.
    fn meanings(&mut self, module: &Place, name: &str) -> Vec<Meaning> {
        let (def, name) = (self.names.module(module.module).def, self.ident(name).name);
        let modules = self.names.modules();
        let (_, all) = modules.into_iter().find(|&(other, _)| other == def).expect("it is a module of the crate");
        all.into_iter().filter(|named| named.key.name == name).map(|named| named.meaning).collect()
    }

    fn faults(&mut self) -> Vec<(What, String)> {
        self.names.finish();
        let words = &self.names.world.words;
        self.names.faults.iter().map(|fault| (fault.what, words.text(fault.name).to_owned())).collect()
    }
}

#[test]
fn a_glob_and_an_import_by_name_are_told_apart() {
    let mut all = Crate::new();
    let root = all.names.start(Expansion::ROOT);
    let [a, b, c] = ["a", "b", "c"].map(|name| all.module(&root, name));
    let f = all.function(&a, "f", WrittenVis::Public);
    let glob = all.import(&b, "crate::a::*");
    let single = all.import(&c, "crate::b::f");
    let far = all.import(&c, "other::*");
    all.names.end(Expansion::ROOT, root);
    all.names.resolve_imports();
    let found = |def, chain| vec![Meaning { def, vis: Vis::Public, chain }];
    assert_eq!(all.meanings(&a, "f"), found(f, vec![]));
    assert_eq!(all.meanings(&b, "f"), found(f, vec![Link::Glob(glob)]));
    assert_eq!(all.meanings(&c, "f"), found(f, vec![Link::Single(single), Link::Glob(glob)]));
    assert_eq!(all.meanings(&c, "far"), found(FAR, vec![Link::Glob(far)]));
    assert_eq!(all.faults(), []);
}

#[test]
fn an_item_hides_a_glob_and_two_globs_only_disagree_when_somebody_asks() {
    let mut all = Crate::new();
    let root = all.names.start(Expansion::ROOT);
    let [a, b, c, d] = ["a", "b", "c", "d"].map(|name| all.module(&root, name));
    all.function(&a, "f", WrittenVis::Public);
    all.function(&a, "g", WrittenVis::Public);
    all.function(&b, "f", WrittenVis::Public);
    all.import(&c, "crate::a::*");
    all.import(&c, "crate::b::*");
    let g = all.function(&c, "g", WrittenVis::Public);
    let single = all.import(&d, "crate::c::g");
    all.names.end(Expansion::ROOT, root);
    all.names.resolve_imports();
    assert_eq!(all.meanings(&d, "g"), [Meaning { def: g, vis: Vis::Public, chain: vec![Link::Single(single)] }]);
    let modules = all.names.modules();
    assert_eq!(modules.iter().flat_map(|(_, all)| all).filter(|named| named.rival.is_some()).count(), 1);
    all.import(&d, "crate::c::f");
    all.names.resolve_imports();
    assert!(all.faults().contains(&(What::Ambiguous, "f".into())));
}

#[test]
fn modules_that_import_each_other_end() {
    let mut all = Crate::new();
    let root = all.names.start(Expansion::ROOT);
    let [a, b] = ["a", "b"].map(|name| all.module(&root, name));
    let f = all.function(&a, "f", WrittenVis::Public);
    let g = all.function(&b, "g", WrittenVis::Public);
    all.import(&a, "crate::b::*");
    all.import(&b, "crate::a::*");
    all.names.end(Expansion::ROOT, root);
    all.names.resolve_imports();
    let defs = |all: &mut Crate, module, name| -> Vec<Def> {
        all.meanings(module, name).iter().map(|meaning| meaning.def).collect()
    };
    assert_eq!((defs(&mut all, &a, "g"), defs(&mut all, &b, "f")), (vec![g], vec![f]));
    assert_eq!(all.faults(), []);

    // Two names that only import each other are nothing.
    let mut all = Crate::new();
    let root = all.names.start(Expansion::ROOT);
    let [a, b] = ["a", "b"].map(|name| all.module(&root, name));
    all.import(&a, "crate::b::x");
    all.import(&b, "crate::a::x");
    all.names.end(Expansion::ROOT, root);
    all.names.resolve_imports();
    assert!(all.faults().iter().any(|(what, _)| matches!(what, What::Import | What::Unclear)));
}

#[test]
fn what_is_private_or_there_twice_is_a_fault() {
    let mut all = Crate::new();
    let root = all.names.start(Expansion::ROOT);
    let a = all.module(&root, "a");
    all.function(&a, "f", WrittenVis::Inherited);
    all.function(&a, "f", WrittenVis::Inherited);
    all.import(&root, "crate::a::f");
    all.names.end(Expansion::ROOT, root);
    all.names.resolve_imports();
    let faults = all.faults();
    assert!(faults.contains(&(What::Twice, "f".into())), "{faults:?}");
    assert!(faults.contains(&(What::Private, "f".into())), "{faults:?}");
}

#[test]
fn an_import_may_be_wrong_and_still_stand_for_something() {
    let mut all = Crate::new();
    let root = all.names.start(Expansion::ROOT);
    let a = all.module(&root, "a");
    let b = all.module(&a, "b");
    let f = all.function(&a, "f", WrittenVis::Inherited);
    // `pub use` of what only `a` can see, from inside of `a` and from outside.
    let (inside, outside) = (all.import(&b, "crate::a::f"), all.import(&root, "crate::a::f"));
    all.names.end(Expansion::ROOT, root);
    all.names.resolve_imports();
    assert_eq!(all.faults(), [(What::Reexport, "f".into()), (What::Private, "f".into())]);
    let found: Vec<_> = all.names.imports().collect();
    assert_eq!(found, [(inside, [None, Some(f), None]), (outside, [None; 3])]);
}

#[test]
fn nobody_shows_a_module_to_more_than_can_see_it() {
    let mut all = Crate::new();
    let root = all.names.start(Expansion::ROOT);
    let (name, def) = (all.ident("a"), all.def(DefKind::Module));
    let a = all.names.open_module(&root, name, def, Vis::In(ModuleId::ROOT), Context::ROOT, false);
    let b = all.module(&a, "b");
    // `pub use self as this;` in `a`, and `pub use super as this;` in `b`.
    for (place, path) in [(&a, "self"), (&b, "super")] {
        let (path, this) = (all.path(path), all.ident("this"));
        all.last += 1;
        let tree = Tree { path, kind: TreeKind::Simple(Some(this)), context: Context::ROOT, number: all.last };
        all.names.use_item(place, &tree, Vis::Public);
    }
    all.names.end(Expansion::ROOT, root);
    all.names.resolve_imports();
    for place in [&a, &b] {
        let [this] = &all.meanings(place, "this")[..] else { panic!("one meaning") };
        assert_eq!((this.def, this.vis), (def, Vis::In(ModuleId::ROOT)));
    }
    assert_eq!(all.faults(), [(What::Reexport, "self".into()), (What::Reexport, "super".into())]);
}

#[test]
fn a_macro_is_no_attribute_where_no_macro_can_stand() {
    for (how, is_wrong) in [(Use::Attribute, false), (Use::Mark, true)] {
        let mut all = Crate::new();
        let mut root = all.names.start(Expansion::ROOT);
        let (name, def) = (all.ident("a"), all.def(DefKind::Macro(Uses::ATTRIBUTE)));
        all.names.macro_rules(&mut root, name, def, false);
        let data = ExpansionData { call: Context::ROOT, edition: Edition::E2021 };
        let home = Home::Module(ModuleId::ROOT);
        let origin = Origin { parent: Expansion::ROOT, how: Some(how), home, is_local_inside: false };
        let call = all.names.contexts.add_expansion(data, origin);
        all.names.call(&root, call, false);
        all.names.end(Expansion::ROOT, root);
        all.names.resolve_imports();
        all.names.resolve_macro(call, call, &[name], how, &[], false);
        let end = all.names.start(call);
        all.names.end(call, end);
        assert_eq!(all.faults().contains(&(What::Macro, "a".into())), is_wrong, "{how:?}");
    }
}

#[test]
fn some_macros_are_there_and_cannot_be_called() {
    // `#[tool::a]`, where `tool` is a module and a tool, and `#[a]`, where `a` is a function of this crate.
    for (path, is_function) in [("tool::a", false), ("other_tool::a", false), ("a", true), ("a", false)] {
        let mut all = Crate::new();
        let tool = all.ident("tool");
        let (key, decl) = (all.names.key(tool), all.names.of_language(Def { kind: DefKind::Tool, number: 0 }));
        all.names.tools.insert(key, decl);
        let root = all.names.start(Expansion::ROOT);
        let place = path.strip_suffix("::a").map_or(root, |module| all.module(&root, module));
        let (name, def) = (all.ident("a"), all.def(DefKind::Macro(Uses::ATTRIBUTE)));
        if is_function {
            all.names.procedural_macro(&place, name, def, Vis::Public);
        } else {
            all.names.macro_item(&place, name, def, Vis::Public);
        }
        let data = ExpansionData { call: Context::ROOT, edition: Edition::E2021 };
        let home = Home::Module(ModuleId::ROOT);
        let origin = Origin { parent: Expansion::ROOT, how: Some(Use::Attribute), home, is_local_inside: false };
        let call = all.names.contexts.add_expansion(data, origin);
        all.names.call(&root, call, false);
        all.names.end(Expansion::ROOT, root);
        all.names.resolve_imports();
        let names = all.path(path);
        assert_eq!(all.names.resolve_macro(call, call, &names, Use::Attribute, &[], false), Answer::Found(def));
        let end = all.names.start(call);
        all.names.end(call, end);
        let is_wrong = is_function || path.starts_with("tool");
        assert_eq!(all.faults().contains(&(What::Macro, "a".into())), is_wrong, "{path}");
    }
}

#[test]
fn a_call_holds_back_what_it_may_change() {
    let mut all = Crate::new();
    let mut root = all.names.start(Expansion::ROOT);
    let (early, late) = (all.def(DefKind::Macro(Uses::CALL)), all.def(DefKind::Macro(Uses::CALL)));
    let [name, other] = ["make", "other_macro"].map(|name| all.ident(name));
    let data = ExpansionData { call: Context::ROOT, edition: Edition::E2021 };
    let origin = |home| Origin { parent: Expansion::ROOT, how: Some(Use::Call), home, is_local_inside: false };
    let call = |all: &mut Crate| all.names.contexts.add_expansion(data, origin(Home::Module(ModuleId::ROOT)));

    // `make!()` before its definition finds nothing, and the one behind it finds it.
    let before = call(&mut all);
    all.names.call(&root, before, false);
    all.names.macro_rules(&mut root, name, early, false);
    let first = call(&mut all);
    all.names.item_call(&mut root, first);
    let second = call(&mut all);
    all.names.item_call(&mut root, second);
    let x = all.import(&root, "self::a::x");
    all.names.end(Expansion::ROOT, root);
    all.names.resolve_imports();
    let ask = |all: &mut Crate, call, name| all.names.resolve_macro(call, call, &[name], Use::Call, &[], false);
    assert_eq!(ask(&mut all, before, name), Answer::NotYet, "`#[macro_use] extern crate` could still bring it");
    assert_eq!(ask(&mut all, first, name), Answer::Found(early));
    assert_eq!(ask(&mut all, second, other), Answer::NotYet, "the first call can define it");

    // The first call makes `macro_rules! other_macro` and `mod a`.
    let mut made = all.names.start(first);
    let written = all.names.contexts.hygiene.apply(Context::ROOT, first, Transparency::SemiOpaque);
    all.names.macro_rules(&mut made, Ident { context: written, ..other }, late, false);
    let a = all.module(&made, "a");
    let def = all.function(&a, "x", WrittenVis::Public);
    all.names.end(first, made);
    all.names.resolve_imports();
    assert_eq!(ask(&mut all, second, other), Answer::Found(late));
    let end = all.names.start(second);
    all.names.end(second, end);
    all.names.resolve_imports();
    assert_eq!(ask(&mut all, before, name), Answer::Nothing);
    let found = Meaning { def, vis: Vis::Public, chain: vec![Link::Single(x)] };
    assert_eq!(all.meanings(&root, "x"), [found]);
    assert_eq!(all.faults(), [(What::Macro, "make".into())]);
}
