//! What names mean in signatures and bodies.

use super::*;

const PLAIN: u8 = 0;

fn local(number: u32) -> Def {
    Def { kind: DefKind::Local, number }
}

fn value(name: &str) -> (&str, PathUse) {
    (name, PathUse::Value)
}

impl Crate {
    /// Ends the crate and starts with its bodies.
    fn bodies(&mut self, root: Place) -> Scopes<'_, Other> {
        self.names.end(Expansion::ROOT, root);
        self.names.resolve_imports();
        self.names.finish();
        assert_eq!(self.names.faults, []);
        Scopes::new(&mut self.names)
    }
}

impl Scopes<'_, Other> {
    fn word(&mut self, name: &str) -> Ident {
        Ident { name: self.names.world.words.add(name), context: Context::ROOT }
    }

    fn means(&mut self, (path, how): (&str, PathUse)) -> Def {
        let path: Vec<_> = path.split("::").map(|name| self.word(name)).collect();
        self.path(&path, how).def
    }

    /// `let name = …;`
    fn variable(&mut self, name: &str, number: u32) -> Def {
        let name = self.word(name);
        self.start_pattern();
        let def = self.pattern_name(name, true, PLAIN, number, false);
        self.end_pattern();
        def
    }

    /// The numbers of the errors since the last time.
    fn errors(&mut self) -> Vec<u16> {
        let faults = std::mem::take(&mut self.names.faults);
        let number = |what| if let What::Error(number) = what { number } else { panic!("{what:?}") };
        faults.into_iter().map(|fault| number(fault.what)).collect()
    }

    /// A name that a macro wrote.
    fn written(&mut self, name: &str, by: Def) -> Ident {
        let data = ExpansionData { call: Context::ROOT, edition: Edition::E2021 };
        let (how, home) = (Some(Use::Call), Home::Macro(by));
        let origin = Origin { parent: Expansion::ROOT, how, home, is_local_inside: false };
        let call = self.names.contexts.add_expansion(data, origin);
        let context = self.names.contexts.hygiene.apply(Context::ROOT, call, Transparency::SemiOpaque);
        Ident { context, ..self.word(name) }
    }
}

#[test]
fn the_innermost_meaning_of_a_name_counts() {
    // `fn f() {}  fn g() { let f = 1; { fn f() {}  let f = 2; } }`
    let mut all = Crate::new();
    let root = all.names.start(Expansion::ROOT);
    let f = all.function(&root, "f", WrittenVis::Inherited);
    let block = all.names.open_block(&root, Context::ROOT);
    let inner = all.function(&block, "f", WrittenVis::Inherited);
    let mut scopes = all.bodies(root);
    scopes.open(Scope::Item);
    scopes.open(Scope::Function);
    scopes.open(Scope::Block(None));
    assert_eq!(scopes.means(value("f")), f);
    assert_eq!(scopes.variable("f", 1), local(1));
    assert_eq!(scopes.means(value("f")), local(1));
    assert_eq!(scopes.means(value("self::f")), f);
    scopes.open(Scope::Block(Some(block.module)));
    assert_eq!(scopes.means(value("f")), inner);
    scopes.variable("f", 2);
    assert_eq!(scopes.means(value("f")), local(2));
    scopes.close();
    assert_eq!(scopes.means(value("f")), local(1));
    (0..3).for_each(|_| scopes.close());
    assert_eq!(scopes.means(value("f")), f);
    assert_eq!(scopes.errors(), []);
}

#[test]
fn super_goes_out_of_modules_and_not_of_blocks() {
    // `fn f() {}  mod a { fn f() {}  mod b { … { fn f() {} … } } }`
    let mut all = Crate::new();
    let root = all.names.start(Expansion::ROOT);
    let outer = all.function(&root, "f", WrittenVis::Inherited);
    let a = all.module(&root, "a");
    let f = all.function(&a, "f", WrittenVis::Inherited);
    let b = all.module(&a, "b");
    let block = all.names.open_block(&b, Context::ROOT);
    let in_block = all.function(&block, "f", WrittenVis::Inherited);
    let mut scopes = all.bodies(root);
    scopes.open(Scope::Module(a.module));
    scopes.open(Scope::Module(b.module));
    assert_eq!(scopes.means(value("f")), Def::ERROR);
    assert_eq!(scopes.errors(), [425]);
    scopes.open(Scope::Block(Some(block.module)));
    let found = ["f", "super::f", "super::super::f", "crate::a::f"].map(|path| scopes.means(value(path)));
    assert_eq!(found, [in_block, f, outer, f]);
    assert_eq!(scopes.errors(), []);
    let found = ["super::super::super::f", "self::f", "super::nowhere::f"].map(|path| scopes.means(value(path)));
    assert_eq!(found, [Def::ERROR; 3]);
    assert_eq!(scopes.errors(), [433, 425, 433]);
}

#[test]
fn a_name_in_a_pattern_is_that_of_a_constant_or_new() {
    let mut all = Crate::new();
    let root = all.names.start(Expansion::ROOT);
    let kinds = [DefKind::Constant, DefKind::UnitConstructor, DefKind::Static, DefKind::Function];
    let defs = ["C", "U", "S", "f"].into_iter().zip(kinds).map(|(name, kind)| {
        let (name, def) = (all.ident(name), all.def(kind));
        all.names.declare(&root, name, Space::Values, def, Vis::Public);
        def
    });
    let defs: Vec<_> = defs.collect();
    let mut scopes = all.bodies(root);
    scopes.open(Scope::Function);
    assert_eq!([scopes.variable("C", 1), scopes.variable("U", 2)], defs[..2]);
    assert_eq!(scopes.errors(), []);
    // The name of a static is always wrong, and a variable may have the name of a function.
    scopes.variable("S", 3);
    assert_eq!(scopes.errors(), [530]);
    assert_eq!(scopes.variable("f", 4), local(4));
    assert_eq!(scopes.errors(), []);
    // `ref C` and `C @ _` are no constants.
    let name = scopes.word("C");
    scopes.start_pattern();
    scopes.pattern_name(name, false, 2, 5, false);
    scopes.end_pattern();
    assert_eq!(scopes.errors(), [530]);
}

#[test]
fn all_alternatives_bind_the_same_names() {
    type Case = (&'static [(&'static str, u8)], bool, &'static [u16]);

    let mut all = Crate::new();
    let root = all.names.start(Expansion::ROOT);
    let mut scopes = all.bodies(root);
    // `A(a, b) | B(…)`, where the second one has both names, only one, one with `ref`, and nothing but `!`.
    let cases: [Case; 4] = [
        (&[("b", PLAIN), ("a", PLAIN)], false, &[]),
        (&[("a", PLAIN)], false, &[408]),
        (&[("a", 2), ("b", PLAIN)], false, &[409, 409]),
        (&[], true, &[]),
    ];
    for (second, is_never, errors) in cases {
        scopes.open(Scope::Plain);
        scopes.start_pattern();
        scopes.start_alternatives();
        let mut first = None;
        let both = [(&[("a", PLAIN), ("b", PLAIN)][..], false), (second, is_never)];
        for (at, (names, is_never)) in both.into_iter().enumerate() {
            scopes.start_alternative();
            for (number, &(name, mode)) in names.iter().enumerate() {
                let name = scopes.word(name);
                let def = scopes.pattern_name(name, true, mode, (at * 10 + number) as u32, false);
                assert!(def.number < 10, "it is the variable of the first alternative");
            }
            first = scopes.end_alternative(first, is_never);
        }
        scopes.end_alternatives();
        scopes.end_pattern();
        assert_eq!(["a", "b"].map(|name| scopes.means(value(name))), [local(0), local(1)]);
        assert_eq!(scopes.errors(), errors, "{second:?}");
        scopes.close();
    }
    // `(a, a)`, as a pattern and as parameters.
    for (in_params, error) in [(false, 416), (true, 415)] {
        let name = scopes.word("a");
        scopes.start_pattern();
        scopes.pattern_name(name, true, PLAIN, 1, in_params);
        scopes.pattern_name(name, true, PLAIN, 2, in_params);
        scopes.end_pattern();
        assert_eq!(scopes.errors(), [error]);
    }
}

#[test]
fn some_scopes_hide_what_is_around_them() {
    // `fn f<T, const N: usize>() { let a; … }` in a type.
    let mut all = Crate::new();
    let root = all.names.start(Expansion::ROOT);
    let mut scopes = all.bodies(root);
    let (t, n) = (Def { kind: DefKind::TypeParam, number: 1 }, Def { kind: DefKind::ConstantParam, number: 2 });
    let (t_name, n_name) = (scopes.word("T"), scopes.word("N"));
    scopes.open(Scope::Item);
    scopes.own_type(Def { kind: DefKind::SelfType, number: 3 });
    scopes.param(t_name, true, t);
    scopes.param(n_name, false, n);
    scopes.open(Scope::Function);
    scopes.variable("a", 4);
    let errors_now = |scopes: &mut Scopes<'_, Other>| {
        [value("a"), ("T", PathUse::Type), value("N"), ("Self", PathUse::Type)].map(|path| {
            scopes.means(path);
            scopes.errors().first().copied()
        })
    };
    let constant = |sees, is_item| Scope::Constant { sees, is_item };
    let cases = [
        (Scope::Plain, [None; 4]),
        (Scope::Function, [None; 4]),
        (Scope::Item, [Some(434), Some(401), Some(401), Some(401)]),
        (Scope::Member, [Some(434), None, None, None]),
        (constant([true; 2], true), [Some(435), None, None, None]),
        (constant([false, true], false), [Some(435), None, Some(0), None]),
        (constant([false; 2], false), [Some(435), Some(0), Some(0), None]),
        (Scope::ParamType { sees_self: false }, [Some(770), Some(770), Some(770), Some(0)]),
        (Scope::ParamType { sees_self: true }, [Some(770), Some(770), Some(770), None]),
        (Scope::Symbol, [Some(0), None, None, None]),
    ];
    for (scope, errors) in cases {
        scopes.open(scope);
        assert_eq!(errors_now(&mut scopes), errors, "{scope:?}");
        scopes.close();
    }
    // `struct S<T = …, const N: … = …>`, where the parameters come later.
    for (is_default, errors) in [(true, [Some(128), Some(128), Some(735)]), (false, [Some(0); 3])] {
        scopes.open(Scope::TooEarly { is_default });
        scopes.too_early(t_name.name, true);
        scopes.too_early(n_name.name, false);
        scopes.too_early(Name::SELF_TYPE, true);
        assert_eq!(errors_now(&mut scopes)[1..], errors);
        scopes.close();
    }
    // `fn f<T, T>` is wrong, but a function in the body may have a `T` again.
    scopes.open(Scope::Item);
    assert_eq!(scopes.param(t_name, true, t), Def::ERROR);
    assert_eq!(scopes.errors(), [403]);
    scopes.close();
    scopes.open(Scope::Block(None));
    scopes.open(Scope::Item);
    assert_eq!(scopes.param(t_name, true, t), t);
    assert_eq!(scopes.errors(), []);
}

#[test]
fn an_import_does_not_start_with_a_variable_or_parameter() {
    // `mod T {}  fn f<T>(a: u8) { use T; use a; use T::b; use a::b; { mod T {} use T; } }`
    let mut all = Crate::new();
    let root = all.names.start(Expansion::ROOT);
    all.module(&root, "T");
    let block = all.names.open_block(&root, Context::ROOT);
    all.module(&block, "T");
    let mut scopes = all.bodies(root);
    let (t, a) = (scopes.word("T"), scopes.word("a"));
    scopes.open(Scope::Item);
    scopes.param(t, true, Def { kind: DefKind::TypeParam, number: 1 });
    scopes.open(Scope::Function);
    scopes.variable("a", 2);
    let (alone, first) = (&[Space::Types, Space::Values][..], &[Space::Types][..]);
    for (name, spaces, errors) in [(t, alone, &[0][..]), (a, alone, &[0]), (t, first, &[0]), (a, first, &[])] {
        scopes.import(name, spaces);
        assert_eq!(scopes.errors(), errors);
    }
    scopes.open(Scope::Block(Some(block.module)));
    // rustc looks past what hides the parameter here, as that could be the import itself.
    scopes.import(t, alone);
    assert_eq!(scopes.errors(), [0]);
}

#[test]
fn a_jump_leads_to_the_innermost_label_and_out_of_no_function() {
    let mut all = Crate::new();
    let root = all.names.start(Expansion::ROOT);
    let mut scopes = all.bodies(root);
    let (a, b) = (scopes.word("'a"), scopes.word("'b"));
    scopes.open(Scope::Plain);
    scopes.label(a, 1);
    scopes.open(Scope::Plain);
    scopes.label(a, 2);
    assert_eq!(scopes.find_label(a), Some(2));
    scopes.close();
    assert_eq!((scopes.find_label(a), scopes.find_label(b)), (Some(1), None));
    assert_eq!(scopes.errors(), [426]);
    for scope in [Scope::Function, Scope::Constant { sees: [true; 2], is_item: false }] {
        scopes.open(scope);
        assert_eq!(scopes.find_label(a), None);
        assert_eq!(scopes.errors(), [767]);
        scopes.close();
    }
    // `macro_rules! m { () => { break 'a } }` does not see it.
    let written = scopes.written("'a", Def { kind: DefKind::Macro(Uses::CALL), number: 9 });
    assert_eq!(scopes.find_label(written), None);
}

#[test]
fn a_macro_sees_the_variables_from_before_it() {
    // `let a = 1; macro_rules! m { () => { a } } let a = 2; m!(); { m!() }`
    let mut all = Crate::new();
    let root = all.names.start(Expansion::ROOT);
    let mut scopes = all.bodies(root);
    let rules = Def { kind: DefKind::Macro(Uses::CALL), number: 9 };
    scopes.open(Scope::Block(None));
    scopes.variable("a", 1);
    scopes.open(Scope::Rules(rules.number));
    scopes.variable("a", 2);
    let written = scopes.written("a", rules);
    for is_deeper in [false, true] {
        if is_deeper {
            scopes.open(Scope::Block(None));
        }
        assert_eq!(scopes.path(&[written], PathUse::Value).def, local(1));
        assert_eq!(scopes.means(value("a")), local(2));
    }
    // What another macro writes is nobody's variable, and one that it binds is not seen from outside.
    let written = scopes.written("a", Def { number: 10, ..rules });
    assert_eq!(scopes.path(&[written], PathUse::Value).def, Def::ERROR);
    assert_eq!(scopes.errors(), [425]);
    scopes.start_pattern();
    scopes.pattern_name(written, true, PLAIN, 3, false);
    scopes.end_pattern();
    assert_eq!(scopes.path(&[written], PathUse::Value).def, local(3));
    assert_eq!(scopes.means(value("a")), local(2));
}

#[test]
fn the_error_says_what_a_name_is_used_as() {
    use PathUse::*;
    let mut all = Crate::new();
    let mut root = all.names.start(Expansion::ROOT);
    all.module(&root, "m");
    all.function(&root, "f", WrittenVis::Public);
    let (name, def) = (all.ident("rules"), all.def(DefKind::Macro(Uses::CALL)));
    all.names.macro_rules(&mut root, name, def, false);
    let mut scopes = all.bodies(root);
    let uses = [Type, Trait, Bound, Value, Pattern, TuplePattern, Struct, Opaque, External, Module];
    // 0 stands for no error.
    for (name, errors) in [
        ("f", [573, 404, 404, 0, 532, 532, 574, 573, 0, 577]),
        ("m", [573, 404, 404, 423, 532, 532, 574, 573, 423, 0]),
        ("nothing", [425, 405, 405, 425, 531, 531, 422, 425, 425, 433]),
    ] {
        for (how, error) in uses.into_iter().zip(errors) {
            scopes.means((name, how));
            assert_eq!(scopes.errors().first(), Some(&error).filter(|&&error| error != 0), "{name} as {how:?}");
        }
    }
    // `rules` without its `!` is something if the macro stands above, and nothing if it does not.
    scopes.means(value("rules"));
    scopes.last_macro(Some(def.number));
    scopes.means(value("rules"));
    assert_eq!(scopes.errors(), [425, 423]);
    scopes.means(value("self"));
    scopes.means(("Self", Type));
    assert_eq!(scopes.implicit_self().def, Def::ERROR);
    assert_eq!(scopes.errors(), [424, 411]);
}

#[test]
fn after_a_failed_glob_nobody_complains_about_names() {
    // Only if the last name of its path is the one that is missing.
    for (glob, more) in [("crate::nowhere::*", 0), ("self::*", 0), ("crate::nowhere::m::*", 1)] {
        let mut all = Crate::new();
        let root = all.names.start(Expansion::ROOT);
        all.import(&root, glob);
        all.names.end(Expansion::ROOT, root);
        all.names.resolve_imports();
        all.names.finish();
        let faults = all.names.faults.len();
        assert_eq!(faults, 1, "{glob}");
        let mut scopes = Scopes::new(&mut all.names);
        assert_eq!(scopes.means(value("a")), Def::ERROR);
        assert_eq!(scopes.names.faults.len(), faults + more, "{glob}");
    }
}

#[test]
fn what_an_old_derive_made_sees_the_module_around_it() {
    // `fn f() {}  #[derive(D)] struct S;`, where the derive writes `mod made { … f() … }` without `use super::*;`.
    for (how, is_found) in [(Use::Derive, true), (Use::Attribute, false)] {
        let mut all = Crate::new();
        let root = all.names.start(Expansion::ROOT);
        let f = all.function(&root, "f", WrittenVis::Inherited);
        let data = ExpansionData { call: Context::ROOT, edition: Edition::E2021 };
        let home = Home::Module(ModuleId::ROOT);
        let origin = Origin { parent: Expansion::ROOT, how: Some(how), home, is_local_inside: false };
        let call = all.names.contexts.add_expansion(data, origin);
        all.names.call(&root, call, false);
        let inside = all.names.start(call);
        let made = all.module(&inside, "made");
        all.names.end(call, inside);
        let mut scopes = all.bodies(root);
        scopes.open(Scope::Module(made.module));
        assert_eq!(scopes.means(value("f")), if is_found { f } else { Def::ERROR });
        assert_eq!(scopes.errors().first(), (!is_found).then_some(&425));
        assert_eq!(scopes.names.lints.len(), usize::from(is_found));
    }
}
