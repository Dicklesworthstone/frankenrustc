use std::collections::HashMap;

use super::*;
use crate::config::Config;
use crate::files::Memory;
use crate::names::{Children, ForeignModule, Resolved, Uses};
use crate::piece::Step;

/// No other crate, and a function `twice` that writes what it is called with two times.
#[derive(Default)]
struct Alone {
    words: Words,
    declared: HashMap<Def, (Name, Vec<Name>)>,
    /// The modules in blocks.
    inner: Vec<String>,
    /// The literals in bodies.
    literals: Vec<String>,
    /// The inputs that have to be constants, of every function.
    constant_inputs: Vec<u32>,
}

impl World for Alone {
    fn crate_named(&mut self, _: Name) -> Option<Def> {
        None
    }

    fn joined(&mut self, _: Name, _: Name) -> Name {
        unreachable!("no crate has such a name")
    }

    fn module(&mut self, _: Def, _: &mut Contexts) -> ForeignModule {
        unreachable!("there is no other crate")
    }

    fn children(&mut self, _: Def, _: &mut Contexts) -> Arc<Children> {
        unreachable!("there is no other crate")
    }

    fn home_of(&mut self, _: Def) -> Def {
        unreachable!("there is no other crate")
    }

    fn helpers(&mut self, of_macro: Def) -> Vec<Name> {
        self.declared.get(&of_macro).map(|(_, helpers)| helpers.clone()).unwrap_or_default()
    }

    fn builtin(&mut self, of_macro: Def) -> Option<Name> {
        self.declared.get(&of_macro).map(|&(name, _)| name)
    }

    fn constant_inputs(&mut self, _: Def) -> Vec<u32> {
        self.constant_inputs.clone()
    }
}

impl Others for Alone {
    fn words(&mut self) -> &mut Words {
        &mut self.words
    }

    fn load(&mut self, _: Def, _: &mut Files, _: &mut Contexts) -> Result<Loaded, Left> {
        unreachable!("there is no other crate")
    }

    fn run(&mut self, _: Expansion, _: &mut Files, _: &mut Contexts, _: &mut Output) -> Result<Range<usize>, Left> {
        Err(Left::Unknown("run".to_owned()))
    }

    fn declare(&mut self, of_macro: Def, builtin: Name, helpers: &[Name]) {
        self.declared.insert(of_macro, (builtin, helpers.to_vec()));
    }

    fn variable(&mut self, name: &str) -> Option<String> {
        (name == "OUT").then(|| "out".to_owned())
    }

    fn has_feature(&mut self, name: &str) -> bool {
        // These change what macros write, and what names mean.
        !name.starts_with("generic_") && !name.starts_with("gca_")
    }

    fn literal(&mut self, literal: Literal<'_>) {
        self.literals.push(match literal {
            Literal::Token(tokens, token) if tokens.list[token as usize].is_unknown() => "?".to_owned(),
            Literal::Token(tokens, token) => tokens.text(token).to_owned(),
            Literal::Value(Value::Text(text)) => format!("={text}"),
            Literal::Value(Value::Number(number)) => format!("={number}"),
            Literal::Value(Value::Bool(value)) => format!("={value}"),
            Literal::Value(value) => format!("{value:?}"),
            Literal::Format(pieces) => format!("{pieces:?}"),
        });
    }

    fn taken(&mut self, _: Expansion, _: Option<Expansion>, piece: &Piece, _: &Contexts) {
        let mut is_in_block = false;
        for step in &piece.steps {
            match step {
                Step::OpenBlock(..) => is_in_block = true,
                Step::Attribute(name) if self.words.text(name.name) == "doc" => self.inner.push("doc".to_owned()),
                Step::OpenModule { name, .. } if is_in_block => self.inner.push(self.words.text(name.name).to_owned()),
                _ => {}
            }
        }
    }
}

/// The macros of the compiler, as `core` declares them.
const LIBRARY: &str = r#"
#[macro_use]
mod library {
    #[rustc_builtin_macro] macro_rules! concat { ($($x:tt)*) => {} }
    #[rustc_builtin_macro] macro_rules! env { ($($x:tt)*) => {} }
    #[rustc_builtin_macro] macro_rules! include { ($($x:tt)*) => {} }
    #[rustc_builtin_macro] macro_rules! include_str { ($($x:tt)*) => {} }
    #[rustc_builtin_macro] macro_rules! stringify { ($($x:tt)*) => {} }
    #[rustc_builtin_macro] macro_rules! concat_bytes { ($($x:tt)*) => {} }
    #[rustc_builtin_macro] macro_rules! line { () => {} }
    #[rustc_builtin_macro] macro_rules! column { () => {} }
    #[rustc_builtin_macro] macro_rules! file { () => {} }
    #[rustc_builtin_macro] macro_rules! module_path { () => {} }
    #[rustc_builtin_macro] macro_rules! cfg { ($($x:tt)*) => {} }
    #[rustc_builtin_macro] macro_rules! cfg_select { ($($x:tt)*) => {} }
    #[rustc_builtin_macro] macro_rules! format_args { ($($x:tt)*) => {} }
    #[rustc_builtin_macro] macro_rules! assert { ($($x:tt)*) => {} }
    #[rustc_builtin_macro(core_panic)] #[allow_internal_unstable(edition_panic)] macro_rules! panic { ($($x:tt)*) => {} }
}
#[rustc_builtin_macro] pub macro derive($item:item) {}
#[rustc_builtin_macro] pub macro test($item:item) {}
#[rustc_builtin_macro] pub macro Clone($item:item) {}
#[rustc_builtin_macro(Default, attributes(default))] pub macro Default($item:item) {}
pub mod panic {
    pub macro panic_2015($($x:tt)*) { { mod of_2015 {} ($($x)*) } }
    pub macro panic_2021($($x:tt)*) { { mod of_2021 {} ($($x)*) } }
}
"#;

/// A crate with these files, all of it expanded.
fn crate_of(edition: Edition, is_test: bool, files: &[(&str, &str)]) -> Result<Crate<'static, Alone>, Left> {
    let mut world = Alone::default();
    let mut config = Config::new([1, 90, 0]);
    config.set("yes", None);
    let add = |name: &str, world: &mut Alone| world.words.add(name);
    let names = "allow allow_internal_unstable cfg cfg_attr doc ignore macro_export macro_use no_core path \
                 rustc_builtin_macro rustc_macro_transparency should_panic";
    let attributes: Vec<Name> = names.split(' ').map(|name| add(name, &mut world)).collect();
    let builtins = [
        ("derive", Uses::ATTRIBUTE),
        ("test", Uses::ATTRIBUTE),
        ("Clone", Uses::DERIVE),
        ("Default", Uses::DERIVE),
    ]
    .into_iter()
    .chain(
        "concat concat_bytes env include include_str stringify line column file module_path cfg cfg_select format_args assert"
            .split(' ')
            .map(|name| (name, Uses::CALL)),
    )
    .map(|(name, uses)| (add(name, &mut world), uses))
    .collect();
    let rules = Box::leak(Box::new(Rules {
        config,
        is_test,
        aborts_tests: false,
        attributes: attributes.iter().copied().collect(),
        builtins,
        edition,
        crate_name: "krate".to_owned(),
        remaps: vec![("old".into(), "new".into())],
    }));
    let options = Options {
        edition,
        root: Def { kind: DefKind::Module, number: 0 },
        no_prelude: true,
        crates: &[],
        open_crates: &[],
        attributes: &attributes,
        tools: &[],
        primitives: &[],
        imports_members: false,
    };
    let (root, text) = files[0];
    let first = (root, format!("#![no_core]\n{LIBRARY}{text}"));
    let made = std::iter::once(first).chain(files[1..].iter().map(|&(path, text)| (path, text.to_owned())));
    let made = Memory(made.map(|(path, text)| (path.into(), text)).collect());
    let mut krate = Crate::new(world, &options, rules, Files::new(edition, Box::new(made)), 20);
    krate.expand(Path::new(root))?;
    Ok(krate)
}

/// The modules and functions of a crate, one module after the other, except for those of the library. Behind `|` are the
/// modules in blocks, in the order in which they are found.
fn try_expand(edition: Edition, files: &[(&str, &str)]) -> Result<String, Left> {
    crate_of(edition, false, files).map(shown)
}

fn shown(mut krate: Crate<'static, Alone>) -> String {
    let mut lines = Vec::new();
    for (_, names) in krate.names.modules() {
        let mut found: Vec<_> = names
            .iter()
            .filter(|named| matches!(named.meaning.def.kind, DefKind::Module | DefKind::Function | DefKind::Struct))
            .map(|named| krate.names.world.words.text(named.key.name).to_owned())
            .filter(|name| !["library", "panic"].contains(&name.as_str()))
            .collect();
        found.sort();
        if !found.is_empty() {
            lines.push(found.join(" "));
        }
    }
    let mut all = lines.join("; ");
    if !krate.names.world.inner.is_empty() {
        all = format!("{all} | {}", krate.names.world.inner.join(" "));
    }
    all
}

fn expand(text: &str) -> String {
    try_expand(Edition::E2021, &[("lib.rs", text)]).expect("nothing is wrong")
}

fn fails(text: &str) -> Left {
    try_expand(Edition::E2021, &[("lib.rs", text)]).expect_err("something is wrong")
}

#[test]
fn macros_make_macros_and_items() {
    let text = "
        macro_rules! make { ($name:ident $d:tt) => { macro_rules! $name { ($d($d n:ident)*) => { $d(fn $d n() {})* } } } }
        make!(functions $);
        functions!(a b);
        mod m { functions! { c } mod n { functions![d]; } }";
    assert_eq!(expand(text), "a b m; c n; d");
}

#[test]
fn a_call_waits_for_a_macro_that_another_call_makes() {
    let text = "
        use m::*;
        late!();
        mod m {
            macro_rules! define { () => { pub macro late() { fn found() {} } } }
            define!();
        }";
    assert_eq!(expand(text), "found m");
}

#[test]
fn macros_in_bodies_are_expanded_too() {
    let text = "
        macro_rules! inner { ($e:expr) => { { mod inside {} $e } } }
        fn f() -> u8 { inner!(1 + inner!(2)) }";
    assert_eq!(expand(text), "f | inside inside");
}

#[test]
fn attributes_and_derives_come_one_after_the_other() {
    let text = "
        #[derive(Clone, Default)]
        #[derive(Clone)]
        enum E { #[default] A }
        #[test]
        fn is_gone() {}
        #[derive(Clone)] struct S;";
    assert_eq!(expand(text), "S");
    // The derives of the compiler are still to be written, and nothing has waited for them.
    let krate = crate_of(Edition::E2021, false, &[("lib.rs", text)]).expect("nothing is wrong");
    assert_eq!(krate.impls.len(), 4);
    assert_eq!(fails("#[derive(Clone)] enum E { #[default] A }"), Left::NoMacro("default".to_owned()));
    assert_eq!(fails("#[derive(Copy)] struct S;"), Left::NoMacro("Copy".to_owned()));
}

#[test]
fn arguments_are_expanded_first() {
    let text = r#"
        macro_rules! name { ($x:literal) => { concat!($x, ".rs") } }
        include!(name!("other"));
        include!(concat!(env!("OUT"), "/", "made.rs"));"#;
    let files =
        [("src/lib.rs", text), ("src/other.rs", "mod a { fn b() {} }"), ("src/out/made.rs", "fn made() {} mod next;")];
    let mut files = files.to_vec();
    files.push(("src/out/next.rs", "fn last() {}"));
    assert_eq!(try_expand(Edition::E2021, &files), Ok("a made next; b; last".to_owned()));
    assert_eq!(fails(r#"include!(concat!("a", b));"#), Left::Unknown("an argument that is no literal".to_owned()));
}

#[test]
fn a_panic_has_the_edition_of_who_calls_it() {
    let text = r#"
        macro_rules! m { () => { fn f() { panic!("{}", { mod a {} 1 }); assert!(true, "no"); assert!({ mod b {} true }) } } }
        m!();"#;
    let with = |edition| try_expand(edition, &[("lib.rs", text)]).expect("nothing is wrong");
    assert_eq!(with(Edition::E2018), "f | of_2015 a of_2015 b");
    assert_eq!(with(Edition::E2021), "f | of_2021 a of_2021 b");
}

#[test]
fn one_branch_of_a_selection_stays() {
    let text = "
        cfg_select! { no => { fn a() {} } yes => { fn b() {} } _ => { fn c() {} } }
        cfg_select! { no => { fn d() {} }, _ => { fn e() {} } }";
    assert_eq!(expand(text), "b e");
    assert!(matches!(fails("cfg_select! { no => {} }"), Left::Wrong(_)));
}

#[test]
fn documentation_in_a_selection_stays_what_it_is() {
    let text = r#"cfg_select! { _ => { /** text */ #[doc = ""] mod b {} } }"#;
    assert_eq!(expand(text), "b | doc");
}

#[test]
fn the_library_has_syntax_of_its_own() {
    let text = "
        macro_rules! offset { ($t:ty, $($f:expr)+ $(,)?) => { const { k#offset_of($t, $($f)+) } } }
        fn f() -> usize { offset!([u8; { mod a {} 1 }], b.0.c) + offset!(T, 0.1) }";
    assert_eq!(expand(text), "f | a");
    let ranges = "
        macro_rules! ranged { ($($x:tt)*) => { k#pattern_type($($x)*) } }
        struct S(ranged!(u8 is 1..=9 | 20..), ranged!(*const T is !null));";
    assert_eq!(expand(ranges), "S");
    let others = "
        macro_rules! gca { ($e:expr) => { k#gca($e) } }
        macro_rules! deref { ($p:pat) => { k#deref($p) } }
        fn f(deref!([_, 1..=2]): gca!({ mod c {} 1 })) -> u8 { gca!({ mod d {} 1 }) }";
    assert_eq!(expand(others), "f | c d");
    let wrong = "macro_rules! offset { ($f:expr) => { k#offset_of(T, $f) } } const A: usize = offset!(a());";
    assert!(matches!(fails(wrong), Left::Syntax(Stop { why: parse::Why::Unknown, .. })));
}

#[test]
fn a_call_with_a_pasted_name_was_written_by_who_pasted_it() {
    // `$m` belongs to the inner macro, although its name does not.
    let text = "
        macro_rules! nothing { () => {} }
        macro_rules! inner { ($m:ident) => { $m!(); } }
        macro_rules! outer { ($m:ident) => { inner!($m); } }
        outer!(nothing);";
    let krate = crate_of(Edition::E2021, false, &[("lib.rs", text)]).expect("nothing is wrong");
    let contexts = &krate.names.contexts;
    let writer = contexts.hygiene.call_of(krate.last);
    let (_, by, _) = contexts.hygiene.without_last(writer).expect("a macro wrote it");
    assert_eq!(by, contexts.origin(krate.last).parent);
}

#[test]
fn tests_are_only_in_a_test_build() {
    let build = |is_test, text| crate_of(Edition::E2021, is_test, &[("lib.rs", text)]).map(shown);
    let text = "#[test] fn a() { mod b {} } fn c() { #[test] fn d() {} mod e {} } fn main() {}";
    assert_eq!(build(false, text), Ok("c main | e".to_owned()));
    // The harness has a `main` of its own.
    assert_eq!(build(true, text), Ok("a c main main | e b".to_owned()));
    for wrong in [
        "#[test] fn a(b: u8) {}",
        "#[test] fn a<T>() {}",
        "#[test] unsafe fn a() {}",
        "#[test] #[should_panic] fn a() -> u8 { 1 }",
        "#[test] struct A;",
    ] {
        assert!(matches!(build(true, wrong), Err(Left::Unknown(_))), "{wrong}");
    }
    assert!(matches!(build(false, "#[test] struct A;"), Err(Left::Unknown(_))));
}

#[test]
fn what_cannot_be_expanded_is_left() {
    assert_eq!(fails("macro_rules! m { () => { m!(); } } m!();"), Left::TooDeep);
    assert_eq!(fails("macro_rules! m { (a) => {} } m!(b);"), Left::Miss(Miss::NoRule));
    assert_eq!(fails("nothing!();"), Left::NoMacro("nothing".to_owned()));
    for wrong in
        ["\"{}\"", "\"{\"", "\"\", 1", "\"{a}\", a = 1, a = 2", "concat!(\"{\", 1, \"}\"), 1", "concat!(\"{a}\")", "1"]
    {
        assert!(matches!(fails(&format!("fn f() {{ format_args!({wrong}) }}")), Left::Unknown(_)), "{wrong}");
    }
    assert!(matches!(fails("macro_rules! m { () => { fn } } m!();"), Left::Syntax(_)));
}

/// The literals in the bodies of a file that is a module `a`, with `=` before those that a macro made.
fn literals(text: &str, others: &[(&str, &str)]) -> String {
    let files = [&[("old/lib.rs", "mod a;"), ("old/a.rs", text)], others].concat();
    let krate = crate_of(Edition::E2021, false, &files);
    let mut krate = krate.unwrap_or_else(|left| panic!("{text}: {left:?}"));
    krate.names.finish();
    krate.bodies().expect("all names are plain");
    krate.names.world.literals.join("; ")
}

#[test]
fn a_macro_says_where_the_outermost_call_stands() {
    let text = "macro_rules! m { ($x:expr) => { ($x, line!(), column!()) } } fn f() {
        1; line!(); (file!(), column!());
        /* é */ line!(); column!();
        m!(line!());
            m!(column!());
        include!(\"b.rs\");
        concat!(line!(), ':', file!())
    }";
    assert_eq!(
        literals(text, &[("old/b.rs", "(line!(),\n m!(file!()))")]),
        "1; =2; =new/a.rs; =31; =3; =26; =4; =4; =9; =16; =5; =13; =1; =new/b.rs; =2; =2; =7:new/a.rs"
    );
}

#[test]
fn a_macro_says_which_modules_are_around_it() {
    let text = "mod r#async { fn f() { module_path!(); mod b { fn g() { module_path!() } } } }
        fn f() { include!(\"b.rs\") }
        macro_rules! m { ($x:expr) => { mod c { fn f() { ($x, module_path!()) } } } }
        m!(module_path!());";
    assert_eq!(
        literals(text, &[("old/b.rs", "module_path!()")]),
        "=krate::a::r#async; =krate::a::r#async::b; =krate::a; =krate::a::c; =krate::a::c"
    );
}

#[test]
fn a_macro_says_what_it_is_called_with() {
    let text = r#"macro_rules! m { (#[$x:meta]) => { stringify!($x) }; ($x:expr) => { stringify!($x, $x) } } fn f() {
        stringify!(a+b , "c"  'd');
        concat!(stringify!(a :: b), 1, -2, 'c', true, include_str!("b.txt"), env!("OUT"), cfg!(yes));
        cfg!(no);
        m!(a + b);
        include_str!("b.txt");
        assert!(true);
        m!(/** say "a" */);
        concat_bytes!(b'a', b"\xff", [1, b'\n'], [2u8; 3]);
    }"#;
    assert_eq!(
        literals(text, &[("old/b.txt", "é\n")]),
        "=a+b, \"c\" 'd'; =a :: b1-2ctrueé\nouttrue; =false; =a + b, a + b; TextOf(\"old/b.txt\"); true; ?; =doc = r#\" say \"a\" \"#; \
         Bytes([97, 255, 1, 10, 2, 2, 2])"
    );
}

#[test]
fn a_test_says_its_name_and_its_place() {
    let text = "mod r#async { use crate::test;
          #[test] #[should_panic(expected = \"a\\\"b\")] fn long() {}
          #[test] #[ignore = \"c\"] fn r#fn() {}
        }";
    let krate = crate_of(Edition::E2021, true, &[("old/lib.rs", "mod a;"), ("old/a.rs", text)]);
    let mut krate = krate.unwrap_or_else(|left| panic!("{left:?}"));
    krate.names.finish();
    krate.bodies().expect("all names are plain");
    assert_eq!(
        krate.names.world.literals.join(" "),
        "\"a::r#async::long\" false \"new/a.rs\" 2usize 57usize 2usize 61usize false false \"a\\\"b\" \
         \"a::r#async::r#fn\" true \"c\" \"new/a.rs\" 3usize 38usize 3usize 42usize false false"
    );
}

/// What the names in signatures and bodies mean, in the order of the walk. Each variable and parameter has a number, and `?`
/// means nothing.
fn meanings(files: &[(&str, &str)]) -> String {
    meanings_with(files, &[])
}

/// The same if some inputs of each function that is called are constants.
fn meanings_with(files: &[(&str, &str)], constant_inputs: &[u32]) -> String {
    let krate = crate_of(Edition::E2021, false, files);
    let mut krate = krate.unwrap_or_else(|left| panic!("{files:?}: {left:?}"));
    krate.names.world.constant_inputs = constant_inputs.to_vec();
    krate.names.finish();
    let found = krate.bodies().expect("all names are plain");
    let mut numbers = HashMap::new();
    let shown = found.paths.iter().map(|&(node, Resolved { def, left })| {
        assert_eq!(left, 0);
        let next = numbers.len() + 1;
        let what = match def.kind {
            DefKind::Error => "?".to_owned(),
            DefKind::Local | DefKind::TypeParam | DefKind::ConstantParam => {
                numbers.entry(def.number).or_insert(next).to_string()
            }
            kind => format!("={kind:?}"),
        };
        format!("{}{what}", krate.text_of(node))
    });
    shown.collect::<Vec<_>>().join(" ")
}

#[test]
fn each_argument_counts_once_if_it_is_there() {
    let text = "
        macro_rules! same { ($x:expr) => { $x } }
        fn f(a: S) { f(line!(), a, a); f(format_args!(\"{a} {}\", a), a, a); f(#[cfg(no)] a, same!(a), a, a); }";
    assert_eq!(
        meanings_with(&[("lib.rs", text)], &[1]),
        "a1 S? f=Function a? a1 f=Function a1 a1 a? a1 f=Function a1 a? a1"
    );
}

#[test]
fn names_mean_what_they_mean_where_they_were_written() {
    for (text, expected) in [
        // First the arguments, then what the text names.
        ("fn f(a: S, b: S) { format_args!(\"{a} {} {b:a$} {c}\", b, c = a) }", "a1 b2 S=Struct S=Struct b2 a1 a1 b2"),
        (
            "macro_rules! m { ($x:ident) => {{ let x = $x; format_args!(\"{x} {}\", x) }} } fn f(x: S) { m!(x) }",
            "x1 S=Struct x1 x2 x2 x2",
        ),
        // What a format says can come from anywhere, and then it has to fit its arguments.
        (
            "macro_rules! m { ($t:ty, $l:literal) => { format_args!(concat!(stringify!($t), \"{}\", -$l, '{', \"0}\"), S) } }
             fn f() { m!(u8, 1); format_args!(include_str!(\"says.txt\"), a = S) }",
            "S=UnitConstructor S=UnitConstructor",
        ),
        // Here the text is that of the function, and does not see what the macro calls `x`.
        (
            "macro_rules! m { ($t:literal) => {{ let x = 1; format_args!($t) }} } fn f(x: S) { m!(\"{x}\") }",
            "x1 S=Struct x2 x1",
        ),
        // The type of an `impl` can be a call, as its members can.
        (
            "macro_rules! t { ($t:ident) => { G<$t> } } macro_rules! m { () => { fn m(self) -> G<Self> { G } } }
             struct G<T>; impl<T> t!(T) { m!(); }",
            "T1 T2 G=Struct T2 self3 self=SelfType G=Struct Self=SelfType G=UnitConstructor",
        ),
        // A constant sees `N` if it says nothing else. What makes nothing does not count, but a `;` does.
        (
            "macro_rules! no { () => {} } macro_rules! n { () => { N } } struct L<const N: S>;
             fn f<const N: S>() -> L<{ no! {} n!() }> {} fn g<const N: S>() -> L<{ no!(); n!() }> {}",
            "N1 S=Struct N2 S=Struct L=Struct N2 N3 S=Struct L=Struct N?",
        ),
        // A pattern can be all that a macro makes. A `$e:expr` in one is no pattern.
        (
            "enum E { A } macro_rules! p { () => { E::A } } macro_rules! e { ($e:expr) => { match 1 { $e => 1 } } }
             fn f(p!(): E, a: S) { e!(a) }",
            "E=UnitConstructor a1 E=Enum S=Struct a1",
        ),
        // What an attribute takes away has no names.
        (
            "fn f(#[cfg(no)] a: S, #[cfg(yes)] b: S) { #[cfg(no)] a; #[cfg(yes)] b; g(#[cfg(no)] a, b) } fn g(_: S) {}",
            "b1 S=Struct b1 g=Function b1 S=Struct",
        ),
    ] {
        let files = [("lib.rs", &*format!("struct S; {text}")), ("says.txt", "{a}")];
        assert_eq!(meanings(&files), expected, "{text}");
    }
    let files = [
        ("lib.rs", "mod gone; #[path = \"b.rs\"] mod there; fn f() -> there::S {}"),
        ("gone.rs", "#![cfg(no)] fn f() -> nothing {}"),
        ("b.rs", "pub struct S; const C: S = S;"),
    ];
    assert_eq!(meanings(&files), "S=Struct S=UnitConstructor there=Struct");
}

#[test]
fn a_label_leads_to_the_loop_of_who_wrote_it() {
    let text =
        "macro_rules! m { ($l:lifetime) => { 'a: loop { break $l; continue 'a; } } } fn f() { 'a: loop { m!('a); } }";
    let mut krate = crate_of(Edition::E2021, false, &[("lib.rs", text)]).expect("nothing is wrong");
    krate.names.finish();
    let found = krate.bodies().expect("all names are plain");
    let in_file = |node: u32| (node as usize) < krate.files.list[0].tree.nodes.len();
    let targets: Vec<_> = found.jumps.iter().map(|&(_, target)| in_file(target.expect("there is a loop"))).collect();
    assert_eq!(targets, [true, false]);
}
