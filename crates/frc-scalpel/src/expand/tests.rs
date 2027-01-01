use std::collections::HashMap;

use super::*;
use crate::config::Config;
use crate::crew::Shuffled;
use crate::files::Memory;
use crate::lex::lex;
use crate::names::{Children, ForeignModule, Lifetime, Resolved, Uses, What};
use crate::piece::{Hint, Step};
use crate::print::plain;
use crate::text::Text;
use crate::tree::NodeKind;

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

    fn lifetimes(&mut self, _: Def) -> u32 {
        0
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

impl Shared for Alone {
    type Own = Alone;

    fn own(&self) -> Alone {
        let (words, declared) = (self.words.clone(), self.declared.clone());
        Alone { words, declared, constant_inputs: self.constant_inputs.clone(), ..Alone::default() }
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
    #[rustc_builtin_macro] macro_rules! global_asm { ($($x:tt)*) => {} }
    #[rustc_builtin_macro(core_panic)] #[allow_internal_unstable(edition_panic)] macro_rules! panic { ($($x:tt)*) => {} }
}
#[rustc_builtin_macro] pub macro derive($item:item) {}
#[rustc_builtin_macro] pub macro derive_const($item:item) {}
#[rustc_builtin_macro] pub macro test($item:item) {}
#[rustc_builtin_macro] pub macro define_opaque($item:item) {}
#[rustc_builtin_macro] pub macro Clone($item:item) {}
#[rustc_builtin_macro] pub macro Copy($item:item) {}
#[rustc_builtin_macro] pub macro Debug($item:item) {}
#[rustc_builtin_macro] pub macro Eq($item:item) {}
#[rustc_builtin_macro] pub macro Hash($item:item) {}
#[rustc_builtin_macro] pub macro Ord($item:item) {}
#[rustc_builtin_macro] pub macro PartialEq($item:item) {}
#[rustc_builtin_macro] pub macro PartialOrd($item:item) {}
#[rustc_builtin_macro(Default, attributes(default))] pub macro Default($item:item) {}
pub mod panic {
    pub macro panic_2015($($x:tt)*) { { mod of_2015 {} ($($x)*) } }
    pub macro panic_2021($($x:tt)*) { { mod of_2021 {} ($($x)*) } }
}
"#;

/// A crate with these files, all of it expanded.
fn crate_of(edition: Edition, is_test: bool, files: &[(&str, &str)]) -> Result<Crate<'static, Alone>, Left> {
    crate_by(&crate::crew::Alone, edition, is_test, files, 20)
}

fn crate_by(
    crew: &dyn Crew,
    edition: Edition,
    is_test: bool,
    files: &[(&str, &str)],
    deepest: u32,
) -> Result<Crate<'static, Alone>, Left> {
    let mut world = Alone::default();
    let mut config = Config::new([1, 90, 0]);
    config.set("yes", None);
    let add = |name: &str, world: &mut Alone| world.words.add(name);
    let names = "allow allow_internal_unstable cfg cfg_attr doc ignore macro_export macro_use no_core non_exhaustive \
                 path repr rustc_builtin_macro rustc_macro_transparency should_panic";
    let attributes: Vec<Name> = names.split(' ').map(|name| add(name, &mut world)).collect();
    let calls = "concat concat_bytes env include include_str stringify line column file module_path cfg cfg_select \
                 format_args assert global_asm";
    let derives = "Clone Copy Debug Default Eq Hash Ord PartialEq PartialOrd";
    let all =
        [("derive derive_const test define_opaque", Uses::ATTRIBUTE), (derives, Uses::DERIVE), (calls, Uses::CALL)];
    let builtins = all.iter().flat_map(|&(names, uses)| names.split(' ').map(move |name| (name, uses)));
    let builtins = builtins.map(|(name, uses)| (add(name, &mut world), uses)).collect();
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
    let mut krate = Crate::new(world, &options, rules, Files::new(edition, Box::new(made)), deepest);
    krate.expand_with(Path::new(root), crew)?;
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
    let mut krate = crate_of(Edition::E2021, false, &[("lib.rs", text)]).expect("nothing is wrong");
    assert_eq!(krate.derived(|_, _| String::new()).len(), 4);
    assert_eq!(fails("#[derive(Clone)] enum E { #[default] A }"), Left::NoMacro("default".to_owned()));
    assert_eq!(fails("#[derive(Move)] struct S;"), Left::NoMacro("Move".to_owned()));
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
    assert_eq!(with(Edition::E2018), "f | b of_2015 a of_2015");
    assert_eq!(with(Edition::E2021), "f | b of_2021 a of_2021");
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

/// What the lifetimes of a crate stand for, in the order of the walk. Each parameter has a number, and one that nobody wrote
/// has a letter and what it belongs to. `_` is found later, `!` is `'static`, and `?` is wrong. At the end are the errors.
fn lifetimes(text: &str) -> String {
    let krate = crate_of(Edition::E2021, false, &[("lib.rs", &format!("struct S; {text}"))]);
    let mut krate = krate.unwrap_or_else(|left| panic!("{text}: {left:?}"));
    krate.names.finish();
    let found = krate.bodies().expect("all names are plain");
    let mut numbers = HashMap::new();
    let shown = found.lifetimes.iter().map(|&(node, lifetime)| {
        let next = numbers.len() + 1;
        let what = match lifetime {
            Lifetime::Static => "!".to_owned(),
            Lifetime::Param(param) => numbers.entry(param).or_insert(next).to_string(),
            Lifetime::Hidden(at) => {
                format!("{}({})", (b'A' + at as u8) as char, krate.text_of(found.hidden[at as usize]))
            }
            Lifetime::Inferred => "_".to_owned(),
            Lifetime::Error => "?".to_owned(),
        };
        format!("{}{what}", krate.text_of(node))
    });
    let shown: Vec<_> = shown.collect();
    let faults = found.faults.iter().map(|fault| match fault.what {
        What::Error(number) => number.to_string(),
        ref other => format!("{other:?}"),
    });
    let faults: Vec<_> = faults.collect();
    format!("{} {}", shown.join(" "), faults.join(" ")).trim_end().to_owned()
}

#[test]
fn a_lifetime_that_is_left_out_is_a_parameter_or_one_of_the_inputs() {
    for (text, expected) in [
        ("fn f<'a, 'b: 'a>(a: &'a S, b: &S) -> &'b S where 'b: 'a { a }", "'a1 'b2 'a1 'b2 'a1 'a1 &A(f) 'b2"),
        // The output has the only one of the inputs, or that of `self`.
        ("fn f(a: &S, b: S) -> &S { let c: &S = a; c }", "&A(f) &A(f) &_"),
        ("fn f<'a>(a: &'a &'a S) -> &S { a }", "'a1 'a1 'a1 &1"),
        ("fn f(a: &'static S) -> &S { a }", "'static! &!"),
        ("fn f(a: &'r#static S) -> &S { a }", "'r#static! &!"),
        ("fn f(a: &'static S, b: &'static S) -> &S { a }", "'static! 'static! &? 106"),
        ("fn f(a: &S, b: &S) -> &S { a }", "&A(f) &B(f) &? 106"),
        ("fn f() -> &S { S }", "&? 106"),
        ("trait T { fn f(&self, a: &S) -> &S; fn g(self, a: &S) -> &S; }", "selfA(f) &B(f) &A(f) &C(g) &C(g)"),
        ("struct P<T>(T); trait T { fn f(self: P<&Self>, a: &S) -> &S; }", "&A(f) &B(f) &A(f)"),
        ("trait T { fn f<'a>(self: &'a &Self, a: &S) -> &S; }", "'a1 'a1 &A(f) &B(f) &? 106"),
        // Here the type of the `impl` is as good as `Self`, but only if it is its plain name.
        ("impl S { fn f(self: &S, a: &S) -> &S { a } }", "&A(f) &B(f) &A(f)"),
        ("struct P<T>(T); impl P<S> { fn f(self: &S, a: &P<S>) -> &S { a } }", "&A(f) &B(f) &B(f)"),
        // A path says nothing about it, except in an `async fn` or the head of an `impl`.
        ("struct R<'a>(&'a S); fn f(a: R) -> R { let b: R = a; b }", "'a1 'a1 RA(f) RA(f) R_"),
        ("struct R<'a>(&'a S); async fn f(a: R) {}", "'a1 'a1 R? 726"),
        ("struct R<'a>(&'a S); impl R { fn f(a: R<'_>) -> R { a } }", "'a1 'a1 R? '_A(f) RA(f) 726"),
        ("struct R<'a>(&'a S); impl R<'_> { const C: &S = &S; const D: R = R(&S); }", "'a1 'a1 '_A(impl) &! R? 726"),
        ("struct R<'a, T = S>(&'a T); fn f(a: R<S>, b: R<'static>) {}", "'a1 'a1 RA(f) 'static!"),
        ("struct R<#[cfg(no)] 'a, 'b>(&'b S); fn f(a: R) {}", "'b1 'b1 RA(f)"),
        (
            "macro_rules! m { () => { type A; } } trait T<'a> { m!(); } fn f<X: for<'b> T<'b>>(a: <X as T>::A) -> &S { a }",
            "'a1 'b2 'b2 <A(f) &A(f)",
        ),
        // `Fn(&S)` has parameters of its own, and so has `fn(&S)`.
        ("trait F<A> {} fn f<'b>(a: &S, b: fn(&S) -> &S) -> &S { a }", "'b1 &A(f) &B(fn) &B(fn) &A(f)"),
        ("trait F<A> {} fn f(a: impl F(&S) -> &S, b: &S) -> &S { b }", "&A(F) &A(F) &B(f) &B(f)"),
        ("trait F<A> {} struct D(Box<dyn F(&S) -> S>); struct Box<T: ?Sized>(T); trait Sized {}", "&A(F)"),
        // Lifetimes in an `impl` type do not count, and those of a `for` neither.
        ("trait A<'a> {} fn f<'a>(a: impl A<'a>, b: &S) -> &S { b }", "'a1 'a2 'a2 &A(f) &A(f)"),
        ("trait A<'a> {} fn f<'a>(a: &dyn for<'b> A<'b>) -> &S { a }", "'a1 'a2 &A(f) 'b3 'b3 &A(f)"),
        ("fn f() { |a: &S, b: S| -> &S { a }; for<'a> |a: &'a S| -> S { S } }", "&A(|) &_ 'a1 'a1"),
        ("const C: &S = &S; static D: &S = { const E: &S = &S; E };", "&! &! &!"),
    ] {
        assert_eq!(lifetimes(text), expected, "{text}");
    }
}

#[test]
fn a_lifetime_is_seen_where_it_was_written() {
    for (text, expected) in [
        ("fn f(a: &'a S) {}", "'a? 261"),
        ("fn f<'a>() { fn g(a: &'a S) {} }", "'a1 'a? 401"),
        ("struct R<'a>(&S, &'a S);", "'a1 &? 'a1 106"),
        ("fn f<'a, 'a>() {}", "'a1 'a? 403"),
        ("struct R<'a>(fn() -> S, for<'a> fn(&'a S));", "'a1 'a? 'a1 496"),
        ("impl<'a> S { fn f<'a>() {} }", "'a1 'a? 496"),
        ("fn f<'static, '_>() {}", "'static? '_? 262 637"),
        ("fn f<T>() where T: F<&S>, '_: 'static {} trait F<A> {}", "&? '_? 'static! 637 637"),
        ("trait A { type B; } impl A for S { type B = &S; }", "&? 637"),
        ("struct P<const N: &'static S>; struct Q<'a, const N: &'a S>;", "'static! 'a1 'a? 770"),
        ("struct P<const N: S>; fn f<'a>() -> P<{ let a: &'a S; S }> { P }", "'a1 'a? 0"),
        // A macro with rules knows the lifetimes around it, and the one of a `macro` is another one.
        ("macro_rules! m { ($l:lifetime) => { fn f<'a, $l>(a: &'a &$l S) {} } } m!('b);", "'a1 'b2 'a1 'b2"),
        ("macro_rules! m { ($t:ty) => { fn f<'a>(a: $t) {} } } m!(&'a S);", "'a1 'a1"),
        ("macro_rules! m { () => { &S } } fn f(a: m!()) -> m!() { a }", "&A(f) &A(f)"),
    ] {
        assert_eq!(lifetimes(text), expected, "{text}");
    }
}

#[test]
fn it_does_not_matter_who_walks_over_which_body() {
    // Every kind of thing that has a number of its own, every kind of error, and modules that macros make.
    let text = "
        mod a; use a::Tr as _;
        macro_rules! items { ($($n:ident)*) => { $(pub mod $n { use super::*; pub fn $n(a: &S) -> &S { a.go(); gone; a } })* } }
        items! { x y z }
        struct S;
        impl S {
            fn lend<'a>(&'a self, b: &S) -> &'a S { let c = |d: &S| (d, b.go()); self.stay(); gone2::there(); self }
            fn both(a: &S, b: &S) -> &S { 'l: loop { break 'm; } }
        }
        trait Local { const N: usize; fn stay(&self) -> impl Fn(&S) -> [S; 3] { struct In<'i>(&'i S); impl In<'_> { fn f(&self) {} } |_| loop {} } }
        macro_rules! late { () => { fn in_late(a: &'r S) { same!(a) } } }
        macro_rules! same { ($x:expr) => { $x } }
        late!();
        fn f<const N: usize>(a: [S; N]) where S: Local { mod m { pub struct S; fn g(a: &S, s: gone3) { a.stay(); } } f::<{ 1 + 2 }>(same!(a)); m::S; }";
    let files = [
        ("lib.rs", text),
        ("a.rs", "pub trait Tr { fn go(&self) {} } pub trait Other { fn go(&self); } impl Tr for super::S {} mod b;"),
        (
            "a/b.rs",
            "use super::{Tr, Other}; fn f(a: &crate::S) { a.go(); a.stay(); } fn g(_: &nothing::S, &(b, b): &S) {}",
        ),
    ];
    let mut krate = crate_of(Edition::E2021, false, &files).expect("it can be expanded");
    krate.names.finish();
    krate.names.complaints();
    let mut run = |crew: Option<Shuffled>| {
        let found = match &crew {
            Some(crew) => krate.bodies_with(crew),
            None => krate.bodies(),
        };
        let (faults, lints) = krate.names.complaints();
        let text = |name| krate.names.world.words.text(name).to_owned();
        let faults: Vec<_> = faults.iter().map(|fault| (fault.what, text(fault.name))).collect();
        (found.expect("all names are plain"), faults, lints)
    };
    let alone = run(None);
    let (found, faults, _) = &alone;
    let [items, lists, hidden] = [found.items.len(), found.lists.len(), found.hidden.len()];
    assert_eq!([items, lists, hidden, found.faults.len(), faults.len()], [71, 4, 17, 2, 12]);
    for seed in 0..1000 {
        assert!(run(Some(Shuffled::new(seed))) == alone, "{seed}");
    }
}

#[test]
fn what_is_no_item_but_stands_in_a_module_counts() {
    let text = "
        struct S; type T = S; const N: S = S; macro_rules! same { ($($t:tt)*) => { $($t)* } }
        #[define_opaque(T)] fn f() {}
        global_asm!(\"{} {}\", const N, sym f);
        mod inner { use super::define_opaque; same! { #[define_opaque(super::T)] fn g() {} } same! { global_asm!(\"{}\", sym g); } }";
    let mut krate = crate_of(Edition::E2021, false, &[("lib.rs", text)]).expect("nothing is wrong");
    krate.names.finish();
    let found = krate.bodies().expect("all names are plain");
    // `S` three times, then `T`, `N`, `f`, `super::T` and `g`.
    let kinds: Vec<_> = found.paths.iter().map(|(_, resolved)| resolved.def.kind).collect();
    let [alias, function] = [DefKind::Alias, DefKind::Function];
    assert_eq!(kinds[3..], [alias, DefKind::Constant, function, alias, function]);
    assert!(krate.names.complaints().0.is_empty());
}

#[test]
fn it_does_not_matter_who_reads_what_calls_made() {
    // Calls that are read at once and calls that are collected, words that only macros make, derives, and a module with a
    // file of its own in what a call made.
    let text = "
        macro_rules! items { ($($n:ident)*) => { $(pub mod $n { use super::*; pub fn $n() -> S { same!(S(1)) } })* } }
        macro_rules! same { ($x:expr) => { $x } }
        macro_rules! file { ($n:ident) => { mod $n; } }
        macro_rules! around { ($n:ident) => { mod around { mod $n; fn beside() { twice!(b) } } } }
        macro_rules! list { ($($n:ident)*) => { [$(same!(stringify!($n)), twice!($n)),*] } }
        macro_rules! twice { ($n:ident) => { { let first = 1; let $n = first; same!($n) } } }
        macro_rules! makes { ($n:ident) => { macro_rules! $n { () => { struct Made; impl Made { fn of() { twice!(b); } } } } } }
        #[derive(Clone, Debug, Hash, PartialEq)] pub struct S(u8);
        #[derive(Clone, Copy, Default)] struct G<T: Copy, const N: usize> { a: [T; N], b: T }
        items! { x y z } file! { a } around! { d } file! { b } makes! { later } later! {}
        fn f() { list![u v w]; list![w v]; let same!(q) = twice!(r); loop { assert!(true, \"{q}\"); list![s] } }";
    let files = [
        ("lib.rs", text),
        ("a.rs", "file! { c } fn in_a() { list![in_a] }"),
        ("a/c.rs", "items! { x }"),
        ("b.rs", ""),
        ("around/d.rs", "fn in_d() { list![d] }"),
    ];
    let run = |crew: &dyn Crew| {
        let mut krate = crate_by(crew, Edition::E2021, false, &files, 20).expect("it can be expanded");
        krate.names.finish();
        let found = krate.bodies().expect("all names are plain");
        let pieces: Vec<_> = krate.parts.iter().map(|part| (part.expansion, part.piece.idents.clone())).collect();
        let made: Vec<_> = krate.made.iter().map(|made| (made.first_node, made.by, made.tree.nodes.len())).collect();
        let tokens: Vec<_> = krate.output.tokens.list.iter().map(|token| token.kind).collect();
        (krate.effort, pieces, made, tokens, krate.output.text.clone(), krate.names.complaints(), found)
    };
    let alone = run(&crate::crew::Alone);
    // There are 67 calls, so none of them has to wait.
    assert_eq!(alone.0, Effort { tries: 67, rounds: 4, forced: 0 });
    for seed in 0..1000 {
        assert!(run(&Shuffled::new(seed)) == alone, "{seed}");
    }
}

#[test]
fn a_call_passes_those_that_make_no_macros() {
    let calls = |call: &str| (0..300).map(|n| call.replace('#', &n.to_string())).collect::<String>();
    let macros = "
        macro_rules! item { ($n:ident) => { #[allow(unused)] fn $n() {} } }
        macro_rules! statement { () => { { let a = 1; } } }";
    for text in [calls("item!(a#);"), format!("fn f() {{ {} }}", calls("statement!();"))] {
        let krate = crate_of(Edition::E2021, false, &[("lib.rs", &format!("{macros} {text}"))]);
        let Effort { tries, rounds, forced } = krate.expect("nothing is wrong").effort;
        assert_eq!((tries, forced), (300, 0));
        assert!(rounds <= 5, "{rounds}");
    }

    // Each of these does make one, and what follows gets to see it.
    let macros = "
        macro_rules! f { () => { fn old() { mod old {} } } }
        macro_rules! make { ($d:tt) => { macro_rules! f { () => { fn new() { mod new {} } } } } }
        macro_rules! outer { () => { make!($); } }
        macro_rules! same { ($i:item) => { $i } }
        macro_rules! tokens { ($($t:tt)*) => { $($t)* } }";
    for makes in [
        "make!($);",
        "outer!();",
        "same! { macro_rules! f { () => { fn new() { mod new {} } } } }",
        "same! { #[macro_use] mod inner { make!($); } }",
        "tokens! { #[macro_use] mod inner { outer!(); } }",
        "tokens! { #[cfg_attr(yes, macro_use)] mod inner { make!($); } }",
        "tokens! { mod inner { #![macro_use] make!($); } }",
        "tokens! { mod inner { #![cfg(yes)] #![macro_use] make!($); } }",
        "tokens! { #[path = \"inner.rs\"] mod inner; }",
        "tokens! { tokens! { same! { macro_rules! f { () => { fn new() { mod new {} } } } } } }",
    ] {
        let inner = if makes.contains("mod inner") { "a b inner; " } else { "a b; " };
        let expand = |text: String| {
            let files = [("lib.rs", &*text), ("inner.rs", "#![macro_use] make!($);")];
            try_expand(Edition::E2021, &files).expect("nothing is wrong")
        };
        let found = expand(format!("{macros} mod a {{ f!(); }} {makes} mod b {{ f!(); }}"));
        assert_eq!(found, format!("{inner}old; new | old new"), "{makes}");
        let found = expand(format!("{macros} fn g() {{ f!(); {makes} f!(); }}"));
        let count = |name| found.split(' ').filter(|&found| found == name).count();
        assert_eq!(["old", "new"].map(count), [1, 1], "{makes}: {found}");
    }
    // A module keeps its macros for itself.
    let text = format!("{macros} tokens! {{ mod inner {{ make!($); }} }} f!();");
    assert_eq!(expand(&text), "inner old | old");
}

#[test]
fn macros_in_macros_end_at_the_same_depth_everywhere() {
    let macros = "
        macro_rules! items { () => {}; (a $($r:tt)*) => { items!($($r)*); } }
        macro_rules! expr { () => { 1 }; (a $($r:tt)*) => { expr!($($r)*) } }
        macro_rules! new { () => {}; (a $($r:tt)*) => { macro_rules! m { () => {} } m!(); new!($($r)*); } }
        macro_rules! ty { () => { u8 }; (a $($r:tt)*) => { (ty!($($r)*),) } }
        macro_rules! pat { () => { _ }; (a $($r:tt)*) => { pat!($($r)*) } }
        macro_rules! twice { () => { (twice!(), twice!()) } }
        macro_rules! both { () => { both!(); both!(); } }";
    let places = [
        "items!(#);",
        "fn f() { let _ = expr!(#); }",
        "fn f() { items!(#); }",
        "new!(#);",
        "type T = ty!(#);",
        "fn f() { let pat!(#) = 1; }",
        "mod m { fn f() { struct S; impl S { items!(#); } } }",
    ];
    // rustc was asked about the same programs: it takes each of them one below the limit, and none at the limit.
    for (place, limit) in places.iter().flat_map(|place| [8, 20, 128].map(|limit| (place, limit))) {
        for (depth, left) in [(limit - 1, None), (limit, Some(Left::TooDeep))] {
            let text = format!("{macros} {}", place.replace('#', &"a ".repeat(depth as usize)));
            let made = crate_by(&crate::crew::Alone, Edition::E2021, false, &[("lib.rs", &text)], limit);
            assert_eq!(made.err(), left, "{place} {depth}");
        }
    }
    // What grows without end does not grow for long.
    assert_eq!(fails(&format!("{macros} fn f() {{ twice!() }}")), Left::TooDeep);
    assert_eq!(fails(&format!("{macros} both!();")), Left::TooDeep);
}

/// What later stages see of the items: each with what is in it, what the compiler's attributes say, and for one in another
/// item its place.
fn seen(text: &str) -> String {
    let krate = crate_of(Edition::E2021, false, &[("lib.rs", &format!("struct S; {text}"))]);
    let mut krate = krate.unwrap_or_else(|left| panic!("{text}: {left:?}"));
    krate.names.finish();
    let found = krate.bodies().expect("all names are plain");
    let (all, _) = krate.finish(found);
    let whole = all.whole();
    fn show(whole: Whole<'_>, at: At<'_>) -> String {
        let inside: Vec<_> = whole.list(&at).into_iter().map(|at| show(whole, at)).collect();
        if inside.is_empty() { at.text().to_owned() } else { format!("{}({})", at.text(), inside.join(" ")) }
    }
    let items = all.meanings.items.iter().enumerate().filter_map(|(place, item)| {
        let at = whole.item(item);
        if matches!(at.kind(), NodeKind::Mod | NodeKind::MacroRules | NodeKind::MacroDef) || at.text() == "S" {
            return None;
        }
        let hints = all.hints(&at).map(|hint| match hint {
            Hint::Repr(word, Some(value)) => format!(" #{word}={value}"),
            Hint::Repr(word, None) => format!(" #{word}"),
            other => format!(" {other:?}"),
        });
        let parent = item.parent.map_or_else(String::new, |parent| format!("{}<", place as u32 - parent));
        Some(format!("{parent}{}{}", show(whole, at), hints.collect::<String>()))
    });
    items.collect::<Vec<_>>().join("; ")
}

#[test]
fn later_stages_see_the_tree_without_calls_and_conditions() {
    for (text, expected) in [
        ("struct A { #[cfg(yes)] a: S, #[cfg(no)] b: S, c: S }", "A(a(S) c(S))"),
        // What a call makes stands in its place, also if another call makes it.
        (
            "macro_rules! one { () => { S } } macro_rules! two { () => { one!() } } struct A { a: (S, two!()), b: [S; one!()] }",
            "A(a(((S S)) b([(S S)))",
        ),
        // Members know in what they are, so many places before them.
        (
            "macro_rules! m { ($($a:ident)*) => { $(fn $a();)* } } trait T { m!(a b); #[cfg(no)] fn c(); const D: S; }",
            "T(a b D(S)); 1<a; 2<b; 3<D(S)",
        ),
        ("mod m { fn f() { struct A(S); } }", "f({(A(S(S)))); A(S(S))"),
        // All that the compiler's attributes say, also those under a condition.
        (
            "#[cfg_attr(yes, repr(C, packed(2)))] #[cfg_attr(no, repr(u8))] #[repr(align(0x10))] struct A(S);",
            "A(S(S)) #C #packed=2 #align=0x10",
        ),
        ("macro_rules! m { ($r:ident) => { #[repr($r)] enum E { A } } } m!(u8);", "E(A) #u8"),
    ] {
        assert_eq!(seen(text), expected, "{text}");
    }
}

/// `derives.txt` is what `rustc -Zunpretty=expanded --edition=2024 derives.rs` wrote at 6f5af70d5.
#[test]
fn derives_write_what_rustc_writes() {
    let text = Text::from_str(include_str!("derives.txt"));
    let theirs = plain(lex(&text, Edition::E2024).view(&text), |_| unreachable!("rustc writes the name"));
    let (_, types) =
        include_str!("derives.rs").split_once("\n\n").expect("what the crate says about itself comes first");
    let mut krate = crate_of(Edition::E2024, false, &[("lib.rs", types)]).expect("nothing is wrong");
    let ours = krate.derived(|_, _| ":: core".to_owned());
    for one in &ours {
        let (head, _) = one.split_once('{').expect("it has a body");
        let found = theirs.find(&format!("{head}{{")).unwrap_or_else(|| panic!("rustc has nothing like this: {one}"));
        let theirs = &theirs[found..];
        assert!(theirs.starts_with(one), "rustc writes\n{}\nand not\n{one}", theirs.get(..900).unwrap_or(theirs));
    }
    // Nothing is missing.
    let impls = |text: &String| text.split(' ').filter(|&word| word == "impl").count();
    assert_eq!(ours.iter().map(impls).sum::<usize>(), impls(&theirs));
    assert!(ours.len() > 150, "{}", ours.len());
}

#[test]
fn derives_leave_what_is_wrong_to_rustc() {
    for wrong in [
        "#[derive(Default)] enum E { A }",
        "#[derive(Default)] enum E { #[default] A, #[default] B }",
        "#[derive(Default)] enum E { #[default] A(u8) }",
        "#[derive(Default)] enum E { #[default] #[non_exhaustive] A }",
        "#[derive(Default)] enum E { #[default = 1] A }",
        "#[derive(Default)] struct S { #[default] a: u8 }",
        "#[derive(Debug)] union U { a: u8 }",
        "macro_rules! m { () => { u8 } } #[derive(Clone)] struct S<T>(T, m!());",
    ] {
        let found = try_expand(Edition::E2021, &[("lib.rs", wrong)]);
        assert!(matches!(found, Err(Left::Syntax(_))), "{wrong}: {found:?}");
    }
}
