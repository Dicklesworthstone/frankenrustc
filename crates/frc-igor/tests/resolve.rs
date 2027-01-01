//! Scalpel and rustc find the same meaning for every macro call, every import, every name in a module (plan §9.4), and
//! every path and jump in signatures and bodies (`SCL.07`). Scalpel also expands the same crates by itself, and each piece
//! has to be that of rustc (`SCL.04`, `SCL.08`).

use std::collections::BTreeMap;
use std::path::Path;
use std::process::Command;
use std::sync::LazyLock;

struct Run {
    numbers: BTreeMap<String, u64>,
    findings: BTreeMap<String, Vec<String>>,
    /// What Scalpel found, sorted.
    shown: Vec<String>,
    /// The same for signatures and bodies.
    bodies: Vec<String>,
    /// Why Scalpel does not expand the crate by itself.
    left: Vec<String>,
    messages: String,
}

fn run(program: &str, edition: u32, wrong: Option<&str>) -> Run {
    run_file(&format!("tests/resolve/{program}.rs"), program, edition, wrong, &[])
}

/// Where the procedural macros of `makers.rs` are.
static MAKERS: LazyLock<String> = LazyLock::new(|| {
    let out = Path::new(env!("CARGO_TARGET_TMPDIR")).join("resolve-makers");
    std::fs::create_dir_all(&out).unwrap();
    let mut igor = Command::new(env!("CARGO_BIN_EXE_frc-igor"));
    igor.current_dir(env!("CARGO_MANIFEST_DIR")).args(["tests/resolve/makers.rs", "--edition=2021"]);
    let done = igor.args(["--crate-type=proc-macro", "--out-dir"]).arg(&out).output().unwrap();
    assert!(done.status.success(), "{}", String::from_utf8_lossy(&done.stderr));
    let name = format!("{}makers{}", std::env::consts::DLL_PREFIX, std::env::consts::DLL_SUFFIX);
    format!("--extern=makers={}", out.join(name).display())
});

fn run_file(path: &str, program: &str, edition: u32, wrong: Option<&str>, more: &[&str]) -> Run {
    let folder = format!("resolve-{program}-{edition}-{}{}", wrong.unwrap_or("right"), more.len());
    let out = Path::new(env!("CARGO_TARGET_TMPDIR")).join(folder);
    std::fs::create_dir_all(&out).unwrap();
    // The folder stays from one run to the next, and an old answer must not count.
    let file = out.join(program).with_extension("resolve");
    std::fs::write(&file, "").unwrap();
    let mut igor = Command::new(env!("CARGO_BIN_EXE_frc-igor"));
    igor.current_dir(env!("CARGO_MANIFEST_DIR")).envs([("RUSTC_ICE", "0"), ("FRC_IGOR_PHASES", "resolve")]);
    igor.env("FRC_IGOR_SHOW_NAMES", "1").envs(wrong.map(|wrong| ("FRC_IGOR_WRONG_NAMES", wrong)));
    igor.args([path, "--cfg=yes"]).arg(format!("--edition={edition}")).args(more);
    let done = igor.args(["--crate-type=lib", "--emit=metadata", "--out-dir"]).arg(&out).output().unwrap();
    let messages = String::from_utf8_lossy(&done.stderr).into_owned();
    let text = std::fs::read_to_string(&file).unwrap();
    let mut lines = text.lines();
    let first = lines.next().unwrap_or_else(|| panic!("Igor wrote nothing: {messages}"));
    let numbers = first.split('\t').skip(1).map(|column| {
        let (name, number) = column.rsplit_once(' ').unwrap();
        (name.to_owned(), number.parse().unwrap())
    });
    let numbers = numbers.collect();
    let mut findings = BTreeMap::<String, Vec<String>>::new();
    let (mut shown, mut bodies, mut left) = (Vec::new(), Vec::new(), Vec::new());
    for line in lines {
        match line.split_once('\t') {
            Some(("left to rustc alone", why)) => left.push(why.trim().to_owned()),
            Some((class, what)) => findings.entry(class.to_owned()).or_default().push(what.to_owned()),
            // How much Scalpel read of other crates, which depends on what these have.
            None if line.starts_with("opened ") => {}
            None if line.starts_with("path ") || line.starts_with("jump ") => bodies.push(line.to_owned()),
            None => shown.push(line.to_owned()),
        }
    }
    shown.sort_unstable();
    bodies.sort_unstable();
    Run { numbers, findings, shown, bodies, left, messages }
}

fn agrees(run: &Run) {
    assert!(!run.messages.lines().any(|line| line.starts_with("error")), "{}", run.messages);
    assert!(run.findings.is_empty(), "{:#?}", run.findings);
    let [done, left, left_files, more] = ["done", "left", "left files", "more"].map(|name| run.numbers[name]);
    assert_eq!((done, left, left_files, more), (1, 0, 0, 0), "{:?}", run.numbers);
    // Scalpel has read the files by itself.
    assert!(run.numbers["own steps"] > 0, "{:?}", run.numbers);
}

/// The same, and Scalpel has also expanded everything by itself, and found what all names mean in what that made.
fn expands(run: &Run) {
    agrees(run);
    assert!(run.left.is_empty(), "{:?}", run.left);
    let [pieces, calls] = ["alone pieces", "calls"].map(|name| run.numbers[name]);
    // The crate and what each call made.
    assert!(pieces > calls, "{:?}", run.numbers);
    // One that is missing would be a finding.
    assert!(run.numbers["alone names"] > 0, "{:?}", run.numbers);
}

/// Igor wrote these lines. Each was then checked by reading `nested.rs`, without asking a compiler.
const NESTED: &str = "
call 17:5 thing = crate::quiet::thing
call 20:1 thing = crate::thing
call 50:1 outer = crate::outer
call 45:13 in 50:1 build = crate::first::build
call 56:1 clean = crate::clean
call 58:1 create = crate::tools::make
import 26:9 = Types crate::shapes::Round
import 31:1 = Types crate::shapes::Round
import 65:5 = Macros crate::tools::make
import 67:1 = Macros crate::tools::make
import 47:9 in 50:1 = Values crate::first::made
name crate: Types core = core by crate 1:1 for crate
name crate: Types quiet = crate::quiet for crate
name crate: Types shapes = crate::shapes for crate
name crate: Types Direct = crate::shapes::Round by 31:1 for crate
name crate: Macros clean = crate::clean for crate
name crate: Types tools = crate::tools for crate
name crate: Macros create = crate::tools::make by 67:1 by 65:5 for crate
name crate: Types Ring = crate::shapes::Round by * 32:1 by 26:9 for crate
name crate: Types Round = crate::shapes::Round by * 32:1 by * 27:9 for crate
name crate: Types deep = crate::shapes::deep by * 32:1 by * 27:9 for crate
name crate: Types Outside = crate::Outside
name crate: Values Outside = crate::Outside::{constructor#0}
name crate: Types first = crate::first for crate
name crate: Values made = crate::first::made by 47:9 in 50:1
name crate: Values HIDDEN = crate::HIDDEN
name crate: Values HIDDEN = crate::HIDDEN#1
name crate: Types Late = crate::Late
name crate::quiet: Types Inside = crate::quiet::Inside
name crate::quiet: Values Inside = crate::quiet::Inside::{constructor#0}
name crate::shapes: Types Round = crate::shapes::Round
name crate::shapes: Values area = crate::shapes::area for crate::shapes
name crate::shapes: Types deep = crate::shapes::deep
name crate::shapes::deep: Types Ring = crate::shapes::Round by 26:9
name crate::shapes::deep: Types Round = crate::shapes::Round by * 27:9
name crate::shapes::deep: Values area = crate::shapes::area by * 27:9 for crate::shapes
name crate::shapes::deep: Types deep = crate::shapes::deep by * 27:9
name crate::tools: Macros make = crate::tools::make by 65:5 for crate
name crate::first: Types Kind = crate::first::Kind
name crate::first: Values made = crate::first::made
name crate::first::Kind: Types One = crate::first::Kind::One
name crate::first::Kind: Values One = crate::first::Kind::One::{constructor#0}
";

#[test]
fn macros_in_macros_mean_what_is_written_down_here() {
    for edition in [2018, 2021, 2024] {
        let run = run("nested", edition, None);
        expands(&run);
        let mut expected: Vec<&str> = NESTED.trim().lines().collect();
        expected.sort_unstable();
        let missing: Vec<_> = expected.iter().filter(|line| !run.shown.iter().any(|shown| shown == *line)).collect();
        let more: Vec<_> = run.shown.iter().filter(|line| !expected.contains(&line.as_str())).collect();
        assert!(missing.is_empty() && more.is_empty(), "missing: {missing:#?}\nnot expected: {more:#?}");
        assert_eq!(run.shown, expected);
    }
}

#[test]
fn a_glob_and_a_direct_import_are_told_apart() {
    let run = run("nested", 2024, None);
    // One struct, found where it is, by a direct import, and through one and two globs.
    let ways = run.shown.iter().filter_map(|line| line.split_once(" = crate::shapes::Round"));
    let mut ways: Vec<&str> = ways.map(|(_, way)| way).collect();
    ways.sort_unstable();
    let expected = [
        "",
        " by * 27:9",
        " by * 32:1 by * 27:9 for crate",
        " by * 32:1 by 26:9 for crate",
        " by 26:9",
        " by 31:1 for crate",
    ];
    assert_eq!(ways, expected);
}

#[test]
fn other_crates_derives_attributes_and_bodies() {
    for edition in [2018, 2021, 2024] {
        let run = run("rest", edition, None);
        agrees(&run);
        let [derives, accessible, rivals, lints] =
            ["derives", "accessible", "rivals", "lints"].map(|name| run.numbers[name]);
        assert_eq!((derives, accessible), (2, 2), "{:?}", run.numbers);
        // `Same` of `left` and of `right`, as a type and as a value. And `words!` is called above its definition.
        assert_eq!((rivals, lints), (2, 1), "{:?}", run.numbers);
        // `marked` has rules for attributes and derives, which Scalpel does not know.
        assert!(matches!(&run.left[..], [why] if why.starts_with("Definition(")), "{:?}", run.left);
    }
}

#[test]
fn a_whole_crate_is_expanded_without_rustc() {
    for edition in [2018, 2021, 2024] {
        for more in [&[MAKERS.as_str()][..], &[MAKERS.as_str(), "--test"]] {
            let run = run_file("tests/resolve/expanded.rs", "expanded", edition, None, more);
            expands(&run);
            let found = |line: &str| assert!(run.shown.iter().any(|shown| shown == line), "{line}: {:#?}", run.shown);
            // A name that comes late takes the place of the one behind the star, and that one's neighbour stays.
            found("name crate: Types Same = crate::Same");
            found("name crate: Types Other = crate::far::Other by * 7:1 for crate");
        }
    }
}

/// An attribute that nobody knows is an error for both. That of a derive is none, if the derive is there.
#[test]
fn only_attributes_that_something_knows_are_right() {
    for (program, is_right) in [
        ("#[nothing] pub fn f() {}", false),
        ("#[derive(One)] #[helper] pub struct S { #[helper(1)] a: u8 }", true),
        ("#[derive(Two)] #[helper] pub struct S { a: u8 }", false),
        ("#[helper] pub fn f() {}", false),
        ("#[derive(Clone)] pub struct S { #[helper] a: u8 }", false),
        ("#[derive(Default)] pub enum E { #[default] A }", true),
        ("#[derive(Clone)] pub enum E { #[default] A }", false),
        ("#[clippy::anything] #[rustfmt::skip] pub fn f() {}", true),
        ("#[unknown::anything] pub fn f() {}", false),
    ] {
        let number =
            std::iter::zip(program.bytes(), 1..).fold(0u32, |sum, (byte, at)| sum * 31 % 65521 + u32::from(byte) * at);
        let name = format!("known_{number}");
        let path = Path::new(env!("CARGO_TARGET_TMPDIR")).join(&name).with_extension("rs");
        std::fs::write(&path, format!("#[allow(unused)] use makers::{{One, Two}};\n{program}\n")).unwrap();
        let run = run_file(path.to_str().unwrap(), &name, 2021, None, &[&MAKERS]);
        assert!(run.findings.keys().all(|class| class == "fault"), "{program}: {:#?}", run.findings);
        let is_error = run.messages.contains("cannot find attribute") || run.messages.contains("cannot find module");
        let is_left = matches!(&run.left[..], [why] if why.starts_with("NoMacro("));
        assert!(is_left || run.left.is_empty(), "{program}: {:?}", run.left);
        assert_eq!((is_left, is_error), (!is_right, !is_right), "{program}: {:?} {}", run.left, run.messages);
    }
}

/// This was written by reading `bodies.rs`, before Scalpel or a compiler had seen it. Afterwards only the place of `$name`
/// changed: it is where the macro has it. Plain types like `u8` are left out.
const BODIES: &str = "
path 7:5 COUNT = crate::COUNT
path 18:17 count = variable 17:12
path 18:25 self::count = crate::count
path 20:33 count = variable 20:22
path 22:13 self::count = crate::count
path 24:9 count = variable 20:13
path 24:15 other = crate::shadows::other
path 26:5 count = variable 18:9
path 26:13 other = variable 19:9
path 29:21 Shape = crate::Shape
path 30:12 shape = variable 29:13
path 30:19 number = variable 29:28
path 31:10 Round = crate::Shape::Round::{constructor#0}
path 31:16 LIMIT = crate::LIMIT
path 31:30 LIMIT = crate::LIMIT
path 32:10 Nothing = crate::Shape::Nothing::{constructor#0}
path 32:27 LIMIT = crate::LIMIT
path 32:37 limit = variable 32:19
path 33:10 Round = crate::Shape::Round::{constructor#0}
path 33:24 Shape::Flat = crate::Shape::Flat
path 33:38 side = variable 33:16
path 33:53 side = variable 33:16
path 34:23 count = variable 34:13
path 34:36 count = variable 34:13
path 35:14 number = variable 29:28
path 40:12 A = crate::Pair::A
path 41:12 A = crate::Pair::A
path 41:15 N = crate::Pair::N
path 44:14 Sized = core::marker::Sized
path 45:16 Default = core::default::Default
path 47:18 Self::Kind = SelfParam crate::Known, 1 left
path 48:9 <Self as Known>::Kind::default = crate::Known::Kind, 1 left
path 48:10 Self = SelfParam crate::Known
path 52:9 Clone = core::clone::Clone
path 52:32 Known = crate::Known
path 52:42 Pair<A, N> = crate::Pair
path 52:47 A = crate::{impl#0}::A
path 52:50 N = crate::{impl#0}::N
path 54:5 A = crate::{impl#0}::A
path 54:8 Default = core::default::Default
path 56:10 Kind = crate::Known::Kind
path 57:11 SIZE = crate::Known::SIZE
path 57:25 N = crate::{impl#0}::N
path 58:8 make = crate::Known::make
path 59:23 LIMIT = crate::LIMIT
path 60:28 A = crate::{impl#0}::make::inner::A
path 60:34 A = crate::{impl#0}::make::inner::A
path 61:13 first = variable 60:21
path 63:9 inner::<Self::Kind> = crate::{impl#0}::make::inner
path 63:17 Self::Kind = SelfType crate::{impl#0}, 1 left
path 63:29 N = crate::{impl#0}::make::N
path 63:34 u8::MAX = Primitive u8, 1 left
path 67:9 Copy = core::marker::Copy
path 67:15 Pair<A, LIMIT_OF_PAIRS> = crate::Pair
path 67:20 A = crate::{impl#1}::A
path 67:23 LIMIT_OF_PAIRS = crate::LIMIT_OF_PAIRS
path 68:13 self = SelfType crate::{impl#1}
path 68:22 Self = SelfType crate::{impl#1}
path 69:13 Self = SelfType crate::{impl#1}
path 69:36 self = variable 68:13
path 70:9 Self = SelfType crate::{impl#1}
path 70:23 rest = variable 69:27
path 70:39 first = variable 69:20
path 70:46 LIMIT_OF_PAIRS = crate::LIMIT_OF_PAIRS
path 77:23 Some = core::option::Option::Some::{constructor#0}
path 77:36 n = variable 75:14
path 78:13 n = variable 75:14
path 78:17 next = variable 77:28
path 79:29 n = variable 75:14
path 80:20 n = variable 79:21
jump 81:30 'a = 79:13
path 82:27 n = variable 79:21
jump 83:27 'b = 77:9
jump 86:22 'a = 76:5
jump 88:15 'a = 76:5
path 90:5 n = variable 75:14
path 97:21 in 103:5 x = variable 94:9
path 98:21 in 103:5 y = variable 97:17 in 103:5
path 98:13 in 103:5 $name = variable 102:9
path 103:18 x = variable 101:9
path 111:13 close = crate::outer::far
path 112:13 super::super::outer::far = crate::outer::far
path 113:17 Some = core::option::Option::Some::{constructor#0}
path 113:29 Some = core::option::Option::Some::{constructor#0}
path 114:24 far = variable 113:22
path 119:21 far = crate::outer::inner::near::{constant#0}::far
path 120:23 far = variable 115:24
";

#[test]
fn names_in_bodies_mean_what_is_written_down_here() {
    let run = run("bodies", 2024, None);
    expands(&run);
    let mut expected: Vec<&str> = BODIES.trim().lines().collect();
    expected.sort_unstable();
    let missing: Vec<_> = expected.iter().filter(|line| !run.bodies.iter().any(|shown| shown == *line)).collect();
    let more: Vec<_> = run.bodies.iter().filter(|line| !expected.contains(&line.as_str())).collect();
    assert!(missing.is_empty() && more.is_empty(), "missing: {missing:#?}\nnot expected: {more:#?}");
    assert_eq!(run.bodies, expected);
}

/// All ways to put three of these before an item, and what makes it a call or takes it away.
#[test]
fn attributes_in_any_order() {
    const HEAD: &str = "#![feature(proc_macro_hygiene, stmt_expr_attributes)]
        #![allow(unused, unexpected_cfgs)]
        #[macro_use] extern crate makers;
        mod inside { pub(crate) use makers::{One, keep}; }\n";
    /// The last three can only stand before a type.
    const PARTS: [&str; 10] = [
        "#[allow(dead_code)]",
        "#[keep]",
        "#[crate::inside::keep(1, 2)]",
        "#[cfg(yes)]",
        "#[cfg(no)]",
        "#[cfg_attr(yes, allow(unused), keep)]",
        "#[cfg_attr(no, keep, nothing)]",
        "#[derive(One)]",
        "#[derive(crate::inside::One, Two)]",
        "#[cfg_attr(yes, derive(Two))]",
    ];
    let mut program = HEAD.to_owned();
    let (mut calls, mut gone, mut number) = (0, 0, 0);
    let mut add = |[before, after]: [&str; 2], parts: &[&str]| {
        program += before;
        for (a, first) in parts.iter().enumerate() {
            for (b, second) in parts.iter().enumerate().filter(|&(b, _)| b != a) {
                for (_, third) in parts.iter().enumerate().filter(|&(c, _)| c != a && c != b) {
                    let all = [first, second, third];
                    let has = |texts: &[&str]| all.iter().any(|part| texts.iter().any(|text| part.contains(text)));
                    if has(&["cfg(no)"]) {
                        gone += 1;
                    } else if has(&["[keep]", "::keep", "(yes, ", "derive"]) {
                        calls += 1;
                    }
                    program += &format!("{first} {second} {third} {}\n", after.replace("NUMBER", &number.to_string()));
                    number += 1;
                }
            }
        }
        program += "}\n";
    };
    add(["mod types {", "struct SNUMBER;"], &PARTS);
    add(["mod functions {", "fn fNUMBER() {}"], &PARTS[..7]);
    add(["struct S; impl S {", "fn fNUMBER() {}"], &PARTS[..7]);
    add(["trait T {", "type ANUMBER;"], &PARTS[..7]);
    add(["fn statements() {", "let xNUMBER = 1;"], &PARTS[..7]);
    let path = Path::new(env!("CARGO_TARGET_TMPDIR")).join("orders.rs");
    std::fs::write(&path, program).unwrap();
    for edition in [2018, 2024] {
        let run = run_file(path.to_str().unwrap(), "orders", edition, None, &[&MAKERS]);
        // This also compares what is called after the first one, and so on.
        expands(&run);
        // Of the ten, one takes the item away, and three others do nothing to it.
        assert_eq!(number, 720 + 4 * 210);
        assert_eq!(gone, 3 * 9 * 8 + 4 * 3 * 6 * 5);
        assert_eq!(calls, (9 * 8 * 7 - 6) + 4 * (6 * 5 * 4 - 6));
        assert_eq!(run.numbers["own calls"], calls, "{:?}", run.numbers);
    }
    // With other settings, Scalpel must find something else in the files than rustc.
    let run = run_file(path.to_str().unwrap(), "orders", 2024, Some("cfg"), &[&MAKERS]);
    assert_eq!(run.findings.keys().collect::<Vec<_>>(), ["another piece", "another step"], "{:#?}", run.findings);
}

/// If the comparison missed one of these, the tests above would say nothing about it.
#[test]
fn what_scalpel_is_told_wrongly_is_noticed() {
    let faults = [
        ("vis", "a name only in Scalpel"),
        ("rules", "another macro of the crate"),
        ("hygiene", "a name only in rustc"),
        ("imports", "another macro"),
        ("chain", "another import"),
    ];
    for (wrong, class) in faults {
        let run = run("nested", 2024, Some(wrong));
        assert!(run.findings.contains_key(class), "{wrong}: {:#?}", run.findings);
    }
    // No name in a pattern is that of a constant, so four of them are new variables.
    let run = run("bodies", 2024, Some("constants"));
    let mut names: Vec<_> = run.findings["another path"].iter().map(|line| line.split(' ').next().unwrap()).collect();
    names.sort_unstable();
    assert_eq!(names, ["LIMIT", "LIMIT", "LIMIT", "Nothing"]);
    assert!(run.findings.contains_key("another name alone"), "{:#?}", run.findings);
}

#[test]
fn the_same_traits_are_in_scope_in_both() {
    for edition in [2018, 2021, 2024] {
        let right = run("traits", edition, None);
        expands(&right);
        // Counted by hand.
        assert_eq!(right.numbers["traits"], 27, "{:?}", right.numbers);
    }
    let wrong = run("traits", 2021, Some("traits"));
    assert!(wrong.findings.contains_key("other traits alone"), "{:#?}", wrong.findings);
}

/// With the types that Scalpel's own test has.
#[test]
fn derives_write_the_same_in_both() {
    let run = |wrong| run_file("../frc-scalpel/src/expand/derives.rs", "derives", 2024, wrong, &[]);
    let right = run(None);
    expands(&right);
    assert!(right.numbers["derived"] > 150, "{:?}", right.numbers);
    let wrong = run(Some("derives"));
    assert!(wrong.findings.contains_key("another derive alone"), "{:#?}", wrong.findings);
}

#[test]
fn lifetimes_stand_for_the_same_in_both() {
    let right = run("lifetimes", 2021, None);
    expands(&right);
    // Counted by hand.
    assert_eq!(right.numbers["lifetimes"], 53, "{:?}", right.numbers);
    let wrong = run("lifetimes", 2021, Some("lifetimes"));
    assert!(wrong.findings.contains_key("another lifetime alone"), "{:#?}", wrong.findings);
}
