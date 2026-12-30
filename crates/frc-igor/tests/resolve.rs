//! Scalpel and rustc find the same meaning for every macro call, every import and every name in a module (plan §9.4).

use std::collections::BTreeMap;
use std::path::Path;
use std::process::Command;

struct Run {
    numbers: BTreeMap<String, u64>,
    findings: BTreeMap<String, Vec<String>>,
    /// What Scalpel found, sorted.
    shown: Vec<String>,
    messages: String,
}

fn run(program: &str, edition: u32, wrong: Option<&str>) -> Run {
    let folder = format!("resolve-{program}-{edition}-{}", wrong.unwrap_or("right"));
    let out = Path::new(env!("CARGO_TARGET_TMPDIR")).join(folder);
    std::fs::create_dir_all(&out).unwrap();
    // The folder stays from one run to the next, and an old answer must not count.
    let file = out.join(program).with_extension("resolve");
    std::fs::write(&file, "").unwrap();
    let mut igor = Command::new(env!("CARGO_BIN_EXE_frc-igor"));
    igor.current_dir(env!("CARGO_MANIFEST_DIR")).envs([("RUSTC_ICE", "0"), ("FRC_IGOR_PHASES", "resolve")]);
    igor.env("FRC_IGOR_SHOW_NAMES", "1").envs(wrong.map(|wrong| ("FRC_IGOR_WRONG_NAMES", wrong)));
    igor.arg(format!("tests/resolve/{program}.rs")).arg(format!("--edition={edition}"));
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
    let (mut findings, mut shown) = (BTreeMap::<String, Vec<String>>::new(), Vec::new());
    for line in lines {
        match line.split_once('\t') {
            Some((class, what)) => findings.entry(class.to_owned()).or_default().push(what.to_owned()),
            // How much Scalpel read of other crates, which depends on what these have.
            None if line.starts_with("opened ") => {}
            None => shown.push(line.to_owned()),
        }
    }
    shown.sort_unstable();
    Run { numbers, findings, shown, messages }
}

fn agrees(run: &Run) {
    assert!(!run.messages.lines().any(|line| line.starts_with("error")), "{}", run.messages);
    assert!(run.findings.is_empty(), "{:#?}", run.findings);
    let [done, left, more] = ["done", "left", "more"].map(|name| run.numbers[name]);
    assert_eq!((done, left, more), (1, 0, 0), "{:?}", run.numbers);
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
        agrees(&run);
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
    }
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
}
