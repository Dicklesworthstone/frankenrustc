//! Scalpel and rustc expand the same calls of `macro_rules!` and have to make the same tokens (plan §9.4).

use std::collections::BTreeMap;
use std::path::Path;
use std::process::Command;

struct Run {
    numbers: BTreeMap<String, u64>,
    /// Those that are no times, by their class.
    findings: BTreeMap<String, Vec<String>>,
    messages: String,
}

fn run(program: &str, edition: u32, wrong: Option<&str>) -> Run {
    let folder = format!("macros-{program}-{edition}-{}", wrong.unwrap_or("right"));
    let out = Path::new(env!("CARGO_TARGET_TMPDIR")).join(folder);
    std::fs::create_dir_all(&out).unwrap();
    // The folder stays from one run to the next, and an old answer must not count.
    let file = out.join(program).with_extension("macros");
    std::fs::write(&file, "").unwrap();
    let mut igor = Command::new(env!("CARGO_BIN_EXE_frc-igor"));
    igor.current_dir(env!("CARGO_MANIFEST_DIR")).envs([("RUSTC_ICE", "0"), ("FRC_IGOR_PHASES", "macros")]);
    igor.env("FRC_IGOR_TRIES", "1").envs(wrong.map(|wrong| ("FRC_IGOR_WRONG_MACROS", wrong)));
    igor.arg(format!("tests/macros/{program}.rs")).arg(format!("--edition={edition}")).arg("--emit=metadata");
    let done = igor.arg("--out-dir").arg(&out).output().unwrap();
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
    for (class, what) in lines.map(|line| line.split_once('\t').unwrap()).filter(|(class, _)| *class != "cost") {
        findings.entry(class.to_owned()).or_default().push(what.to_owned());
    }
    Run { numbers, findings, messages }
}

fn nested(edition: u32) {
    let mut run = run("nested", edition, None);
    // Attributes before some statements: rustc puts them in twice.
    let left = run.findings.remove("left to rustc").unwrap();
    assert!(left.iter().all(|call| call.starts_with("take_stmt\t") && call.contains("\t# [ ")), "{left:#?}");
    assert!(run.findings.is_empty(), "{:#?}", run.findings);
    let [calls, failed, same, left] = ["calls", "failed", "same", "left"].map(|name| run.numbers[name]);
    assert_eq!(calls, same + left);
    assert!(calls > 60_000 && failed > 40_000 && left < calls / 100, "{:?}", run.numbers);
}

#[test]
fn a_fragment_in_every_other_one_in_edition_2015() {
    nested(2015);
}

#[test]
fn a_fragment_in_every_other_one_in_edition_2018() {
    nested(2018);
}

#[test]
fn a_fragment_in_every_other_one_in_edition_2021() {
    nested(2021);
}

#[test]
fn a_fragment_in_every_other_one_in_edition_2024() {
    nested(2024);
}

#[test]
fn repetitions_hygiene_and_expressions_of_macros() {
    let run = run("special", 2024, None);
    assert!(!run.messages.lines().any(|line| line.starts_with("error")), "{}", run.messages);
    assert!(run.findings.is_empty(), "{:#?}", run.findings);
    assert_eq!(run.numbers["calls"], run.numbers["same"], "{:?}", run.numbers);
    // All that the program makes, also from inside of other macros.
    assert_eq!(run.numbers["calls"], 58, "{:?}", run.numbers);
    // Both parsers make the same of it.
    assert_eq!((run.numbers["read"], run.numbers["unread"]), (58, 0), "{:?}", run.numbers);
}

/// If the comparison missed one of these, the tests above would say nothing about it.
#[test]
fn what_scalpel_is_told_wrongly_is_noticed() {
    let faults = [
        ("edition", "another edition"),
        ("groups", "another tree"),
        ("hygiene", "another context"),
        ("name", "another token"),
        ("spacing", "another spacing"),
    ];
    for (wrong, class) in faults {
        let run = run("special", 2024, Some(wrong));
        assert!(run.findings.contains_key(class), "{wrong}: {:#?}", run.findings);
    }
}
