//! Custody and rustc check the borrows of the same functions and have to agree on every one (plan §12.10).

use std::path::Path;
use std::process::Command;

/// What Igor says about a program: how many functions it has, how many were compared, and the lines about the others.
struct Compared {
    accepted_by_rustc: bool,
    functions: usize,
    compared: usize,
    others: Vec<String>,
}

fn compare(program: &str, run: &str, wrong: bool) -> Compared {
    let out = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("borrows-{run}"));
    std::fs::create_dir_all(&out).unwrap();
    let mut igor = Command::new(env!("CARGO_BIN_EXE_frc-igor"));
    igor.current_dir(env!("CARGO_MANIFEST_DIR")).env("RUSTC_ICE", "0").env("FRC_IGOR_PHASES", "borrows");
    if wrong {
        igor.env("FRC_IGOR_WRONG_BORROWS", "1");
    }
    igor.arg(format!("tests/borrows/{program}.rs")).args(["--edition=2024", "--crate-type=rlib", "--emit=metadata"]);
    let done = igor.arg("--out-dir").arg(&out).output().unwrap();
    let messages = String::from_utf8_lossy(&done.stderr);
    assert!(!messages.contains("internal compiler error"), "{messages}");

    let mut files = std::fs::read_dir(&out).unwrap().map(|file| file.unwrap().path());
    let file = files.find(|path| path.extension().is_some_and(|ending| ending == "borrows"));
    let text = std::fs::read_to_string(file.unwrap_or_else(|| panic!("Igor wrote nothing: {messages}"))).unwrap();
    let mut lines = text.lines();
    let first: Vec<_> = lines.next().unwrap().split('\t').collect();
    let number = |column: usize| first[column].split(' ').next().unwrap().parse().unwrap();
    Compared {
        accepted_by_rustc: done.status.success(),
        functions: number(1),
        compared: number(2),
        others: lines.map(str::to_owned).collect(),
    }
}

#[test]
fn loans_end_where_those_of_rustc_do() {
    let result = compare("accept", "accept", false);
    assert!(result.accepted_by_rustc);
    assert!(result.others.is_empty(), "{:#?}", result.others);
    assert_eq!(result.compared, result.functions);
    assert!(result.compared >= 18, "only {} functions", result.compared);
}

#[test]
fn what_rustc_rejects_is_rejected() {
    let result = compare("reject", "reject", false);
    assert!(!result.accepted_by_rustc);
    let (rejected, others): (Vec<_>, Vec<_>) = result.others.iter().partition(|line| line.contains("rejected by both"));
    assert!(others.is_empty(), "{others:#?}");
    assert_eq!(rejected.len() + result.compared, result.functions);
    // Everything else is there only for others to use.
    let source =
        std::fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/borrows/reject.rs")).unwrap();
    let faults = source.lines().filter(|line| line.starts_with("pub fn ")).count();
    assert_eq!(rejected.len(), faults, "{rejected:#?}");
}

/// If the plan of every call lacks one demand, some loans end elsewhere.
#[test]
fn a_missing_demand_is_noticed() {
    let result = compare("accept", "wrong", true);
    assert!(result.others.iter().any(|line| line.contains("another end of a loan")), "{:#?}", result.others);
}
