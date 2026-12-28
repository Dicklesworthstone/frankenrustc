//! Cortex and rustc read the same items and have to say the same about each one (plan §26.3, spike K10).

use std::path::Path;
use std::process::Command;

/// How many items there are, how many are the same on both sides, and the reasons for the others.
struct Compared {
    items: usize,
    equal: usize,
    others: Vec<String>,
}

fn compare(program: &str, run: &str, with: &[(&str, &str)]) -> Compared {
    let out = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("items-{run}"));
    std::fs::create_dir_all(&out).unwrap();
    let mut igor = Command::new(env!("CARGO_BIN_EXE_frc-igor"));
    igor.current_dir(env!("CARGO_MANIFEST_DIR")).env("RUSTC_ICE", "0").env("FRC_IGOR_PHASES", "items");
    igor.envs(with.iter().copied());
    igor.arg(format!("tests/items/{program}.rs")).args(["--edition=2024", "--crate-type=rlib", "--emit=metadata"]);
    let done = igor.arg("--out-dir").arg(&out).output().unwrap();
    let messages = String::from_utf8_lossy(&done.stderr);
    assert!(done.status.success(), "{messages}");

    let mut files = std::fs::read_dir(&out).unwrap().map(|file| file.unwrap().path());
    let file = files.find(|path| path.extension().is_some_and(|ending| ending == "items"));
    let text = std::fs::read_to_string(file.unwrap_or_else(|| panic!("Igor wrote nothing: {messages}"))).unwrap();
    let ours: Vec<_> = text.lines().filter_map(|line| line.strip_prefix("Cortex: signatures\t")).collect();
    let [ours] = ours[..] else { panic!("{text}") };
    let mut numbers = ours.split('\t').map(|number| number.parse().unwrap());
    let mut number = || numbers.next().unwrap();
    let others = text.lines().filter(|line| line.starts_with("?\t")).map(str::to_owned).collect();
    Compared { items: number(), equal: number(), others }
}

#[test]
fn signatures_generics_clauses_and_bounds_are_those_of_rustc() {
    let result = compare("outline", "outline", &[]);
    assert!(result.others.is_empty(), "{:#?}", result.others);
    assert_eq!(result.equal, result.items);
    // All that the program declares.
    assert_eq!(result.items, 44);
}

/// One type and one lifetime that are read wrongly are enough to be noticed.
#[test]
fn a_wrong_type_and_a_wrong_lifetime_are_noticed() {
    for wrong in ["type", "lifetime"] {
        let result = compare("outline", wrong, &[("FRC_IGOR_WRONG_ITEMS", wrong)]);
        let [other] = &result.others[..] else { panic!("{:#?}", result.others) };
        assert!(other.contains("signature: ") || other.contains("generics: "), "{other}");
        assert_eq!(result.equal, result.items - 1);
    }
}
