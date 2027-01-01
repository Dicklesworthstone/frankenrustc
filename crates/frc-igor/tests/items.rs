//! Cortex and rustc read the same items and have to say the same about each one (plan §26.3, spike K10).

use std::path::Path;
use std::process::Command;

/// How many items there are, how many are the same on both sides, and the reasons for the others.
struct Compared {
    items: usize,
    equal: usize,
    others: Vec<String>,
}

struct Run {
    signatures: Compared,
    checks: Compared,
    messages: String,
    /// How many items Cortex read off Scalpel's tree, and how many off rustc's because Scalpel does not write them yet.
    from: [usize; 2],
}

/// Cortex reads the items from rustc's tree, then from Scalpel's. Nothing else may be different.
fn run(program: &str, folder: &str, with: &[(&str, &str)]) -> Run {
    let [theirs, ours] = ["items", "resolve,items"].map(|phases| run_one(program, folder, phases, with));
    assert_eq!(theirs.from, [0, 0]);
    assert!(ours.from[0] > 0 && ours.from[0] + ours.from[1] == ours.signatures.items, "{:?}", ours.from);
    // The items have another order, and so their definitions have other numbers.
    let sorted = |step: &Compared| {
        let plain = |line: &String| {
            let mut parts =
                line.split("Def(").map(|part| part.trim_start_matches(|digit: char| digit.is_ascii_digit()));
            let count = line.split('\t').nth(1).map_or(0, str::len);
            parts.by_ref().collect::<Vec<_>>().join("Def(")[2 + count..].to_owned()
        };
        let mut lines: Vec<_> = step.others.iter().map(plain).collect();
        lines.sort();
        (step.items, step.equal, lines)
    };
    for (one, other) in [(&theirs.signatures, &ours.signatures), (&theirs.checks, &ours.checks)] {
        assert_eq!(sorted(one), sorted(other), "{program}");
    }
    ours
}

fn run_one(program: &str, folder: &str, phases: &str, with: &[(&str, &str)]) -> Run {
    let out = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("items-{folder}"));
    std::fs::create_dir_all(&out).unwrap();
    // The folder stays from one run to the next, and an old answer must not count.
    let file = out.join(program).with_extension("items");
    std::fs::write(&file, "").unwrap();
    let mut igor = Command::new(env!("CARGO_BIN_EXE_frc-igor"));
    igor.current_dir(env!("CARGO_MANIFEST_DIR")).env("RUSTC_ICE", "0").env("FRC_IGOR_PHASES", phases);
    igor.envs(with.iter().copied());
    igor.arg(format!("tests/items/{program}.rs")).args(["--edition=2024", "--crate-type=rlib", "--emit=metadata"]);
    let done = igor.arg("--out-dir").arg(&out).output().unwrap();
    let messages = String::from_utf8_lossy(&done.stderr).into_owned();

    let text = std::fs::read_to_string(&file).unwrap();
    assert!(!text.is_empty(), "Igor wrote nothing: {messages}");
    let step = |name: &str| {
        let head = format!("Cortex: {name}\t");
        let ours: Vec<_> = text.lines().filter_map(|line| line.strip_prefix(&head)).collect();
        let [ours] = ours[..] else { panic!("{text}") };
        let mut numbers = ours.split('\t').map(|number| number.parse().unwrap());
        let mut number = || numbers.next().unwrap();
        let is_here = |line: &&str| line.starts_with("?\t") && line.contains(&format!("\t{name}: "));
        let others = text.lines().filter(is_here).map(str::to_owned).collect();
        Compared { items: number(), equal: number(), others }
    };
    let from = text.lines().find_map(|line| line.strip_prefix("Scalpel: items\t")).map_or([0, 0], |line| {
        let mut numbers = line.split('\t').map(|number| number.parse().unwrap());
        [numbers.next().unwrap(), numbers.next().unwrap()]
    });
    Run { signatures: step("signatures"), checks: step("checks"), messages, from }
}

#[test]
fn signatures_generics_clauses_and_bounds_are_those_of_rustc() {
    let run = run("outline", "outline", &[]);
    for step in [run.signatures, run.checks] {
        assert!(step.others.is_empty(), "{:#?}", step.others);
        assert_eq!(step.equal, step.items);
        // All that the program declares.
        assert_eq!(step.items, 90);
    }
    assert!(!run.messages.contains("error"), "{}", run.messages);
}

/// Here `run` already compares the two trees. The derives make two `impl`s with a function each, which Scalpel does not write.
#[test]
fn items_from_macros_and_under_conditions_are_read_off_scalpels_tree() {
    let run = run("made", "made", &[]);
    assert!(!run.messages.contains("error"), "{}", run.messages);
    assert_eq!(run.from, [38, 4]);
    for step in [run.signatures, run.checks] {
        assert!(step.others.is_empty(), "{:#?}", step.others);
        assert_eq!(step.equal, step.items);
    }
}

/// One type and one lifetime that are read wrongly are enough to be noticed.
#[test]
fn a_wrong_type_and_a_wrong_lifetime_are_noticed() {
    for wrong in ["type", "lifetime"] {
        let result = run("outline", wrong, &[("FRC_IGOR_WRONG_ITEMS", wrong)]).signatures;
        let [other] = &result.others[..] else { panic!("{:#?}", result.others) };
        assert!(other.contains("signature: ") || other.contains("generics: "), "{other}");
        assert_eq!(result.equal, result.items - 1);
    }
}

/// The sorted names of items, which all have to be there for the same reason.
fn names(others: &[String], why: &str) -> Vec<String> {
    let name = |line: &String| {
        assert!(line.contains(&format!("{why}\t")), "{others:#?}");
        line.rsplit('\t').next().unwrap().split(' ').next().unwrap().to_owned()
    };
    let mut names: Vec<_> = others.iter().map(name).collect();
    names.sort();
    names
}

/// The program names those that rustc rejects. It stops at the first one, so its own answer does not say more.
#[test]
fn a_type_inside_of_itself_is_refused() {
    let run = run("endless", "endless", &[("FRC_IGOR_ITEMS_FIRST", "1")]);
    assert!(run.messages.contains("E0072"), "{}", run.messages);
    let all = ["Around", "Direct", "Either", "Empty", "First", "Growing", "Late", "List", "Second", "Through"];
    let refused = names(&run.checks.others, "checks: refused, a type inside of itself");
    assert_eq!(refused, all.map(|name| format!("wrong::{name}")));
}

/// The same for items that need themselves in another way.
#[test]
fn an_item_that_needs_itself_is_left_out() {
    let run = run("circular", "circular", &[("FRC_IGOR_ITEMS_FIRST", "1")]);
    assert!(run.messages.contains("E0391"), "{}", run.messages);
    let all = ["Default", "Item", "Loop", "Lower", "Own", "Upper", "argument", "bound", "clause", "crossed"];
    let refused = names(&run.signatures.others, "signatures: left out: it needs itself");
    assert_eq!(refused, all.map(|name| format!("wrong::{name}")));
}

#[test]
fn lifetime_bounds_without_an_end_are_refused() {
    let run = run("growing", "growing", &[("FRC_IGOR_ITEMS_FIRST", "1")]);
    assert!(run.messages.contains("overflow computing implied lifetime bounds"), "{}", run.messages);
    let refused = names(&run.checks.others, "checks: refused, lifetime bounds without an end");
    assert_eq!(refused, ["Even", "List", "Odd"].map(|name| format!("wrong::{name}")));
}

/// Cortex once ran out of stack here.
#[test]
fn a_clause_about_its_own_associated_type_comes_to_an_end() {
    let run = run("deep", "deep", &[("FRC_IGOR_ITEMS_FIRST", "1")]);
    assert!(run.messages.contains("E0277"), "{}", run.messages);
    let others = &run.checks.others;
    assert!(others.iter().any(|line| line.contains("associated types that are nested too deeply")), "{others:#?}");
}

/// rustc rejects each of these, so that none counts as equal because Cortex and rustc both accept it.
#[test]
fn what_rustc_rejects_is_not_accepted() {
    let run = run("wrong", "wrong", &[]);
    let of_types = ["E0038", "E0091", "E0191", "E0207", "E0277", "E0307", "E0740"];
    let of_signatures = ["E0212", "E0221", "E0228", "E0581", "E0582"];
    let of_members = ["E0046", "E0049", "E0053", "E0186", "E0276", "E0326"];
    let of_impls = ["E0116", "E0117", "E0119", "E0184", "E0199", "E0200", "E0204", "E0210", "E0366", "E0367", "E0371"];
    for code in of_types.iter().chain(&of_signatures).chain(&of_members).chain(&of_impls).chain(&["E0592"]) {
        assert!(run.messages.contains(code), "no {code} in {}", run.messages);
    }
    // One for each comment in the program.
    assert_eq!(run.messages.lines().filter(|line| line.starts_with("error")).count(), 52 + 1, "{}", run.messages);
    // The signatures of these are not even made.
    let unmade = [
        ("both", "an associated type that several bounds have"),
        ("lent", "an associated type of a bound with `for<..>`"),
        ("Lent", "an associated type of a bound with `for<..>`"),
        ("within", "a trait object without a lifetime"),
        ("for_each", "a lifetime of `for<..>` that no input decides"),
        ("for_each_dyn", "a lifetime of `for<..>` that no input decides"),
        ("NoInput", "a lifetime of `for<..>` that no input decides"),
        ("twice", "a trait object with the types of a supertrait twice"),
    ];
    assert_eq!(run.checks.others.len(), unmade.len(), "{:#?}", run.checks.others);
    for (other, (name, why)) in run.checks.others.iter().zip(unmade) {
        assert!(other.contains(&format!("\t{name} at ")) && other.contains(&format!("left out: {why}")), "{other}");
    }
    assert_eq!(run.checks.equal, run.checks.items - unmade.len());
}

/// The same for lifetimes: without them, all of these hold.
#[test]
fn what_does_not_live_long_enough_is_not_accepted() {
    let run = run("lifetimes", "lifetimes", &[]);
    for code in ["E0195", "E0204", "E0207", "E0310", "E0392", "E0477", "E0478", "E0803", "missing required bound"] {
        assert!(run.messages.contains(code), "no {code} in {}", run.messages);
    }
    // One for each comment that says so, and one more for the value of `BEHIND`.
    assert_eq!(run.messages.lines().filter(|line| line.starts_with("error")).count(), 22 + 1, "{}", run.messages);
    assert!(run.checks.others.is_empty(), "{:#?}", run.checks.others);
    assert_eq!(run.checks.equal, run.checks.items);
}
