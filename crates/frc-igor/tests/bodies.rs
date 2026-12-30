//! Custody and rustc build the same bodies, and find the same mistakes in patterns (plan §26.3, spike K10).

use std::collections::BTreeSet;
use std::path::Path;
use std::process::Command;

struct Run {
    bodies: usize,
    same: usize,
    /// In how many bodies both looked at the patterns, and how many of them rustc rejects.
    checked: usize,
    rejected: usize,
    /// How many bodies were compared again after constants had moved out, and how many constants these were.
    again: usize,
    promoted: usize,
    /// How many questions about types Cortex answered while Custody built bodies, and why rustc had to answer others.
    by_cortex: usize,
    by_rustc: BTreeSet<String>,
    /// What Custody found in patterns: a name and a place.
    found: BTreeSet<(String, String)>,
    /// For each reason why bodies differ or were left out: how many there are, the reason, and the first of them. For one
    /// that differs, this is where it does and what is there on both sides.
    others: Vec<(usize, String, String)>,
    messages: String,
}

impl Run {
    fn different(&self) -> usize {
        self.others.iter().filter(|(_, why, _)| why.starts_with("different: ")).map(|(count, ..)| count).sum()
    }
}

fn run(program: &str, folder: &str, with: &[(&str, &str)]) -> Run {
    run_with(program, folder, with, &[])
}

fn run_with(program: &str, folder: &str, with: &[(&str, &str)], options: &[&str]) -> Run {
    let out = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("bodies-{folder}"));
    std::fs::create_dir_all(&out).unwrap();
    // What an earlier run has left here must not count if Igor writes nothing now.
    let file = out.join(program).with_extension("built");
    std::fs::write(&file, "").unwrap();
    let mut igor = Command::new(env!("CARGO_BIN_EXE_frc-igor"));
    igor.current_dir(env!("CARGO_MANIFEST_DIR")).env("RUSTC_ICE", "0").env("FRC_IGOR_PHASES", "built");
    igor.envs(with.iter().copied());
    let edition = if program == "older" { "--edition=2021" } else { "--edition=2024" };
    igor.arg(format!("tests/bodies/{program}.rs")).args([edition, "--crate-type=rlib", "--emit=metadata"]);
    igor.args(["--error-format=short", "--force-warn=unreachable_patterns", "--force-warn=irrefutable_let_patterns"]);
    igor.args(["--force-warn=overlapping_range_endpoints", "--force-warn=non_contiguous_range_endpoints"]);
    igor.args(options);
    let done = igor.arg("--out-dir").arg(&out).output().unwrap();
    let messages = String::from_utf8_lossy(&done.stderr).into_owned();

    let text = std::fs::read_to_string(file).unwrap();
    assert!(!text.is_empty(), "Igor wrote nothing about {program}: {messages}");
    println!("{program} with {with:?} {options:?} by {}:\n{text}", env!("CARGO_BIN_EXE_frc-igor"));
    let (head, others) = text.split_once('\n').unwrap();
    let number = |name: &str| {
        let column = head.split('\t').find_map(|column| column.strip_suffix(name));
        column.unwrap_or_else(|| panic!("no{name} in {head}")).parse().unwrap()
    };
    let found = others.lines().filter_map(|line| line.strip_prefix("0\tfound: ")).map(|line| {
        let (name, place) = line.split_once('\t').unwrap();
        (name.to_owned(), place.to_owned())
    });
    let by_rustc = others.lines().filter_map(|line| line.strip_prefix("0\tasked rustc for bodies: "));
    let by_rustc = by_rustc.map(|line| line.split('\t').next().unwrap().to_owned()).collect();
    // The others with a 0 are more examples for the line before.
    let others = others.lines().filter(|line| !line.starts_with("0\t")).map(|line| {
        let mut columns = line.splitn(3, '\t').map(str::to_owned);
        let mut column = || columns.next().unwrap();
        (column().parse().unwrap(), column(), column())
    });
    Run {
        bodies: number(" bodies"),
        same: number(" the same"),
        checked: number(" checked"),
        rejected: number(" rejected"),
        again: number(" again"),
        promoted: number(" promoted"),
        by_cortex: number(" for bodies by Cortex"),
        by_rustc,
        found: found.collect(),
        others: others.collect(),
        messages,
    }
}

/// What rustc's messages say about patterns, with the names that Igor uses.
fn said(messages: &str) -> BTreeSet<(String, String)> {
    // A code or `:` comes right behind the word that tells how bad it is. The borrow checker has codes for its conflicts.
    let names = [
        ("[E0004]", "E0004"),
        ("[E0005]", "E0005"),
        ("[E0170]", "bindings_with_variant_name"),
        (": mismatched types", "mismatched never pattern"),
        (": cannot move out of value because it is borrowed", "borrow conflict"),
        (": borrow of moved value", "borrow conflict"),
        (": cannot borrow value as", "borrow conflict"),
        (": unreachable pattern", "unreachable_patterns"),
        (": irrefutable `", "irrefutable_let_patterns"),
        (": unreachable `else` clause", "irrefutable_let_patterns"),
        (": multiple patterns overlap on their endpoints", "overlapping_range_endpoints"),
        (": exclusive range missing", "non_contiguous_range_endpoints"),
        (": multiple ranges are one apart", "non_contiguous_range_endpoints"),
    ];
    let lines = messages.lines().filter_map(|line| {
        let (place, message) = line.split_once(": error").or_else(|| line.split_once(": warning"))?;
        let (_, name) = names.iter().find(|(start, _)| message.starts_with(start))?;
        Some((name.to_string(), place.to_owned()))
    });
    lines.collect()
}

/// Matches with guards, names by reference, slices, nested enums, `let else`, drops, loops, closures and written types.
#[test]
fn bodies_are_those_of_rustc() {
    let run = run("rules", "rules", &[]);
    assert!(!run.messages.contains("error"), "{}", run.messages);
    let others: Vec<_> = run.others.iter().map(|(count, why, name)| (*count, &why[..], &name[..])).collect();
    let expected = [
        // Two of these are values of variants.
        (3, "not promoted: rustc reads the value of the constant from its body", "Level::Low::{constant#0}"),
        (9, "left out: a constant inside of a type", "TABLE::{constant#0}"),
    ];
    assert_eq!(others, expected);
    // All bodies in the program: a new one has to be counted here.
    assert_eq!((run.bodies, run.same, run.again), (89, 80, 77));
    // Cortex says what types are like. rustc is only asked in the function that returns an `impl Trait`.
    let by_rustc: Vec<_> = run.by_rustc.iter().map(|why| &why[..]).collect();
    assert_eq!(by_rustc, ["an `impl Trait` in a body that knows what it is"]);
    assert!(run.by_cortex >= 300, "only {}", run.by_cortex);
}

/// What `async`, `gen` and `#[coroutine]` make. They can be dropped wherever they stop, and while they drop something that
/// can stop itself.
#[test]
fn coroutines_are_those_of_rustc() {
    for (folder, with) in [("coroutines", &[][..]), ("coroutines-first", &[("FRC_IGOR_BUILT_FIRST", "1")])] {
        let run = run("coroutines", folder, with);
        assert!(!run.messages.contains("error"), "{}", run.messages);
        assert!(run.others.is_empty(), "{folder}: {:#?}", run.others);
        assert_eq!((run.bodies, run.same, run.again, run.promoted), (50, 50, 50, 1), "{folder}");
    }
    let run = run("coroutines", "coroutines-drop", &[("FRC_IGOR_WRONG_BODIES", "drop")]);
    assert_eq!((run.different(), run.same), (32, 18), "{:#?}", run.others);
}

/// In edition 2021, `rustc` notes where the order of drops will change. Custody does not, and that is no difference.
#[test]
fn bodies_of_an_older_edition_are_those_of_rustc() {
    let run = run("older", "older", &[]);
    assert!(!run.messages.contains("error"), "{}", run.messages);
    assert!(run.messages.contains("relative drop order changing in Rust 2024"), "{}", run.messages);
    assert!(run.others.is_empty(), "{:#?}", run.others);
    assert_eq!((run.bodies, run.same, run.again), (12, 12, 12));
}

/// Cortex does not hear what the clauses of a body say. Values of a type `T: Copy` are moved and dropped then.
#[test]
fn a_body_without_its_clauses_is_noticed() {
    let run = run("rules", "clauses", &[("FRC_IGOR_WRONG_BODIES", "clauses")]);
    let different = run.others.iter().filter(|(_, why, _)| why.starts_with("different: "));
    let messages: Vec<_> = different.map(|(count, why, example)| format!("{count} {why}: {example}")).collect();
    assert_eq!((run.different(), run.same), (5, 75), "{messages:#?}");
}

/// The borrow checker rejects many of these. Their bodies are the same all the same.
#[test]
fn bodies_that_rustc_rejects_later_are_the_same() {
    let run = run("rejected", "rejected", &[]);
    for code in ["E0381", "E0382", "E0384", "E0499", "E0502", "E0505", "E0597"] {
        assert!(run.messages.contains(code), "no {code} in {}", run.messages);
    }
    assert!(run.others.is_empty(), "{:#?}", run.others);
    assert_eq!((run.bodies, run.same), (9, 9));
}

/// Each trait solver of rustc has its own idea of what a body may know about types. The new one is the default.
#[test]
fn unusual_bodies_are_those_of_rustc_with_both_solvers() {
    let old = ["-Znext-solver=no"];
    for (folder, options) in [("unusual", &["-Znext-solver=globally"]), ("unusual-old", &old)] {
        let run = run_with("unusual", folder, &[], options);
        for expected in ["E0277", "E0507"] {
            assert!(run.messages.contains(expected), "{options:?}: no {expected} in {}", run.messages);
        }
        assert!(run.others.is_empty(), "{options:?}: {:#?}", run.others);
        assert_eq!((run.bodies, run.same), (12, 12), "{options:?}");
        // One solver says that `String` is `Copy` under a clause that claims it. Cortex cannot tell, and has to say so.
        assert!(run.by_rustc.contains("a clause about types without parameters"), "{options:?}: {:?}", run.by_rustc);
    }
    let run = run_with("rules", "rules-old", &[], &old);
    assert_eq!((run.different(), run.same), (0, 80), "{:#?}", run.others);
}

/// Constants that a body borrows get a body of their own. The program needs that for many of them to be valid at all.
#[test]
fn promoted_constants_are_those_of_rustc() {
    for (folder, with) in [("promoted", &[][..]), ("promoted-first", &[("FRC_IGOR_BUILT_FIRST", "1")])] {
        let run = run("promoted", folder, with);
        assert!(!run.messages.contains("error"), "{}", run.messages);
        let others: Vec<_> = run.others.iter().map(|(count, why, _)| (*count, &why[..])).collect();
        let expected = [
            // The constant behind `thread_local!`, and the simple value of a variant.
            (2, "not promoted: rustc reads the value of the constant from its body"),
            (2, "left out: rustc has already consumed the body"),
            (17, "left out: a constant inside of a type"),
        ];
        assert_eq!(others, expected, "{folder}");
        assert_eq!((run.bodies, run.same, run.again, run.promoted), (108, 89, 87, 53), "{folder}");
    }
}

/// Custody does not see `UnsafeCell` as it moves constants out of a body, so `&Cell::new(1)` becomes a constant. It does not
/// see it in the values of constants either.
#[test]
fn a_wrong_promoted_constant_is_noticed() {
    let run = run("promoted", "promoted-wrong", &[("FRC_IGOR_WRONG_BODIES", "cell")]);
    let count = |reason: &str| run.others.iter().find(|(_, why, _)| why == reason).map(|(count, ..)| *count);
    assert_eq!(count("different: what the value of a constant has in it"), Some(11), "{:#?}", run.others);
    assert_eq!(count("different: after constants have moved out: another action"), Some(4), "{:#?}", run.others);
    assert_eq!((run.bodies, run.same, run.again), (108, 89, 72));
}

/// rustc still builds the bodies after it has rejected a type, or how one implements `Drop`.
#[test]
fn bodies_are_the_same_next_to_wrong_items() {
    let run = run("wrong_items", "wrong-items", &[]);
    assert!(run.messages.contains("E0366"), "{}", run.messages);
    assert!(run.others.is_empty(), "{:#?}", run.others);
    assert_eq!((run.bodies, run.same), (3, 3));
    assert!(run.by_rustc.contains("a crate with a wrong type or a wrong `Drop`"), "{:?}", run.by_rustc);
}

/// Igor compares some of the findings with rustc's analysis. Here all of them are compared with what rustc prints, and so
/// are their places.
#[test]
fn mistakes_in_patterns_are_those_of_rustc() {
    let run = run("patterns", "patterns", &[]);
    let said = said(&run.messages);
    let missing: Vec<_> = said.difference(&run.found).collect();
    let more: Vec<_> = run.found.difference(&said).collect();
    assert!(missing.is_empty() && more.is_empty(), "only rustc: {missing:#?}\nonly Custody: {more:#?}");
    assert_eq!(run.different(), 0, "{:#?}", run.others);
    let names: BTreeSet<_> = said.iter().map(|(name, _)| &name[..]).collect();
    assert_eq!(names.len(), 9, "the program has no example for some mistake, only for {names:?}");
    assert_eq!((said.len(), run.checked, run.rejected), (61, 36, 12));
}

/// The crate allows only 60 steps, which is enough for one of its functions.
#[test]
fn patterns_that_take_too_long_are_those_of_rustc() {
    let run = run("limited", "limited", &[]);
    assert_eq!(run.messages.matches("reached pattern complexity limit").count(), 1, "{}", run.messages);
    let found: Vec<_> = run.found.iter().map(|(name, _)| &name[..]).collect();
    assert_eq!(found, ["pattern complexity limit"]);
    assert_eq!((run.different(), run.checked, run.rejected), (0, 2, 1), "{:#?}", run.others);
}

/// Whoever builds a body first finds the caches of rustc's queries empty. The results must not depend on that.
#[test]
fn the_order_does_not_matter() {
    let run = run("rules", "custody-first", &[("FRC_IGOR_BUILT_FIRST", "1")]);
    assert_eq!((run.different(), run.same), (0, 80), "{:#?}", run.others);
}

/// One wrong thing in a body is enough: a missing drop, two ways out in the wrong order, a copy where rustc moves, and a
/// variable that is `mut` and should not be, or the other way round.
#[test]
fn a_wrong_body_is_noticed() {
    // Behind the wrong edge there may be another variable with another type.
    let wrong = [
        ("drop", &["another action"][..]),
        ("edge", &["another", "the type of a variable"]),
        ("move", &["whether it moves"]),
        ("mut", &["variable"]),
    ];
    std::thread::scope(|scope| {
        for (what, expected) in wrong {
            scope.spawn(move || {
                let run = run("rules", what, &[("FRC_IGOR_WRONG_BODIES", what)]);
                assert!(run.different() >= 25, "{what}: only {} differ", run.different());
                // The others are constants in types.
                assert_eq!(run.bodies, run.same + run.different() + 9, "{what}");
                for (_, why, example) in run.others.iter().filter(|(_, why, _)| why.starts_with("different: ")) {
                    assert!(expected.iter().any(|part| why.contains(part)), "{what}: {why}: {example}");
                }
            });
        }
    });
}

/// Each place where a type is written has an entry of its own. rustc finds out for each entry what the type leaves open, so
/// it is not the same if two places share one.
#[test]
fn a_shared_entry_for_two_written_types_is_noticed() {
    let run = run("rules", "written", &[("FRC_IGOR_WRONG_BODIES", "written")]);
    // As many functions give a variable a type.
    assert_eq!(run.different(), 4, "{:#?}", run.others);
    for (_, why, example) in run.others.iter().filter(|(_, why, _)| why.starts_with("different: ")) {
        assert_eq!(why, "different: which places share a written type", "{example}");
    }
}

/// Custody does not see the last arm of each `match`, or no guards. A value is left over then, or an arm behind a guard
/// is never reached.
#[test]
fn a_wrong_look_at_patterns_is_noticed() {
    for (what, least) in [("arm", 13), ("guard", 3)] {
        let run = run("rules", what, &[("FRC_IGOR_WRONG_BODIES", what)]);
        assert!(run.different() >= least, "{what}: only {} differ", run.different());
        for (_, why, example) in run.others.iter().filter(|(_, why, _)| why.starts_with("different: ")) {
            assert_eq!(why, "different: what is wrong with patterns", "{what}: {example}");
        }
    }
}
