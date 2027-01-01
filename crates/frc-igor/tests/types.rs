//! Cortex finds the types in bodies, and refuses the bodies that rustc's type checker refuses (plan §26.3, spike K7).
//!
//! That the types are those of rustc is tested for more programs in `agree.rs`.

use std::path::Path;
use std::process::Command;

/// The bodies as rustc's HIR has them.
const HIR: &[(&str, &str)] = &[("FRC_IGOR_PHASES", "types")];

/// The bodies as Cortex reads them off Scalpel's trees, if they are the same as those.
const TREES: &[(&str, &str)] = &[("FRC_IGOR_PHASES", "resolve,types"), ("FRC_IGOR_TRIES", "0")];

/// The same, also in a program with features that rustc decides about.
const ALL_TREES: &[(&str, &str)] =
    &[("FRC_IGOR_PHASES", "resolve,types"), ("FRC_IGOR_TRIES", "0"), ("FRC_IGOR_ALL_FEATURES", "1")];

/// What Igor writes about a program, and what rustc says.
fn run(program: &str, settings: &[(&str, &str)]) -> (String, String) {
    let name: String = settings.iter().map(|(_, value)| format!("-{}", value.replace(',', "-"))).collect();
    let out = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("types-{program}{name}"));
    std::fs::create_dir_all(&out).unwrap();
    // The folder stays from one run to the next, and an old answer must not count.
    let file = out.join(program).with_extension("types");
    std::fs::write(&file, "").unwrap();
    let mut igor = Command::new(env!("CARGO_BIN_EXE_frc-igor"));
    igor.current_dir(env!("CARGO_MANIFEST_DIR")).env("RUSTC_ICE", "0");
    igor.envs(settings.iter().copied());
    igor.arg(format!("tests/types/{program}.rs")).args(["--edition=2024", "--crate-type=rlib", "--emit=metadata"]);
    let done = igor.arg("--out-dir").arg(&out).output().unwrap();
    let messages = String::from_utf8_lossy(&done.stderr).into_owned();
    let text = std::fs::read_to_string(&file).unwrap();
    assert!(!text.is_empty(), "Igor wrote nothing: {messages}");
    (text, messages)
}

/// The bodies that were left out, each with the reason.
fn left_out(text: &str) -> Vec<(&str, &str)> {
    let lines = text.lines().skip(1).map(|line| {
        let [_, why, what] = line.splitn(3, '\t').collect::<Vec<_>>()[..] else { panic!("{line}") };
        (why, what.split([':', ' ']).next().unwrap())
    });
    lines.collect()
}

/// The column that says how many bodies came from Scalpel's trees, and the bodies that did not, each with the reason.
fn from_trees(text: &str) -> (&str, Vec<(&str, &str)>) {
    let count = text.lines().next().unwrap().split('\t').find_map(|column| column.strip_suffix(" from Scalpel"));
    let others =
        left_out(text).into_iter().filter(|(why, _)| why.starts_with("read from rustc") || *why == "another body");
    (count.unwrap_or("none"), others.collect())
}

/// All forms of expressions, patterns and statements but those that `read.rs` names.
#[test]
fn bodies_come_from_the_trees_of_scalpel() {
    let (text, messages) = run("read", ALL_TREES);
    assert!(!messages.lines().any(|line| line.starts_with("error")), "{messages}");
    let columns: Vec<_> = text.lines().next().unwrap().split('\t').collect();
    assert_eq!(columns[1..3], ["58 bodies", "56 compared"], "{text}");
    let derived = "read from rustc: it is not in the tree";
    let lifetime = "read from rustc: a hidden type that decides about a lifetime";
    let ranged = "read from rustc: a constant of a pattern type";
    let others = [(derived, "<Point"), (derived, "<apart"), (lifetime, "apart"), (ranged, "apart"), (ranged, "apart")];
    assert_eq!(from_trees(&text), ("51", others.to_vec()), "{text}");
    let left_out: Vec<_> = left_out(&text).into_iter().filter(|(why, _)| why.starts_with("not converted")).collect();
    assert_eq!(left_out, [("not converted: another coroutine", "apart"), ("not converted: async closure", "apart")]);
}

/// Cortex does not know all rules that an unstable feature changes.
#[test]
fn a_program_with_such_a_feature_goes_to_rustc() {
    let (text, _) = run("read", TREES);
    let others = vec![("read from rustc: the feature `rustc_attrs`", "all")];
    assert_eq!(from_trees(&text), ("none", others), "{text}");
}

/// With the first borrow of each body made one of the other kind, all bodies that have one have to be noticed.
#[test]
fn a_wrong_tree_is_noticed() {
    let mut settings = ALL_TREES.to_vec();
    settings.push(("FRC_IGOR_WRONG_TYPES", "tree"));
    let (text, _) = run("read", &settings);
    let (count, others) = from_trees(&text);
    let others: Vec<_> = others.into_iter().filter(|(why, _)| *why == "another body").map(|(_, what)| what).collect();
    assert_eq!(others, ["references", "ranges", "loops", "waits", "formats", "checks", "methods", "casts"], "{text}");
    assert_eq!(count, "43", "{text}");
}

#[test]
fn right_bodies_are_accepted_with_the_types_of_rustc() {
    let (text, messages) = run("right", HIR);
    let columns: Vec<_> = text.lines().next().unwrap().split('\t').collect();
    assert_eq!(columns[1..3], ["30 bodies", "30 compared"], "{text}");
    let left_out: Vec<_> = left_out(&text).into_iter().map(|(why, _)| why).collect();
    // The one question about types that Cortex leaves to rustc. It comes up for an `async` block and an `impl Iterator`.
    assert_eq!(left_out, ["is frozen: what an opaque type or a coroutine holds"; 2], "{text}");
    assert!(!messages.lines().any(|line| line.starts_with("error")), "{messages}");
}

/// Each function breaks one rule, and has to be refused for that. If Cortex forgets the rule, the function is accepted.
#[test]
fn what_rustc_rejects_is_not_accepted() {
    let expected: &[(&str, &[&str])] = &[
        ("rejected, not converted: no such field", &["excess", "other_field"]),
        ("rejected, not converted: wrong number of fields", &["more_parts"]),
        ("rejected, mismatch: no such cast", &["letter", "whole", "address", "longer", "other_table"]),
        ("rejected, mismatch: no coercion", &["both", "exclusive", "table", "trusted", "pointer", "upper"]),
        (
            "rejected, mismatch: types differ",
            &[
                "sent",
                "longer_array",
                "no_range",
                "other_letter",
                "assigned",
                "no_pointer",
                "added",
                "other_value",
                "other_arm",
                "no_else",
                "no_value",
                "left_twice",
                "unfinished",
            ],
        ),
        (
            "rejected, mismatch: a clause does not hold",
            &["local", "constructor", "unknown", "written", "named", "found_out", "repeated"],
        ),
        (
            "rejected, mismatch: a goal does not hold",
            &["shared", "debugged", "nameless", "made", "compared", "joined", "joined_in_place", "no_error"],
        ),
        ("rejected, unknown: goals stay open", &["ambiguous", "open_number"]),
        ("rejected, mismatch: wrong number of arguments", &["closure", "missing", "surplus"]),
        // rustc reports an error here and calls its result right nevertheless.
        ("mismatch: a value that a variadic function cannot get", &["variadic"]),
        ("rejected, mismatch: cannot be called", &["number"]),
        ("rejected, mismatch: a call of `Drop::drop`", &["dropped"]),
        ("rejected, mismatch: no method found", &["no_method", "out_of_scope", "several"]),
        ("rejected, mismatch: no associated item found", &["no_function"]),
        ("rejected, mismatch: no such field", &["no_field", "unseen", "offset", "offset_unseen"]),
        ("rejected, mismatch: not each field once", &["incomplete", "less_fields"]),
        ("rejected, unknown: a written type stays open", &["offset_open", "open"]),
        ("rejected, mismatch: more elements than the array has", &["longer_still"]),
        ("rejected, mismatch: not a slice", &["no_slice"]),
        ("rejected, mismatch: a number without a sign", &["negative", "negated"]),
        ("rejected, mismatch: cannot be indexed", &["no_index", "small_index"]),
        ("rejected, mismatch: cannot be dereferenced", &["followed"]),
        ("rejected, mismatch: not a place", &["no_place", "no_place_either"]),
        ("rejected, unknown: type annotations needed", &["from_what", "to_what", "open_method"]),
    ];
    let mut expected: Vec<_> =
        expected.iter().flat_map(|&(why, names)| names.iter().map(move |&name| (why, name))).collect();
    expected.sort();
    let (text, messages) = run("wrong", HIR);
    // The trees of Scalpel lead to the same answers. Three of the bodies get no tree, also from HIR.
    let (other_text, _) = run("wrong", TREES);
    let other: Vec<_> = other_text.lines().skip(1).collect();
    assert_eq!(other, text.lines().skip(1).collect::<Vec<_>>());
    assert!(other_text.lines().next().unwrap().contains("\t83 from Scalpel\t"), "{other_text}");
    let mut found = left_out(&text);
    found.sort();
    assert_eq!(found, expected);
    // The others are the bodies that the wrong ones need, and all are right.
    assert!(text.starts_with(&format!("wrong\t{} bodies\t12 the same\n", expected.len() + 12)), "{text}");
    // This needs no trait. The function before it does.
    assert!(text.contains("\tmissing:  at tests/types/wrong.rs:"), "{text}");
    // rustc has something to say about each of them, and two things about `named` and `added`.
    let errors = messages.lines().filter(|line| line.starts_with("error") && !line.contains("aborting")).count();
    assert_eq!(errors, expected.len() + 2, "{messages}");
}
