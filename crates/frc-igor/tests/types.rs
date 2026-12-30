//! Cortex finds the types in bodies, and refuses the bodies that rustc's type checker refuses (plan §26.3, spike K7).
//!
//! That the types are those of rustc is tested for more programs in `agree.rs`.

use std::path::Path;
use std::process::Command;

/// What Igor writes about a program, and what rustc says.
fn run(program: &str) -> (String, String) {
    let out = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("types-{program}"));
    std::fs::create_dir_all(&out).unwrap();
    // The folder stays from one run to the next, and an old answer must not count.
    let file = out.join(program).with_extension("types");
    std::fs::write(&file, "").unwrap();
    let mut igor = Command::new(env!("CARGO_BIN_EXE_frc-igor"));
    igor.current_dir(env!("CARGO_MANIFEST_DIR")).env("RUSTC_ICE", "0").env("FRC_IGOR_PHASES", "types");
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

#[test]
fn right_bodies_are_accepted_with_the_types_of_rustc() {
    let (text, messages) = run("right");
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
    let (text, messages) = run("wrong");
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
