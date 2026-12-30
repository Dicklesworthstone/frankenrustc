//! Custody and rustc check the borrows of the same functions and have to agree on every one (plan §12.10).

use std::path::Path;
use std::process::Command;

/// What Igor says about a program: how many functions it has, how many were compared, and the lines about the others.
struct Compared {
    accepted_by_rustc: bool,
    functions: usize,
    compared: usize,
    others: Vec<String>,
    /// What Igor could not read off the types, so that it asked rustc's solver. That is slow, but no disagreement.
    asked: Vec<String>,
}

fn compare(program: &str, run: &str, with: &[(&str, &str)]) -> Compared {
    let out = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("borrows-{run}"));
    std::fs::create_dir_all(&out).unwrap();
    // What an earlier run has left here must not count if Igor writes nothing now.
    let file = out.join(program).with_extension("borrows");
    std::fs::write(&file, "").unwrap();
    let mut igor = Command::new(env!("CARGO_BIN_EXE_frc-igor"));
    igor.current_dir(env!("CARGO_MANIFEST_DIR")).env("RUSTC_ICE", "0").env("FRC_IGOR_PHASES", "borrows");
    igor.envs(with.iter().copied());
    igor.arg(format!("tests/borrows/{program}.rs")).args(["--edition=2024", "--crate-type=rlib", "--emit=metadata"]);
    let done = igor.arg("--out-dir").arg(&out).output().unwrap();
    let messages = String::from_utf8_lossy(&done.stderr);
    assert!(!messages.contains("internal compiler error"), "{messages}");

    let text = std::fs::read_to_string(file).unwrap();
    assert!(!text.is_empty(), "Igor wrote nothing about {program}: {messages}");
    let mut lines = text.lines();
    let first: Vec<_> = lines.next().unwrap().split('\t').collect();
    let number = |column: usize| first[column].split(' ').next().unwrap().parse().unwrap();
    let is_question =
        |line: &&str| line.split('\t').nth(1).is_some_and(|why| why.starts_with("the solver was asked about a "));
    let (asked, others): (Vec<_>, Vec<_>) = lines.partition(is_question);
    let owned = |lines: Vec<&str>| lines.into_iter().map(str::to_owned).collect();
    Compared {
        accepted_by_rustc: done.status.success(),
        functions: number(1),
        compared: number(2),
        others: owned(others),
        asked: owned(asked),
    }
}

/// Custody checks rustc's bodies, and those that it builds itself.
const SOURCES: [(&str, &[(&str, &str)]); 2] = [("theirs", &[]), ("ours", &[OWN_BODIES])];
const OWN_BODIES: (&str, &str) = ("FRC_IGOR_OWN_BODIES", "1");

#[test]
fn loans_end_where_those_of_rustc_do() {
    for (source, with) in SOURCES {
        let result = compare("accept", &format!("accept-{source}"), with);
        assert!(result.accepted_by_rustc);
        assert!(result.others.is_empty(), "{source}: {:#?}", result.others);
        assert_eq!(result.compared, result.functions);
        assert!(result.compared >= 18, "only {} functions", result.compared);
        // Only an associated type with a region of its own that need not be alive is still a question, and where a clause
        // is about a type without parameters or about what has a size.
        let known = ["::Lender::Item", "::Stretches::Item", "Near<", "a size where bounds say what has one"];
        let is_known = |line: &String| known.iter().any(|part| line.contains(part));
        assert!(result.asked.iter().all(is_known), "{source}: {:#?}", result.asked);
    }
}

#[test]
fn loans_of_coroutines_end_where_those_of_rustc_do() {
    for (source, with) in SOURCES {
        let result = compare("coroutines", &format!("coroutines-{source}"), with);
        assert!(result.accepted_by_rustc);
        assert!(result.others.is_empty(), "{source}: {:#?}", result.others);
        assert_eq!(result.compared, result.functions);
        assert!(result.compared >= 12, "only {} functions", result.compared);
    }
}

/// Every fact that is read off the structure of types is also asked from rustc's solver, and has to be the same.
#[test]
fn the_solver_says_what_the_structure_says() {
    for program in ["accept", "reject", "coroutines", "coroutines_rejected"] {
        let result = compare(program, &format!("both-{program}"), &[("FRC_IGOR_PLANS", "both")]);
        let is_same = |line: &String| line.contains("rejected by both");
        assert!(result.others.iter().all(is_same), "{:#?}", result.others);
        assert!(result.compared > 0, "nothing of {program} was compared");
    }
}

#[test]
fn what_rustc_rejects_is_rejected() {
    for program in ["reject", "coroutines_rejected"] {
        for (source, with) in SOURCES {
            let result = compare(program, &format!("{program}-{source}"), with);
            assert!(!result.accepted_by_rustc);
            let (rejected, others): (Vec<_>, Vec<_>) =
                result.others.iter().partition(|line| line.contains("rejected by both"));
            assert!(others.is_empty(), "{source}: {others:#?}");
            // The first line about a reason has the number of functions, and there is not a line for each of them.
            let number = |line: &&String| line.split('\t').next().unwrap().parse::<usize>().unwrap();
            let count = rejected.iter().map(number).sum::<usize>();
            assert_eq!(count + result.compared, result.functions);
            // Everything else is there only for others to use.
            let file = Path::new(env!("CARGO_MANIFEST_DIR")).join(format!("tests/borrows/{program}.rs"));
            let text = std::fs::read_to_string(file).unwrap();
            let faults = text.lines().filter(|line| line.trim_start().starts_with("pub fn ")).count();
            assert_eq!(count, faults, "{source}: {rejected:#?}");
        }
    }
}

/// Without the exception that rustc makes, programs with Bevy would be rejected.
#[test]
fn bevy_may_take_more_for_granted() {
    for (source, with) in SOURCES {
        let result = compare("bevy_ecs", &format!("bevy_ecs-{source}"), with);
        assert_eq!((result.functions, result.compared), (3, 2));
        let [other] = &result.others[..] else { panic!("{source}: {:#?}", result.others) };
        assert!(other.contains("rejected by both") && other.contains("takes_another_set"), "{source}: {other}");
    }
}

/// Where Custody cannot decide, it has to say that. rustc rejects two of these three functions.
#[test]
fn what_cannot_be_decided_is_left_out() {
    for (source, with) in SOURCES {
        let result = compare("left_out", &format!("left_out-{source}"), with);
        assert!(!result.accepted_by_rustc);
        assert_eq!((result.functions, result.compared), (3, 0));
        assert!(result.others.iter().all(|line| line.contains("\tleft out: ")), "{source}: {:#?}", result.others);
        for why in ["a closure below a type that has to outlive the region", "a constant parameter with regions"] {
            assert!(result.others.iter().any(|line| line.contains(why)), "{source}, {why}: {:#?}", result.others);
        }
    }
}

/// If the builder makes a copy out of a move, the borrow checker misses that something is used after it has moved.
#[test]
fn a_spoiled_body_is_noticed() {
    let result = compare("reject", "spoiled", &[OWN_BODIES, ("FRC_IGOR_WRONG_BODIES", "move")]);
    assert!(result.others.iter().any(|line| line.contains("only rustc rejects it")), "{:#?}", result.others);
    let result = compare("accept", "spoiled-accept", &[OWN_BODIES, ("FRC_IGOR_WRONG_BODIES", "move")]);
    assert!(result.others.iter().any(|line| line.contains("different: another body")), "{:#?}", result.others);
}

/// If the plan of every call lacks one demand, some loans end elsewhere, and the solver says something else.
#[test]
fn a_missing_demand_is_noticed() {
    let result = compare("accept", "wrong", &[("FRC_IGOR_WRONG_BORROWS", "1"), ("FRC_IGOR_PLANS", "both")]);
    for sign in ["another end of a loan", "different: the solver says something else about a call"] {
        assert!(result.others.iter().any(|line| line.contains(sign)), "no {sign}: {:#?}", result.others);
    }
}
