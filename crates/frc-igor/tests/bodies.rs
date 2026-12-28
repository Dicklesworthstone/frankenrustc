//! Custody and rustc build the same bodies (plan §26.3, spike K10).

use std::path::Path;
use std::process::Command;

struct Run {
    bodies: usize,
    same: usize,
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
    let out = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("bodies-{folder}"));
    std::fs::create_dir_all(&out).unwrap();
    let mut igor = Command::new(env!("CARGO_BIN_EXE_frc-igor"));
    igor.current_dir(env!("CARGO_MANIFEST_DIR")).env("RUSTC_ICE", "0").env("FRC_IGOR_PHASES", "built");
    igor.envs(with.iter().copied());
    igor.arg(format!("tests/bodies/{program}.rs")).args(["--edition=2024", "--crate-type=rlib", "--emit=metadata"]);
    let done = igor.arg("--out-dir").arg(&out).output().unwrap();
    let messages = String::from_utf8_lossy(&done.stderr).into_owned();

    let mut files = std::fs::read_dir(&out).unwrap().map(|file| file.unwrap().path());
    let file = files.find(|path| path.extension().is_some_and(|ending| ending == "built"));
    let text = std::fs::read_to_string(file.unwrap_or_else(|| panic!("Igor wrote nothing: {messages}"))).unwrap();
    println!("{program} with {with:?} by {}:\n{text}", env!("CARGO_BIN_EXE_frc-igor"));
    let (head, others) = text.split_once('\n').unwrap();
    let number = |name: &str| {
        let column = head.split('\t').find_map(|column| column.strip_suffix(name));
        column.unwrap_or_else(|| panic!("no{name} in {head}")).parse().unwrap()
    };
    let others = others.lines().filter(|line| !line.starts_with("0\t")).map(|line| {
        let mut columns = line.splitn(3, '\t').map(str::to_owned);
        let mut column = || columns.next().unwrap();
        (column().parse().unwrap(), column(), column())
    });
    Run { bodies: number(" bodies"), same: number(" the same"), others: others.collect(), messages }
}

/// Matches with guards, names by reference, slices, nested enums, `let else`, drops, loops, closures and written types.
#[test]
fn bodies_are_those_of_rustc() {
    let run = run("rules", "rules", &[]);
    assert!(!run.messages.contains("error"), "{}", run.messages);
    // rustc needs this constant for a pattern, and has consumed its body by then.
    let [(1, why, name)] = &run.others[..] else { panic!("{:#?}", run.others) };
    assert_eq!(
        (&why[..], &name[..]),
        ("left out: rustc has consumed the body to compute a constant", "whole_numbers::MIDDLE")
    );
    // All bodies in the program: a new one has to be counted here.
    assert_eq!((run.bodies, run.same), (71, 70));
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

/// Whoever builds a body first finds the caches of rustc's queries empty. The results must not depend on that.
#[test]
fn the_order_does_not_matter() {
    let run = run("rules", "custody-first", &[("FRC_IGOR_BUILT_FIRST", "1")]);
    assert_eq!((run.different(), run.same), (0, 70), "{:#?}", run.others);
}

/// One wrong thing in a body is enough: a missing drop, two ways out in the wrong order, a copy where rustc moves, and a
/// variable that is `mut` and should not be, or the other way round.
#[test]
fn a_wrong_body_is_noticed() {
    let wrong = [("drop", "another action"), ("edge", "another"), ("move", "whether it moves"), ("mut", "variable")];
    std::thread::scope(|scope| {
        for (what, expected) in wrong {
            scope.spawn(move || {
                let run = run("rules", what, &[("FRC_IGOR_WRONG_BODIES", what)]);
                assert!(run.different() >= 25, "{what}: only {} differ", run.different());
                assert_eq!(run.bodies, run.same + run.different() + 1, "{what}");
                for (_, why, example) in run.others.iter().filter(|(_, why, _)| why.starts_with("different: ")) {
                    assert!(why.contains(expected), "{what}: {why}: {example}");
                }
            });
        }
    });
}
