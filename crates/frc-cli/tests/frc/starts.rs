//! `frc run` and `frc test` against Cargo: what starts, in which order, with what around it, what people read, and how it ends.
//! Both work in a folder of their own with the same inside, so every path that they print has to be the same too.

use crate::both::{Ran, named, run};
use crate::builds::with_igor;
use crate::place::{Place, SHARED, tools};
use std::path::Path;
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};
use std::{env, fs, thread};

/// How many files with tests the first package has, besides its library, its program, its example and one without harness.
const TESTS: usize = 20;

const FILES: &[(&str, &str)] = &[
    ("Cargo.toml", "[workspace]\nmembers = [\"one\", \"two\"]\nresolver = \"3\"\n"),
    (
        "one/Cargo.toml",
        "[package]\nname = \"one\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\
         [[example]]\nname = \"show\"\ntest = true\n[[test]]\nname = \"own\"\nharness = false\n",
    ),
    ("one/build.rs", "fn main() { println!(\"cargo::rustc-env=OF_SCRIPT=built\"); }\n"),
    (
        "one/src/lib.rs",
        r#"//! ```
//! one::end("doc-one");
//! ```
use std::io::Read as _;
use std::{env, fs, io, process};

/// Everything around a program that comes from who has started it.
pub fn says() -> String {
    let mut input = String::new();
    io::stdin().read_to_string(&mut input).unwrap();
    let mut lines = vec![format!("in {:?}", env::current_dir().unwrap()), format!("reads {input:?}")];
    lines.push(format!("{:?}", env::args().skip(1).collect::<Vec<_>>()));
    // Not that of the whole program: its first thread blocks all signals for a moment whenever it starts another one.
    let status = fs::read_to_string("/proc/thread-self/status").unwrap();
    // The signals that are blocked and ignored. As plain numbers, because what looks like a hash is not compared.
    for line in status.lines().filter(|line| line.starts_with("SigBlk") || line.starts_with("SigIgn")) {
        let (name, signals) = line.split_once(":\t").unwrap();
        lines.push(format!("{name} {}", u64::from_str_radix(signals, 16).unwrap()));
    }
    let mut files: Vec<_> = fs::read_dir("/proc/self/fd").unwrap().map(|file| file.unwrap().file_name()).collect();
    files.sort();
    lines.push(format!("{files:?}"));
    let mut variables: Vec<(String, String)> = env::vars().collect();
    variables.sort();
    // Cargo looks for certificates for its own downloads, and everything that it starts inherits where they are. frc has none.
    for (name, value) in variables.into_iter().filter(|(name, _)| !name.starts_with("SSL_CERT_")) {
        // The folders in it have other names.
        lines.push(if name == "LD_LIBRARY_PATH" { name } else { format!("{name}={value}") });
    }
    lines.join("\n")
}

/// Ends as the variable `ENDS` wants it for this name.
pub fn end(name: &str) {
    let ends = env::var("ENDS").unwrap_or_default();
    match ends.split(',').find_map(|end| end.strip_prefix(name)?.strip_prefix('=')) {
        Some("panic") => panic!("{name} panics"),
        Some("exit") => process::exit(3),
        Some("abort") => process::abort(),
        Some("wait") => {
            fs::write(env::var("WAITS").unwrap(), process::id().to_string()).unwrap();
            std::thread::sleep(std::time::Duration::from_secs(60));
        }
        _ => {}
    }
}

#[test]
fn of_library() {
    println!("{}\n{}", env!("OF_SCRIPT"), says());
    end("lib");
}
"#,
    ),
    (
        "one/src/main.rs",
        "fn main() {\n    println!(\"{}\", one::says());\n    one::end(\"main\");\n}\n\
         #[test]\nfn of_program() {\n    println!(\"{}\", one::says());\n    one::end(\"bin\");\n}\n",
    ),
    (
        "one/examples/show.rs",
        "fn main() { println!(\"{}\", one::says()); }\n#[test]\nfn of_example() { one::end(\"show\"); }\n",
    ),
    ("one/tests/own.rs", "fn main() {\n    println!(\"{}\", one::says());\n    one::end(\"own\");\n}\n"),
    (
        "two/Cargo.toml",
        "[package]\nname = \"two\"\nversion = \"0.1.0\"\nedition = \"2024\"\n[dependencies]\none = { path = \"../one\" }\n",
    ),
    (
        "two/src/lib.rs",
        "/// ```\n/// assert_eq!(two::two(), 2);\n/// one::end(\"doc-two\");\n/// ```\n///\n\
         /// ```compile_fail\n/// two::three();\n/// ```\npub fn two() -> u32 { 2 }\n\
         #[test]\nfn of_second() { one::end(\"two\"); }\n",
    ),
];

/// The same place once for frc and once for Cargo.
struct Pair {
    ours: Place,
    theirs: Place,
}

impl Pair {
    fn new(name: &str, files: &[(&str, &str)]) -> Pair {
        let place = |who: &str| {
            let mut place = with_igor(Place::with(&format!("{name}-{who}"), files));
            // With more than one the order of what they print is another one each time.
            place.environment.insert("RUST_TEST_THREADS".into(), "1".into());
            fs::write(place.folder.join("input"), "input").expect("a file");
            place
        };
        Pair { ours: place("ours"), theirs: place("cargo") }
    }

    fn with_tests(name: &str, numbers: impl IntoIterator<Item = usize>) -> Pair {
        let pair = Pair::new(name, FILES);
        for n in numbers {
            let text = format!("#[test]\nfn of_file() {{\n    println!(\"{n}\");\n    one::end(\"t{n:02}\");\n}}\n");
            pair.ours.write(&format!("work/one/tests/t{n:02}.rs"), &text);
            pair.theirs.write(&format!("work/one/tests/t{n:02}.rs"), &text);
        }
        pair
    }

    /// Runs both in the same folder below `work`. Everything after the build has to be the same, and the exit code. Cargo must
    /// not have helped.
    #[track_caller]
    fn same(&self, folder: &str, arguments: &[&str], more: &[(&str, &str)]) -> Ran {
        let for_ours = [&["frc"], arguments].concat();
        let program = named(&self.ours, "cargo-frc");
        let ours = run(&self.ours, &program, &self.ours.work().join(folder), &for_ours, more);
        let theirs = run(&self.theirs, &tools().0, &self.theirs.work().join(folder), arguments, more);
        let told = format!("{arguments:?} {more:?}\n{}\n---\n{}", ours.all(), theirs.all());
        assert_eq!(after_build(&self.ours, &ours), after_build(&self.theirs, &theirs), "{told}");
        assert_eq!(comparable(&self.ours, &ours.output), comparable(&self.theirs, &theirs.output), "{told}");
        assert_eq!(ours.code, theirs.code, "{told}");
        // Nobody changes anything between two runs, so there is as much left to do for both.
        assert_eq!(ours.built(), theirs.built(), "{told}");
        if arguments.contains(&"-q") {
            assert!(ours.summary.is_empty(), "{told}");
        } else {
            ours.assert_says(&["rung R1"]);
        }
        ours
    }
}

/// The messages from the end of the build on.
fn after_build(place: &Place, ran: &Ran) -> Vec<String> {
    let first = ran.messages.iter().position(|line| line.contains("    Finished ")).unwrap_or(0);
    ran.messages[first..].iter().map(|line| comparable(place, line)).collect()
}

/// A text without what is different each time: the folder of the test, hashes, times and the numbers of threads.
fn comparable(place: &Place, text: &str) -> String {
    let text = text.replace(&place.folder.display().to_string(), "PLACE");
    let lines = text.lines().map(|line| {
        if let (true, Some((start, _))) = (line.contains("Finished"), line.split_once(" target(s) in ")) {
            return start.to_owned();
        }
        // It names our own folders for libraries. The tests of `frc-cargo` compare each of its arguments.
        if line.starts_with("     Running `") && line.contains("rustdoc --edition=") {
            return "     Running rustdoc".to_owned();
        }
        let is_thread = line.starts_with("thread '");
        let mut result = String::new();
        for part in line.split_inclusive(|letter: char| !letter.is_ascii_alphanumeric() && letter != '.') {
            let word = part.trim_end_matches(|letter: char| !letter.is_ascii_alphanumeric() && letter != '.');
            let is_hash = word.len() == 16 && word.bytes().all(|byte| byte.is_ascii_hexdigit());
            let time = word.trim_end_matches('.').strip_suffix('s').filter(|time| time.contains('.'));
            let is_time = time.is_some_and(|time| time.parse::<f64>().is_ok());
            let is_number = is_thread && word.bytes().all(|byte| byte.is_ascii_digit());
            let is_same = !(is_hash || is_time || is_number && !word.is_empty());
            result.push_str(if is_same { word } else { "*" });
            result.push_str(&part[word.len()..]);
        }
        result
    });
    lines.collect::<Vec<_>>().join("\n")
}

/// The names of the tests that were started, in their order.
fn started(ran: &Ran) -> Vec<&str> {
    let lines = ran.messages.iter().filter_map(|line| {
        let line = line.trim_start();
        line.strip_prefix("Running ").or_else(|| line.starts_with("Doc-tests ").then_some(line))
    });
    lines.map(|line| line.split(" (").next().unwrap_or(line)).collect()
}

#[test]
#[ignore = "needs Igor, named by FRC_IGOR"]
fn all_tests_run_in_the_same_order() {
    let pair = Pair::with_tests("tests", 0..TESTS);
    let first = pair.same("", &["test"], &[]);
    first.assert_says(&["rustdoc compiled the examples of `one`, `two` with LLVM: "]);
    first.assert_says(&["plan ", " + build ", " + tests ", " + doc tests ", " = "]);
    let tests = started(&first);
    assert_eq!(tests.len(), TESTS + 7, "{tests:?}");
    assert_eq!(tests[TESTS + 5..], ["Doc-tests one", "Doc-tests two"], "{tests:?}");
    // One has no harness, and rustdoc runs an example that must not compile for itself.
    assert_eq!(first.output.matches("test result: ok. 1 passed").count(), TESTS + 7, "{}", first.all());

    // The next time there is nothing to build, and all of them run again.
    let again = pair.same("", &["test"], &[]);
    again.assert_says(&[": 0 compiled, 0 build scripts run, "]);
    assert_eq!(started(&again), tests);

    for (folder, arguments) in [
        // Everything that is around a test.
        ("", &["test", "--", "--no-capture"][..]),
        ("one/src", &["test", "--", "--no-capture", "of_", "a 'b'"]),
        ("", &["test", "-p", "one", "--test", "t03", "--test", "t01", "--test", "own", "--", "--list"]),
        ("", &["test", "--workspace", "--lib", "of_second", "--", "--exact"]),
        ("", &["test", "--workspace", "--exclude", "one"]),
        ("one", &["test", "--bins", "--example", "show"]),
        ("two", &["test", "--doc", "--", "--no-capture"]),
        ("", &["test", "-q"]),
        ("", &["test", "-q", "--doc"]),
        ("", &["test", "-v", "of_second", "--", "it's", "a b"]),
        ("two", &["test", "-v"]),
        ("", &["test", "--no-run"]),
        ("one/tests", &["test", "--no-run", "-v", "x y"]),
        ("", &["test", "--no-run", "-q"]),
        ("two", &["test", "--manifest-path", "../one/Cargo.toml", "--test", "own"]),
    ] {
        pair.same(folder, arguments, &[]);
    }
}

/// What one command has made is there for the next one. The other tests show this only for commands of the same kind.
#[test]
#[ignore = "needs Igor, named by FRC_IGOR"]
fn what_is_built_is_there_for_tests() {
    let pair = Pair::with_tests("in-turn", [1]);
    for (arguments, built) in [
        (&["build", "--workspace"][..], &["one", "two"][..]),
        // `one` is not among the packages that were asked for now.
        (&["test", "-p", "two", "--no-run"], &["two"]),
        (&["run", "-p", "one"], &[]),
        (&["test", "--workspace", "--no-run"], &["one"]),
        (&["build", "-p", "two"], &[]),
    ] {
        assert_eq!(pair.same("", arguments, &[]).built(), built, "{arguments:?}");
    }
}

/// What is said about a test that fails, and what runs after it.
#[test]
#[ignore = "needs Igor, named by FRC_IGOR"]
fn a_test_that_fails_is_told_the_same() {
    let pair = Pair::with_tests("failing", [3, 7, 12, 19]);
    for (folder, arguments, ends, code) in [
        ("", &["test"][..], "t07=panic", 101),
        ("one", &["test"], "t07=panic", 101),
        ("one", &["test", "-p", "one"], "t07=exit", 3),
        ("one", &["test", "--workspace"], "t07=exit", 3),
        // Only tests of one package, but there are others where they come from.
        ("", &["test", "--test", "t07"], "t07=panic", 101),
        ("one", &["test", "--workspace", "--test", "t07"], "t07=panic", 101),
        ("one", &["test", "--test", "t07", "--", "--no-capture"], "t07=exit", 3),
        ("one", &["test", "-q"], "t07=exit", 3),
        ("one", &["test", "--test", "own"], "own=exit", 3),
        ("one", &["test"], "t07=abort", 101),
        ("", &["test", "-v"], "lib=abort", 101),
        ("two", &["test"], "doc-two=panic", 101),
        ("two", &["test", "-v"], "two=panic", 101),
        ("", &["test", "--no-fail-fast"], "bin=panic", 101),
        (
            "one",
            &["test", "--no-fail-fast"],
            "lib=exit,bin=abort,show=panic,t07=panic,t12=exit,own=exit,doc-one=panic",
            101,
        ),
        ("", &["test", "--no-fail-fast"], "t19=exit,doc-one=panic,two=panic,doc-two=panic", 101),
    ] {
        let ran = pair.same(folder, arguments, &[("ENDS", ends)]);
        assert_eq!(ran.code, Some(code), "{}", ran.all());
    }
    // Without Cargo's name it has its own exit codes: the program or its tests are wrong.
    let frc = Path::new(env!("CARGO_BIN_EXE_frc"));
    let ran = run(&pair.ours, frc, &pair.ours.work(), &["test", "-p", "one"], &[("ENDS", "t07=exit")]);
    assert_eq!(ran.code, Some(1), "{}", ran.all());
}

#[test]
#[ignore = "needs Igor, named by FRC_IGOR"]
fn a_program_starts_and_ends_the_same() {
    let pair = Pair::new("programs", FILES);
    for (folder, arguments, ends) in [
        ("", &["run", "--", "a b", "", "--release", "it's"][..], ""),
        ("one/src", &["run", "-v", "x"], "main=exit"),
        ("one", &["run", "-q", "--bin", "one"], "main=panic"),
        ("", &["run", "--example", "show", "-p", "one"], ""),
        ("", &["run"], "main=abort"),
        ("target/debug", &["run", "--bin", "one"], ""),
        ("target", &["run", "--bin", "one"], ""),
    ] {
        let ran = pair.same(folder, arguments, &[("ENDS", ends)]);
        if !arguments.contains(&"-q") {
            ran.assert_says(&["plan ", " + build ", " = "]);
        }
    }
    // Its library for all programs is in a folder that the system does not know.
    Pair::new("run-shared", SHARED).same("", &["run"], &[]);

    // Nobody starts anything if the program is wrong, and Cargo does what frc cannot.
    let file = "work/one/src/main.rs";
    let text = fs::read_to_string(pair.ours.folder.join(file)).expect("a file");
    let frc = Path::new(env!("CARGO_BIN_EXE_frc"));
    pair.ours.write(file, &text.replace("one::end(\"main\")", "one::end(5)"));
    let ran = run(&pair.ours, frc, &pair.ours.work(), &["run"], &[]);
    assert!(ran.code == Some(1) && ran.output.is_empty(), "{}", ran.all());
    assert!(ran.messages.iter().any(|line| line.starts_with("error: could not compile `one`")), "{}", ran.all());
    pair.ours.write(file, &text);
    let runner = [("CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_RUNNER", "env RUNS=1")];
    let [ours, theirs] = [&pair.ours, &pair.theirs].map(|place| (place, place.work()));
    let ran = run(ours.0, frc, &ours.1, &["run"], &runner);
    let by_cargo = run(theirs.0, &tools().0, &theirs.1, &["run"], &runner);
    assert_eq!(comparable(ours.0, &ran.output), comparable(theirs.0, &by_cargo.output));
    assert!(ran.code == Some(0) && ran.output.contains("\nRUNS=1\n"), "{}", ran.all());
    ran.assert_says(&["rung R0, Cargo builds everything", "the configuration names `env` for starting programs"]);
    assert!(!ran.summary.iter().any(|line| line.contains(" + try ")), "frc knows this before it builds: {}", ran.all());
}

/// Whoever ends frc wants that the tests end. Until then nobody has to wait for them: the build before them is over.
#[test]
#[ignore = "needs Igor, named by FRC_IGOR"]
fn a_test_ends_with_frc() {
    let place = with_igor(Place::with("ends", FILES));
    let waits = place.folder.join("waits");
    let mut command = Command::new(env!("CARGO_BIN_EXE_frc"));
    command.args(["test", "-p", "one", "--lib"]).current_dir(place.work()).env_clear().envs(&place.environment);
    command.env("CARGO", tools().0).env("ENDS", "lib=wait").env("WAITS", &waits);
    let mut frc = command.stdin(Stdio::null()).stdout(Stdio::null()).stderr(Stdio::null()).spawn().expect("frc");
    let wait_for = |what: &str, is_so: &dyn Fn() -> bool| {
        let start = Instant::now();
        while !is_so() {
            assert!(start.elapsed() < Duration::from_secs(50), "{what}");
            thread::sleep(Duration::from_millis(5));
        }
    };
    let number = || fs::read_to_string(&waits).ok().filter(|number| !number.is_empty());
    wait_for("the test does not start", &|| number().is_some());
    let status = format!("/proc/{}/status", number().expect("a number"));
    let other =
        run(&place, Path::new(env!("CARGO_BIN_EXE_frc")), &place.work(), &["test", "-p", "one", "--no-run"], &[]);
    assert_eq!(other.code, Some(0), "{}", other.all());
    assert!(!other.messages.iter().any(|line| line.contains("waiting")), "{}", other.all());
    assert!(Path::new(&status).exists(), "the test has not waited");
    frc.kill().expect("it runs");
    frc.wait().expect("it ends");
    // A process that nobody has asked about yet is over too.
    let is_over = || fs::read_to_string(&status).map_or(true, |status| status.contains("State:\tZ"));
    wait_for("the test goes on alone", &is_over);
}
