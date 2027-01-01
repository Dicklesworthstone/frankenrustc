//! `frc check` needs no machine code of ours, so these tests run everywhere. They show that units run in the right order, that
//! nothing is built again that did not change and everything that did, and that people read what Cargo would tell them.

use crate::both::{Ran, cargo, frc};
use crate::place::Place;
use std::os::unix::fs::symlink;
use std::process::Command;
use std::time::{Duration, SystemTime};
use std::{fs, thread};

/// A program that needs a library and a macro, with build scripts that say what they read, and one that does not.
pub const LAYERS: &[(&str, &str)] = &[
    (
        "Cargo.toml",
        "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2024\"\n[workspace]\n[features]\nmore = []\n\
         [dependencies]\nlow = { path = \"low\" }\nmade = { path = \"made\" }\nderive = { path = \"derive\" }\n",
    ),
    ("src/main.rs", "mod part;\nfn main() {\n    let unused = low::low();\n    println!(\"{}\", part::PART);\n}\n"),
    ("src/part.rs", "pub const PART: &str = include_str!(\"part.txt\");\n"),
    ("src/part.txt", "text"),
    ("low/Cargo.toml", "[package]\nname = \"low\"\nversion = \"0.1.0\"\nedition = \"2024\"\n"),
    (
        "low/src/lib.rs",
        "pub fn low() -> Option<&'static str> {\n    let more = 1;\n    option_env!(\"LOW_LEVEL\")\n}\n",
    ),
    (
        "derive/Cargo.toml",
        "[package]\nname = \"derive\"\nversion = \"0.1.0\"\nedition = \"2024\"\n[lib]\nproc-macro = true\n",
    ),
    (
        "derive/src/lib.rs",
        "#[proc_macro]\npub fn make(tokens: proc_macro::TokenStream) -> proc_macro::TokenStream { tokens }\n",
    ),
    (
        "made/Cargo.toml",
        "[package]\nname = \"made\"\nversion = \"0.1.0\"\nedition = \"2024\"\n[dependencies]\nany = { path = \"any\" }\n",
    ),
    (
        "made/build.rs",
        "fn main() {\n    println!(\"cargo::rerun-if-changed=input\");\n    println!(\"cargo::rerun-if-env-changed=MADE\");\n\
         \n    let made = std::env::var(\"MADE\").map_or(0, |made| made.len());\n\
         \n    println!(\"cargo::warning=made {made}\");\n\
         \n    let input = std::fs::read_to_string(\"input/a\").unwrap().trim().len();\n\
         \n    let out = std::env::var(\"OUT_DIR\").unwrap();\n\
         \n    std::fs::write(out + \"/made.rs\", format!(\"pub const MADE: usize = {made} + {input};\")).unwrap();\n}\n",
    ),
    ("made/input/a", "input"),
    ("made/src/lib.rs", "include!(concat!(env!(\"OUT_DIR\"), \"/made.rs\"));\n"),
    ("made/any/Cargo.toml", "[package]\nname = \"any\"\nversion = \"0.1.0\"\nedition = \"2024\"\n"),
    ("made/any/build.rs", "fn main() {}\n"),
    ("made/any/src/lib.rs", "\n"),
    ("made/any/notes", "notes\n"),
];

/// Runs both, and expects the same from both. What only frc says is in what comes back.
#[track_caller]
pub fn same(place: &Place, arguments: &[&str], more: &[(&str, &str)]) -> Ran {
    let (ours, theirs) = (frc(place, arguments, more), cargo(place, arguments, more));
    assert_eq!(ours.sorted(), theirs.sorted(), "{arguments:?} {more:?}\n{}\n---\n{}", ours.all(), theirs.all());
    let code = if theirs.code == Some(101) { Some(1) } else { theirs.code };
    assert_eq!(ours.code, code, "{}", ours.all());
    ours
}

pub const NOTHING: &[&str] = &[": 0 compiled, 0 build scripts run, "];

#[test]
fn what_changed_is_built_again_and_nothing_else() {
    let place = Place::with("layers", LAYERS);
    // A link to nothing among the files of a package is no reason to run its script each time.
    symlink("end-of-the-link", place.work().join("made/any/link")).expect("a link");
    let check = &["check"][..];
    let first = same(&place, check, &[]);
    assert_eq!(first.built(), ["any", "app", "derive", "low", "made"], "{}", first.all());
    first.assert_says(&["rung R1", ": 7 compiled, 2 build scripts run, 0 up to date"]);
    for start in ["    Checking app v0.1.0 (", "   Compiling derive v0.1.0 ("] {
        assert!(first.messages.iter().any(|line| line.starts_with(start)), "{start}: {}", first.all());
    }
    // The warnings come again although nothing is built.
    same(&place, check, &[]).assert_says(NOTHING);

    // What Cargo builds again, and what we do. Cargo builds everything that stands on a build script that ran. We look whether
    // the script made something else this time.
    for (file, text, by_cargo, by_us, count) in [
        (
            "low/src/lib.rs",
            "pub fn low() -> u32 { let more = 2; 3 }\n",
            &["app", "low"][..],
            &["app", "low"][..],
            (2, 0),
        ),
        ("src/part.rs", "pub const PART: &str = include_str!(\"part.txt\"); // more\n", &["app"], &["app"], (1, 0)),
        ("src/part.txt", "another", &["app"], &["app"], (1, 0)),
        ("made/input/a", "a longer input", &["app", "made"], &["app", "made"], (2, 1)),
        ("made/input/b", "a new file in a folder that the script reads", &["app", "made"], &["made"], (0, 1)),
        ("made/any/notes", "a file that the script may read", &["any", "app", "made"], &["any"], (0, 1)),
        ("made/any/more", "a new file that the script may read", &["any", "app", "made"], &["any"], (0, 1)),
        ("made/any/end-of-the-link", "now the link leads here", &["any", "app", "made"], &["any"], (0, 1)),
        ("made/any/build.rs", "fn main() { let other = 1; }\n", &["any", "app", "made"], &["any"], (1, 1)),
    ] {
        place.write(&format!("work/{file}"), text);
        // A file that is this new when a script reads it could change again without a new time. So the script runs once more.
        thread::sleep(Duration::from_millis(60));
        let (ours, theirs) = (frc(&place, check, &[]), cargo(&place, check, &[]));
        assert_eq!((ours.code, theirs.code), (Some(0), Some(0)), "{file}: {}", ours.all());
        assert_eq!(theirs.built(), by_cargo, "{file}: {}", theirs.all());
        assert_eq!(ours.built(), by_us, "{file}: {}", ours.all());
        ours.assert_says(&[&format!(": {} compiled, {} build scripts run, ", count.0, count.1)]);
        same(&place, check, &[]).assert_says(NOTHING);
    }
}

/// Files that a build script can read although they lie in unusual places. Each case changes one file, and then both have to
/// do the same: run the script again, or not.
#[test]
fn a_script_runs_again_for_the_same_files_as_with_cargo() {
    let manifest = |name: &str| format!("[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nedition = \"2024\"\n");
    for (name, has_git, script, cases) in [
        // Nothing is known about what it reads.
        (
            "silent",
            true,
            "fn main() {}\n",
            &[
                (".settings", true),
                ("data/target/a.txt", true),
                ("data/.b.txt", true),
                ("far/a.txt", true),
                ("far/.b.txt", true),
                ("a.log", false),
                ("kept.log", true),
                ("inner/src/lib.rs", false),
                ("target/made.txt", false),
                (".git/description", false),
            ][..],
        ),
        (
            "silent without git",
            false,
            "fn main() {}\n",
            &[
                (".settings", false),
                ("data/target/a.txt", true),
                ("data/.b.txt", false),
                ("far/a.txt", true),
                ("a.log", true),
                ("inner/src/lib.rs", false),
                ("target/made.txt", false),
            ][..],
        ),
        (
            "says it",
            true,
            "fn main() { println!(\"cargo::rerun-if-changed=data\"); }\n",
            &[
                ("data/.b.txt", true),
                ("data/target/a.txt", true),
                ("data/again/far/a.txt", true),
                ("data/again/far/new.txt", true),
                ("data/inner/src/lib.rs", true),
                (".settings", false),
                ("kept.log", false),
            ],
        ),
    ] {
        let place = Place::with(&format!("script {name}"), &[("../far/a.txt", "")]);
        place.write("work/Cargo.toml", &(manifest("app") + "[workspace]\n"));
        place.write("work/build.rs", script);
        place.write("work/.gitignore", "*.log\n");
        for file in ["src/lib.rs", "a.log", "kept.log", ".settings", "data/.b.txt", "data/target/a.txt", "data/again/b"]
        {
            place.write(&format!("work/{file}"), "");
        }
        for inner in ["inner", "data/inner"] {
            place.write(&format!("work/{inner}/Cargo.toml"), &manifest("inner"));
            place.write(&format!("work/{inner}/src/lib.rs"), "");
        }
        symlink("../far", place.work().join("far")).expect("a link");
        symlink("../../../far", place.work().join("data/again/far")).expect("a link");
        // This never ends. Cargo warns if it finds one among the files of the package, and we do not. So it is in another one.
        symlink("..", place.work().join("data/inner/up")).expect("a link");
        if has_git {
            for arguments in [&["init", "-q"][..], &["add", "."], &["add", "-f", "kept.log"]] {
                let git = Command::new("git").args(arguments).current_dir(place.work()).status();
                assert!(git.expect("git is installed").success(), "git {arguments:?}");
            }
        }
        thread::sleep(Duration::from_millis(60));
        let check = &["check"][..];
        same(&place, check, &[]).assert_says(&[": 2 compiled, 1 build scripts run, "]);
        same(&place, check, &[]).assert_says(NOTHING);
        for &(file, runs) in cases {
            thread::sleep(Duration::from_millis(20));
            place.write(&format!("work/{file}"), "another");
            thread::sleep(Duration::from_millis(60));
            let (ours, theirs) = (frc(&place, check, &[]), cargo(&place, check, &[]));
            let ran = |ran: &Ran| (ran.code, !ran.built().is_empty());
            assert_eq!(ran(&theirs), (Some(0), runs), "{name}: {file}: {}", theirs.all());
            assert_eq!(ran(&ours), (Some(0), runs), "{name}: {file}: {}", ours.all());
            same(&place, check, &[]).assert_says(NOTHING);
        }
    }
}

#[test]
fn a_file_that_says_the_same_is_no_change() {
    let place = Place::with("touched", LAYERS);
    assert_eq!(frc(&place, &["check"], &[]).code, Some(0));
    for file in ["src/main.rs", "low/src/lib.rs", "src/part.txt"] {
        let file = fs::File::options().append(true).open(place.work().join(file)).expect("a file");
        file.set_modified(SystemTime::now()).expect("a new time");
    }
    frc(&place, &["check"], &[]).assert_says(NOTHING);
}

#[test]
fn variables_flags_and_features_count() {
    let place = Place::with("variables", LAYERS);
    let check = &["check"][..];
    same(&place, check, &[]);
    let everything = ["any", "app", "derive", "low", "made"];
    for (arguments, more, built) in [
        (check, &[("LOW_LEVEL", "1")][..], &["app", "low"][..]),
        (check, &[("LOW_LEVEL", "1"), ("OTHER", "1")], &[]),
        (check, &[("LOW_LEVEL", "2")], &["app", "low"]),
        (check, &[], &["app", "low"]),
        (check, &[("MADE", "1")], &["app", "made"]),
        (check, &[], &["app", "made"]),
        (&["check", "--features", "more"], &[], &["app"]),
        (check, &[("RUSTFLAGS", "--cfg=flag")], &everything),
        (&["check", "--profile", "release"], &[], &everything),
    ] {
        let ours = same(&place, arguments, more);
        assert_eq!(ours.built(), built, "{arguments:?} {more:?}: {}", ours.all());
        same(&place, arguments, more).assert_says(NOTHING);
    }
}

#[test]
fn errors_are_those_of_rustc() {
    let place = Place::with("errors", LAYERS);
    place.write(
        "work/low/src/lib.rs",
        "pub fn low() -> u32 { let unused = 1; \"text\" }\npub fn more() -> u8 { 300 }\n",
    );
    for _ in 0..2 {
        // What failed is no result. It fails again in the same way.
        let ours = same(&place, &["check", "-p", "low"], &[]);
        assert_eq!(ours.code, Some(1));
        assert!(ours.messages.iter().any(|line| line.contains("could not compile `low` (lib)")), "{}", ours.all());
    }
    // With an error in a library the program is not built, but everything else can be.
    let ours = frc(&place, &["check", "--keep-going"], &[]);
    assert_eq!(ours.code, Some(1), "{}", ours.all());
    assert_eq!(ours.built(), ["any", "derive", "low", "made"]);
    place.write("work/low/src/lib.rs", "pub fn low() -> u32 { 1 }\n");
    let ours = frc(&place, &["check"], &[]);
    assert_eq!((ours.code, ours.built()), (Some(0), vec!["app".to_owned(), "low".to_owned()]), "{}", ours.all());
}

/// A library that a macro and a program need is built twice, and gives the same warning twice.
#[test]
fn a_warning_is_shown_once_and_counted_twice() {
    let manifest = |name: &str, more: &str| {
        format!("[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nedition = \"2024\"\n{more}")
    };
    let app = "[workspace]\n[dependencies]\nlow = { path = \"low\" }\nderive = { path = \"derive\" }\n";
    let derive = "[lib]\nproc-macro = true\n[dependencies]\nlow = { path = \"../low\" }\n";
    let place = Place::with(
        "twice",
        &[
            ("Cargo.toml", &manifest("app", app)),
            ("src/main.rs", "derive::make!();\nfn main() { low::low(); }\n"),
            ("low/Cargo.toml", &manifest("low", "")),
            ("low/src/lib.rs", "pub fn low() { let unused = 1; }\n"),
            ("derive/Cargo.toml", &manifest("derive", derive)),
            (
                "derive/src/lib.rs",
                "#[proc_macro]\npub fn make(_: proc_macro::TokenStream) -> proc_macro::TokenStream {\n    \
                 low::low();\n    Default::default()\n}\n",
            ),
        ],
    );
    for _ in 0..2 {
        let ran = same(&place, &["check"], &[]);
        let count = |text: &str| ran.messages.iter().filter(|line| line.contains(text)).count();
        assert_eq!((count("unused variable"), count("1 duplicate")), (1, 1), "{}", ran.all());
    }
}

#[test]
fn nothing_starts_after_an_error_unless_the_user_wants_it() {
    let place =
        Place::with("stops", &[("Cargo.toml", "[workspace]\nmembers = [\"a\", \"b\", \"c\"]\nresolver = \"3\"\n")]);
    for name in ["a", "b", "c"] {
        let manifest = format!("[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nedition = \"2024\"\n");
        place.write(&format!("work/{name}/Cargo.toml"), &manifest);
        place.write(&format!("work/{name}/src/lib.rs"), "pub fn wrong() -> u32 { \"text\" }\n");
    }
    for (arguments, count) in
        [(&["check", "--workspace", "-j1"][..], 1), (&["check", "--workspace", "-j1", "--keep-going"], 3)]
    {
        let ran = frc(&place, arguments, &[]);
        assert_eq!((ran.code, ran.built().len()), (Some(1), count), "{}", ran.all());
    }
}

#[test]
fn a_build_script_that_fails_is_for_cargo() {
    let place = Place::with("script", LAYERS);
    place.write("work/made/build.rs", "fn main() { panic!(\"no such thing\") }\n");
    let (ours, theirs) = (frc(&place, &["check"], &[]), cargo(&place, &["check"], &[]));
    assert_eq!((ours.code, theirs.code), (Some(101), Some(101)), "{}", ours.all());
    ours.assert_says(&["rung R0", "the build script of `made` failed"]);
    ours.assert_says(&["plan ", " + try ", " + cargo "]);
    let is_told = |ran: &Ran| ran.messages.iter().any(|line| line.contains("no such thing"));
    assert!(is_told(&ours) && is_told(&theirs), "{}", ours.all());
}

/// A script that changes what it has read never knows whether it is done. So it runs each time, as with Cargo.
#[test]
fn a_script_that_changes_its_own_input_runs_each_time() {
    let script = "fn main() {\n    println!(\"cargo::rerun-if-changed=notes\");\n    std::fs::write(\"notes\", \"b\").unwrap();\n}\n";
    let manifest = "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2024\"\n";
    let place =
        Place::with("restless", &[("Cargo.toml", manifest), ("src/lib.rs", ""), ("notes", "a"), ("build.rs", script)]);
    for program in [frc, cargo] {
        for _ in 0..3 {
            let ran = program(&place, &["check"], &[]);
            assert_eq!((ran.code, ran.built()), (Some(0), vec!["app".to_owned()]), "{}", ran.all());
        }
    }
}

#[test]
fn no_more_runs_at_a_time_than_the_user_allows() {
    let script = "fn main() {\n    let busy = concat!(env!(\"CARGO_MANIFEST_DIR\"), \"/../busy\");\n    \
        std::fs::File::create_new(busy).expect(\"nobody else runs\");\n    \
        std::thread::sleep(std::time::Duration::from_millis(100));\n    std::fs::remove_file(busy).unwrap();\n}\n";
    let place = Place::with(
        "alone",
        &[("Cargo.toml", "[workspace]\nmembers = [\"a\", \"b\", \"c\", \"d\"]\nresolver = \"3\"\n")],
    );
    for name in ["a", "b", "c", "d"] {
        let manifest = format!("[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nedition = \"2024\"\n");
        place.write(&format!("work/{name}/Cargo.toml"), &manifest);
        place.write(&format!("work/{name}/src/lib.rs"), "");
        place.write(&format!("work/{name}/build.rs"), script);
    }
    let ran = frc(&place, &["check", "--workspace", "-j1"], &[]);
    assert_eq!(ran.code, Some(0), "{}", ran.all());
    ran.assert_says(&["rung R1", ": 8 compiled, 4 build scripts run, 0 up to date"]);
}

/// What the command line for a crate says about the threads of rustc's front end.
#[track_caller]
fn threads_of<'r>(name: &str, ran: &'r Ran) -> Vec<&'r str> {
    let name = format!("--crate-name {name} ");
    let is_it = |line: &&String| line.starts_with("     Running `") && line.contains(&name);
    let line = ran.messages.iter().find(is_it).map(String::as_str).unwrap_or_default();
    assert!(!line.is_empty(), "nobody builds it: {}", ran.all());
    line.split(['`', ' ', '\'']).filter_map(|word| word.split_once("threads=")).map(|(_, number)| number).collect()
}

#[test]
fn a_unit_that_runs_alone_gets_more_threads() {
    let place = Place::with("threads", LAYERS);
    let ran = frc(&place, &["check", "-v", "-j8"], &[]);
    // Two libraries and two build scripts start together. The program needs all of them, so it is alone at the end.
    for (name, expected) in [("build_script_build", vec![]), ("low", vec![]), ("derive", vec![]), ("app", vec!["8"])] {
        assert_eq!((ran.code, threads_of(name, &ran)), (Some(0), expected), "{name}: {}", ran.all());
    }
    // That is no reason to build anything again.
    for jobs in ["-j1", "-j5"] {
        frc(&place, &["check", "-v", jobs], &[]).assert_says(NOTHING);
    }
    for (text, jobs, flags, expected) in [
        ("fn main() { println!(\"1\"); }\n", "-j2", "", &[][..]),
        ("fn main() { println!(\"2\"); }\n", "-j8", "-Zthreads=3", &["3"]),
        ("fn main() { println!(\"3\"); }\n", "-j8", "-Z threads=3", &["3"]),
        ("fn main() { println!(\"4\"); }\n", "-j4", "", &["4"]),
    ] {
        place.write("work/src/main.rs", text);
        let ran = frc(&place, &["check", "-v", jobs], &[("RUSTFLAGS", flags)]);
        assert_eq!((ran.code, threads_of("app", &ran)), (Some(0), expected.to_vec()), "{jobs} {flags}: {}", ran.all());
    }
}

#[test]
fn a_workspace_with_everything_is_the_same() {
    let place = Place::with_workspace("everything");
    for arguments in [&["check", "--workspace"][..], &["check", "-p", "my-app", "--all-features", "--release"]] {
        same(&place, arguments, &[]);
        same(&place, arguments, &[]).assert_says(NOTHING);
    }
}

#[test]
fn two_at_the_same_time_wait_for_each_other() {
    let place = Place::with("together", LAYERS);
    let results: Vec<Ran> = std::thread::scope(|scope| {
        let threads: Vec<_> = (0..3).map(|_| scope.spawn(|| frc(&place, &["check"], &[]))).collect();
        threads.into_iter().map(|thread| thread.join().expect("it ran")).collect()
    });
    for ran in &results {
        assert_eq!(ran.code, Some(0), "{}", ran.all());
    }
    let worked = results.iter().filter(|ran| !ran.built().is_empty());
    assert_eq!(worked.count(), 1, "the others find everything there");
}
