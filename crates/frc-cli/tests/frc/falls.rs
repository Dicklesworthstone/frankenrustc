//! What frc cannot do is done by Cargo. The user reads why, and gets what Cargo gives.

use crate::both::{cargo, frc, named, run};
use crate::place::Place;

const PROGRAM: &[(&str, &str)] = &[
    (
        "Cargo.toml",
        "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\
         [features]\nwrong = []\n",
    ),
    (
        "src/main.rs",
        "fn main() {\n    #[cfg(feature = \"wrong\")]\n    let _: u32 = \"text\";\n\
         \n    println!(\"{:?}\", std::env::args().skip(1).collect::<Vec<_>>());\n    std::process::exit(7);\n}\n",
    ),
];

#[test]
fn cargo_gets_the_same_arguments_and_its_exit_code_counts() {
    let place = Place::with("falls", PROGRAM);
    for (arguments, code, why) in [
        (&["build", "--release"][..], 0, "`release` is optimized"),
        (&["build", "--release", "--features", "wrong"], 101, "`release` is optimized"),
        (&["build", "--message-format", "short"], 0, "`--message-format short`"),
        (&["build", "--config", "profile.dev.debug=0"], 0, "`--config`"),
        (&["build", "--no-such-option"], 1, "`--no-such-option`"),
        (&["run", "--", "a b", "c"], 7, "there is no `frc-igor`"),
        (&["run", "--release", "--", "a b", "c"], 7, "`release` is optimized"),
        (&["test", "--no-run"], 0, "there is no `frc-igor`"),
        (&["bench", "--no-run"], 0, "`bench`"),
        (&["check", "--all-targets"], 0, "`--all-targets`"),
        (&["no-such-command"], 101, "`no-such-command`"),
    ] {
        let (ours, theirs) = (frc(&place, arguments, &[]), cargo(&place, arguments, &[]));
        assert_eq!((ours.code, theirs.code), (Some(code), Some(code)), "{arguments:?}: {}", ours.all());
        assert_eq!(ours.output, theirs.output, "{arguments:?}");
        ours.assert_says(&["rung R0, Cargo builds everything", why]);
        ours.assert_says(&["plan ", " + cargo ", " = "]);
        assert!(!ours.messages.is_empty(), "Cargo said nothing: {}", ours.all());
    }
    assert!(place.work().join("target/release/app").exists());
}

#[test]
fn a_wrong_manifest_is_refused_with_the_words_of_cargo() {
    let place = Place::with("refused", PROGRAM);
    place.change("work/Cargo.toml", "edition = \"2024\"", "edition = \"1999\"");
    let (ours, theirs) = (frc(&place, &["check"], &[]), cargo(&place, &["check"], &[]));
    assert_eq!((ours.code, theirs.code), (Some(2), Some(101)), "{}", ours.all());
    assert_eq!(ours.messages, theirs.messages);
    // As a command of Cargo it ends as Cargo does.
    let ours = run(&place, &named(&place, "cargo-frc"), &place.work(), &["frc", "check"], &[]);
    assert_eq!((ours.code, &ours.messages), (Some(101), &theirs.messages));
}

#[test]
fn without_cargo_nothing_can_be_built() {
    let place = Place::with("without", PROGRAM);
    let ours = frc(&place, &["build", "--release"], &[("CARGO", "/nowhere/cargo")]);
    assert_eq!(ours.code, Some(3), "{}", ours.all());
    assert!(ours.messages.iter().any(|line| line.contains("`/nowhere/cargo` does not run")), "{}", ours.all());
}

/// Whoever ends frc ends the build. A Cargo or rustc that goes on alone would change files and keep others from them.
#[test]
#[cfg(target_os = "linux")]
fn what_it_has_started_ends_with_it() {
    use std::os::unix::fs::{PermissionsExt as _, symlink};
    use std::process::{Command, Stdio};
    use std::time::{Duration, Instant};
    use std::{fs, thread};

    let wait_for = |what: &str, is_so: &dyn Fn() -> bool| {
        let start = Instant::now();
        while !is_so() {
            assert!(start.elapsed() < Duration::from_secs(20), "{what}");
            thread::sleep(Duration::from_millis(5));
        }
    };
    let (_, rustc) = crate::place::tools();
    for (name, program, arguments) in [
        ("ends-rustup", "bin/rustc", &["check"][..]),
        ("ends-question", "toolchain/bin/cargo", &["check"]),
        ("ends-rustc", "toolchain/bin/rustc", &["check"]),
        ("ends-cargo", "own-cargo", &["check", "--all-targets"]),
    ] {
        let mut place = Place::with(name, PROGRAM);
        let (folder, real) = (place.folder.display().to_string(), rustc.display().to_string());
        // A toolchain of its own: everything in it is the real one, except for the program that never comes to an end.
        place.write(
            "bin/rustc",
            &format!("#!/bin/sh\n[ \"$1\" = --print ] && exec echo {folder}/toolchain\nexec {real} \"$@\"\n"),
        );
        place.write("toolchain/bin/rustc", &format!("#!/bin/sh\nexec {real} \"$@\"\n"));
        let cargo = crate::place::tools().0;
        symlink(&cargo, place.folder.join("toolchain/bin/cargo")).expect("a link");
        let sleeps = format!("echo $$ > {folder}/number.new; mv {folder}/number.new {folder}/number; exec sleep 60\n");
        let text = match program {
            // It answers questions, and then it compiles for ever.
            "toolchain/bin/rustc" => {
                format!("#!/bin/sh\ncase \"$*\" in *--emit*) ;; *) exec {real} \"$@\";; esac\n{sleeps}")
            }
            _ => format!("#!/bin/sh\n{sleeps}"),
        };
        let path = place.folder.join(program);
        if path.is_symlink() {
            fs::remove_file(&path).expect("the link");
        }
        place.write(program, &text);
        for script in ["bin/rustc", "toolchain/bin/rustc", program] {
            fs::set_permissions(place.folder.join(script), fs::Permissions::from_mode(0o755)).expect("a file");
        }
        let paths = format!("{folder}/bin:{}", place.environment["PATH"]);
        place.environment.insert("PATH".into(), paths);

        let mut command = Command::new(env!("CARGO_BIN_EXE_frc")); // ubs:ignore - the program of this package
        command.args(arguments).current_dir(place.work()).env_clear().envs(&place.environment);
        command.env("CARGO", place.folder.join("own-cargo")).stdout(Stdio::null()).stderr(Stdio::null());
        let mut build = command.spawn().expect("frc");
        let number = place.folder.join("number");
        wait_for(&format!("nobody has started {program}"), &|| number.exists());
        let started = fs::read_to_string(&number).expect("a file").trim().to_owned();
        build.kill().expect("our own child");
        build.wait().expect("a child");
        // What is left of it until its new parent looks has no command line.
        let is_gone = || fs::read(format!("/proc/{started}/cmdline")).map_or(true, |line| line.is_empty());
        wait_for(&format!("{program} goes on alone"), &is_gone);
    }
}

#[test]
fn it_says_what_it_is() {
    let place = Place::with("says", &[]);
    for arguments in [&[][..], &["--help"], &["-h"], &["help"]] {
        let ours = run(&place, &named(&place, "frc"), &place.folder, arguments, &[]);
        assert_eq!(ours.code, Some(0));
        assert!(ours.output.contains("Usage: frc build"), "{}", ours.all());
    }
    let ours = run(&place, &named(&place, "cargo-frc"), &place.folder, &["frc", "--version"], &[]);
    assert_eq!((ours.code, ours.output.trim_end()), (Some(0), concat!("frc ", env!("CARGO_PKG_VERSION"))));
}
