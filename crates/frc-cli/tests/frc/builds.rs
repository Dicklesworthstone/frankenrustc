//! Builds on rung R1: the machine code and the linker are those of frc. This needs Igor, so nobody runs these tests without
//! being asked: `FRC_IGOR=/path/of/frc-igor cargo test -p frc-cli -- --ignored`.

use crate::both::{Ran, cargo, frc, run};
use crate::checks::{LAYERS, NOTHING, same};
use crate::place::Place;
use std::collections::BTreeSet;
use std::os::unix::fs::PermissionsExt as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::time::{Duration, Instant, SystemTime};
use std::{env, fs, thread};

const PLATFORM: &str = "x86_64-unknown-linux-gnu";

pub fn with_igor(mut place: Place) -> Place {
    place.environment.insert("FRC_IGOR".into(), env::var("FRC_IGOR").expect("the path of `frc-igor`"));
    place
}

/// Files in a folder for results, and in the one for examples. Cargo also writes lists of sources. frc does not do this yet.
fn published(folder: &Path) -> BTreeSet<PathBuf> {
    let mut found = BTreeSet::new();
    for inside in ["", "examples"] {
        for entry in fs::read_dir(folder.join(inside)).into_iter().flatten().flatten() {
            let (path, name) = (entry.path(), PathBuf::from(entry.file_name()));
            if path.is_file() && !entry.file_name().as_encoded_bytes().starts_with(b".") {
                found.insert(Path::new(inside).join(name));
            }
        }
    }
    found.retain(|path| path.extension().is_none_or(|extension| extension != "d"));
    found
}

fn start(program: &Path) -> Output {
    Command::new(program).output().unwrap_or_else(|error| panic!("{}: {error}", program.display())) // ubs:ignore - a program of the test
}

/// The program of `LAYERS`.
fn app(place: &Place) -> PathBuf {
    place.work().join("target/debug/app")
}

/// What it prints.
#[track_caller]
fn says(place: &Place) -> String {
    let output = start(&app(place));
    assert!(output.status.success(), "{output:?}");
    String::from_utf8(output.stdout).expect("UTF-8").trim_end().to_owned()
}

#[track_caller]
fn good(ran: Ran) -> Ran {
    assert_eq!(ran.code, Some(0), "{}", ran.all());
    ran
}

#[test]
#[ignore = "needs Igor, named by FRC_IGOR"]
fn all_programs_are_there_and_do_the_same() {
    let place = with_igor(Place::with_workspace("programs"));
    for (arguments, folder) in [
        (&["build", "--workspace", "--all-targets"][..], "debug".to_owned()),
        (&["build", "-p", "my-app", "--all-features", "--target", PLATFORM], format!("{PLATFORM}/debug")),
    ] {
        let first = same(&place, arguments, &[]);
        first.assert_says(&[" functions by frc, 0 by LLVM"]);
        first.assert_says(&[" linked by frc"]);
        // The workspace wants optimized macros and has a library with the interface of Rust's shared ones. Nothing else is left.
        for line in &first.summary {
            let is_left = line.contains("by LLVM in ") || line.starts_with("linked by ");
            let is_known = line.ends_with(": a shared library") || line.ends_with(": optimization");
            assert!(!is_left || is_known, "{line}");
        }
        let (ours, theirs) = (place.work().join("target").join(&folder), place.folder.join("of-cargo").join(&folder));
        assert_eq!(published(&ours), published(&theirs));
        same(&place, arguments, &[]).assert_says(NOTHING);
        let mut programs = 0;
        for path in published(&theirs) {
            let mode = |folder: &Path| fs::metadata(folder.join(&path)).expect("a file").permissions().mode();
            assert_eq!(mode(&ours), mode(&theirs), "{}", path.display());
            if mode(&theirs) & 0o111 != 0 && path.extension().is_none() {
                assert_eq!(start(&ours.join(&path)), start(&theirs.join(&path)), "{}", path.display());
                programs += 1;
            }
        }
        assert!(programs >= 4, "{programs} programs");
    }
}

#[test]
#[ignore = "needs Igor, named by FRC_IGOR"]
fn errors_are_those_of_rustc() {
    let place = with_igor(Place::with("wrong", LAYERS));
    good(same(&place, &["build"], &[]));
    let before = says(&place);
    for (file, text) in [
        ("src/part.rs", "pub const PART: u32 = \"text\";\n"),
        ("src/part.rs", "#![deny(unused_variables)]\npub const PART: &str = { let x = 1; \"\" };\n"),
        ("src/part.rs", "pub const PART: &str = [\"\"][1];\n"),
        ("low/src/lib.rs", "pub fn low() -> Vec<u32> { let a = vec![1]; drop(a); a }\n"),
    ] {
        let old = fs::read_to_string(place.work().join(file)).expect("a file");
        place.write(&format!("work/{file}"), text);
        let ran = same(&place, &["build"], &[]);
        assert_eq!(ran.code, Some(1), "{text}: {}", ran.all());
        assert_eq!(says(&place), before, "the last good program is still there");
        place.write(&format!("work/{file}"), &old);
    }
    good(same(&place, &["build"], &[]));
}

#[test]
#[ignore = "needs Igor, named by FRC_IGOR"]
fn a_program_that_somebody_changed_is_written_again() {
    let place = with_igor(Place::with("changed", LAYERS));
    good(frc(&place, &["build"], &[]));
    let app = app(&place);
    let right = fs::read(&app).expect("the program");
    for what in ["removed", "cut off", "stripped", "replaced", "without its folder"] {
        match what {
            "removed" => fs::remove_file(&app).expect("it is there"),
            "cut off" => fs::write(&app, &right[..right.len() / 2]).expect("it is there"),
            "stripped" => {
                let status = Command::new("strip").arg(&app).status(); // ubs:ignore - a program of the system
                assert!(status.expect("the program `strip`").success());
            }
            "replaced" => {
                fs::remove_file(&app).expect("it is there");
                fs::copy("/bin/true", &app).expect("another program");
            }
            _ => {
                let folder = app.parent().expect("a folder");
                fs::rename(folder, folder.with_extension("old")).expect("it is there");
            }
        }
        assert!(fs::read(&app).ok().as_ref() != Some(&right), "{what}: nothing was changed");
        let ran = good(frc(&place, &["build"], &[]));
        assert!(fs::read(&app).expect("the program") == right, "{what}: {}", ran.all());
        good(frc(&place, &["build"], &[])).assert_says(NOTHING);
    }
}

/// Another Igor can make other machine code, and another frc links in another way.
#[test]
#[ignore = "needs Igor, named by FRC_IGOR"]
fn what_our_own_programs_made_is_made_again_by_new_ones() {
    let mut place = with_igor(Place::with("renewed", LAYERS));
    let (igor, real) = (place.folder.join("igor"), place.environment["FRC_IGOR"].clone());
    place.environment.insert("FRC_IGOR".into(), igor.display().to_string());
    let own = place.folder.join("frc");
    fs::copy(env!("CARGO_BIN_EXE_frc"), &own).expect("a copy");
    let build = || good(run(&place, &own, &place.work(), &["build"], &[]));
    for (version, count) in [("one", ": 7 compiled, 2 build scripts run, 0 up to date"), ("two", ": 7 compiled, ")] {
        let text = format!(
            "#!/bin/sh\n[ \"$1\" = -vV ] && {{ '{real}' -vV | sed 's/^igor: .*/igor: {version}/'; exit; }}\n\
             exec '{real}' \"$@\"\n"
        );
        fs::write(&igor, text).expect("a file");
        fs::set_permissions(&igor, fs::Permissions::from_mode(0o755)).expect("a file");
        build().assert_says(&[count]);
        build().assert_says(NOTHING);
    }
    // A new file, because the system may still use the old one for a moment.
    let longer = [&fs::read(&own).expect("the copy")[..], b"new"].concat();
    fs::remove_file(&own).expect("the copy");
    fs::write(&own, longer).expect("a longer one");
    fs::set_permissions(&own, fs::Permissions::from_mode(0o755)).expect("a file");
    // A program that another test has just started may have the open file until it really runs. Nobody can start it then.
    thread::sleep(Duration::from_millis(100));
    // Two programs of scripts, the macro, and the program itself. The scripts say and make the same as before.
    build().assert_says(&[": 4 compiled, 2 build scripts run, 3 up to date"]);
    build().assert_says(NOTHING);
    assert_eq!(says(&place), "text");
}

#[test]
#[ignore = "needs Igor, named by FRC_IGOR"]
fn a_build_can_be_killed_at_any_moment() {
    const ROUNDS: u32 = 10;
    let place = with_igor(Place::with("killed", LAYERS));
    good(frc(&place, &["build"], &[]));
    let change = |n: u32| {
        place.write("work/src/part.txt", &format!("version {n}"));
        place.write("work/low/src/lib.rs", &format!("pub fn low() -> u32 {{ {n} }}\n"));
        place.write("work/made/input/a", &"x".repeat(n as usize + 1));
    };
    change(100);
    let start = Instant::now();
    good(frc(&place, &["build"], &[]));
    let mut whole = start.elapsed();
    let mut last = says(&place);
    assert_eq!(last, "version 100");

    let (mut n, mut killed) = (100, 0);
    while killed < ROUNDS {
        n += 1;
        assert!(n < 150, "only {killed} builds were killed before they were done");
        change(n);
        let mut command = Command::new(env!("CARGO_BIN_EXE_frc")); // ubs:ignore - the program of this package
        command.arg("build").current_dir(place.work()).env_clear().envs(&place.environment);
        command.env("CARGO", crate::place::tools().0).stdout(Stdio::null()).stderr(Stdio::null());
        let mut build = command.spawn().expect("frc");
        // Each round has a part of the time of its own, and a moment in it that nobody has chosen.
        let chance = SystemTime::now().duration_since(SystemTime::UNIX_EPOCH).expect("a time").subsec_nanos() % 1000;
        let moment = whole / ROUNDS * killed + whole / ROUNDS * chance / 1000;
        thread::sleep(moment);
        if build.try_wait().expect("a child").is_none() {
            killed += 1;
        } else {
            // It was too late. The machine has less to do than before.
            whole = moment;
        }
        build.kill().expect("our own child");
        build.wait().expect("a child");
        let now = says(&place);
        assert!(now == last || now == format!("version {n}"), "{now:?} instead of {last:?}, killed after {moment:?}");
        last = now;
    }

    good(frc(&place, &["build"], &[]));
    assert_eq!(says(&place), format!("version {n}"));
    // What was left by all of this changes nothing: a build from the start gives the same bytes.
    let program = fs::read(app(&place)).expect("the program");
    fs::rename(place.work().join("target"), place.folder.join("killed-target")).expect("a folder");
    good(frc(&place, &["build"], &[]));
    assert!(fs::read(app(&place)).expect("the program") == program, "a build from the start gives other bytes");
}

/// A package whose program says something, with a library that can be built in another way.
fn small(name: &str, more: &str, main: &str) -> Place {
    let manifest = format!(
        "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2024\"\n[workspace]\n\
         [dependencies]\nlow = {{ path = \"low\" }}\n{more}"
    );
    with_igor(Place::with(
        name,
        &[
            ("Cargo.toml", &manifest),
            ("src/main.rs", main),
            ("low/Cargo.toml", "[package]\nname = \"low\"\nversion = \"0.1.0\"\nedition = \"2024\"\n"),
            ("low/src/lib.rs", "pub fn low() -> u32 { std::hint::black_box(4) }\n"),
        ],
    ))
}

const PLAIN: &str = "fn main() { println!(\"{}\", low::low()); }\n";

#[test]
#[ignore = "needs Igor, named by FRC_IGOR"]
fn what_others_do_is_in_the_summary() {
    // One function for LLVM: our assembler does not know directives yet.
    let bytes = "fn main() {\n    let mut n = low::low();\n    \
        unsafe { std::arch::asm!(\"2:\", \"dec {0:e}\", \".byte 0x90\", \"jnz 2b\", inout(reg) n) };\n    \
        println!(\"{n}\");\n}\n";
    let place = small("directives", "", bytes);
    let ran = good(same(&place, &["build"], &[]));
    ran.assert_says(&["functions by frc, 1 by LLVM"]);
    ran.assert_says(&["1 by LLVM in `app`: inline assembly: the directive `.byte`"]);
    assert_eq!(says(&place), "0");

    // A whole crate for LLVM.
    let place = small("optimized", "[profile.dev.package.low]\nopt-level = 3\n", PLAIN);
    let ran = good(same(&place, &["build"], &[]));
    ran.assert_says(&["all code by LLVM in `low`: ", "optimiz"]);
    assert_eq!(says(&place), "4");

    // Another linker, because ours does not know an argument, and because the user wants another one.
    let place = small("linkers-argument", "", PLAIN);
    place.write("work/build.rs", "fn main() { println!(\"cargo::rustc-link-arg=-Wl,--defsym=somewhere=0x1000\"); }\n");
    let ran = good(same(&place, &["build"], &[]));
    ran.assert_says(&["linked by /", "`app`: ", "defsym"]);
    ran.assert_says(&["1 linked by frc"]);
    assert_eq!(says(&place), "4");
    let place = small("linkers-name", "", PLAIN);
    place.write("work/.cargo/config.toml", &format!("[target.{PLATFORM}]\nlinker = \"gcc\"\n"));
    let ran = good(same(&place, &["build"], &[]));
    ran.assert_says(&["linked by another linker: `app`: ", "`gcc`"]);
    assert_eq!(says(&place), "4");
}

/// After an edit, `rustc` uses again what it knows about the rest of the crate, and Igor its own object files. None of LLVM's
/// is used again, for `rustc` would not notice that Reflex now leaves other functions to it.
#[test]
#[ignore = "needs Igor, named by FRC_IGOR"]
fn after_an_edit_everything_is_as_if_built_from_the_start() {
    let main = |ours: u32, by_llvm: u32, more: &str| {
        format!(
            "fn by_llvm(mut n: u32) -> u32 {{\n    \
             unsafe {{ std::arch::asm!(\".byte 0x90\", \"add {{0:e}}, {by_llvm}\", inout(reg) n) }};\n    n\n}}\n\
             fn warned() {{\n    let unused = 1;\n}}\n\
             fn main() {{\n    warned();\n    println!(\"{{}} {{}}\", by_llvm(low::low()), {ours});\n    {more}\n}}\n"
        )
    };
    let place = small("edited", "", &main(1, 1, ""));
    let mut programs = Vec::new();
    for (ours, by_llvm, more, expected) in [
        (1, 1, "", "5 1"),
        (2, 1, "", "5 2"),
        (2, 3, "", "7 2"),
        (2, 3, "println!(\"{:?}\", vec![by_llvm(1); 2]);", "7 2\n[4, 4]"),
        (1, 1, "", "5 1"),
    ] {
        place.write("work/src/main.rs", &main(ours, by_llvm, more));
        // The warning is the same as Cargo's, also if `rustc` only remembers it.
        let ran = good(same(&place, &["build"], &[]));
        assert!(ran.all().contains("unused variable: `unused`"), "{}", ran.all());
        ran.assert_says(&["1 by LLVM in `app`: inline assembly: the directive `.byte`"]);
        assert_eq!(says(&place), expected);
        programs.push(fs::read(app(&place)).expect("the program"));
    }
    assert!(programs.first() == programs.last(), "the same source gives other bytes after some edits");

    let (mut files, mut folders) = (Vec::new(), vec![place.work().join("target/frc/debug/incremental")]);
    while let Some(folder) = folders.pop() {
        for entry in fs::read_dir(&folder).expect("a folder of what rustc knows").flatten() {
            let is_folder = entry.path().is_dir();
            if is_folder { folders.push(entry.path()) } else { files.push(entry.file_name()) }
        }
    }
    assert!(files.iter().any(|name| name == "query-cache.bin"), "rustc keeps nothing: {files:?}");
    let mut objects = files.iter().map(|name| name.as_encoded_bytes()).filter(|name| name.ends_with(b".o")).peekable();
    assert!(objects.peek().is_some() && objects.all(|name| name.starts_with(b"frc-")), "{files:?}");
}

#[test]
#[ignore = "needs Igor, named by FRC_IGOR"]
fn if_our_part_fails_cargo_builds_everything() {
    let mut place = small("fails", "[profile.small]\ninherits = \"dev\"\nopt-level = \"s\"\n", PLAIN);
    let real = place.environment["FRC_IGOR"].clone();
    good(frc(&place, &["build", "--profile", "small"], &[]))
        .assert_says(&["rung R0, Cargo builds everything: ", "`small`"]);

    let stand_in = |place: &mut Place, text: &str| {
        place.write("igor", &format!("#!/bin/sh\n{}\n", text.replace("IGOR", &real)));
        let path = place.folder.join("igor");
        fs::set_permissions(&path, fs::Permissions::from_mode(0o755)).expect("a file");
        place.environment.insert("FRC_IGOR".into(), path.display().to_string());
    };
    for (igor, why) in [
        ("IGOR \"$@\" | sed 's/^rustc [^ ]*/rustc 1.0.0/'", "is made for `rustc 1.0.0"),
        ("[ \"$1\" = -vV ] && exec IGOR -vV; kill -6 $$", "ended with signal 6"),
        ("[ \"$1\" = -vV ] && exec IGOR -vV; exit 101", "ended with exit code 101"),
        // An error and then a crash: what was said before it is no verdict.
        (
            "[ \"$1\" = -vV ] && exec IGOR -vV\n\
             echo '{\"message\":\"wrong\",\"level\":\"error\",\"rendered\":\"error: wrong\"}' >&2; exit 101",
            "ended with exit code 101",
        ),
        ("[ \"$1\" = -vV ] && exec IGOR -vV; exit 0", "No such file"),
        ("exit 1", "does not work"),
        ("IGOR \"$@\" | grep -v '^igor: '", "says nothing about itself"),
    ] {
        stand_in(&mut place, igor);
        let ran = good(frc(&place, &["build"], &[]));
        ran.assert_says(&["rung R0, Cargo builds everything: ", why]);
        ran.assert_says(&["plan ", " + cargo ", " = "]);
        assert_eq!(says(&place), "4");
    }
}

/// The linker and macros run code of ours. If they fail, Cargo finds out whether the program is wrong.
#[test]
#[ignore = "needs Igor, named by FRC_IGOR"]
fn what_may_be_our_fault_is_for_cargo() {
    let nowhere = "unsafe extern \"C\" { fn nowhere(); }\nfn main() { low::low(); unsafe { nowhere() } }\n";
    let panics = "#[proc_macro]\npub fn make(_: proc_macro::TokenStream) -> proc_macro::TokenStream { panic!(\"on purpose\") }\n";
    for (name, file, text, why, told) in [
        ("nowhere", "src/main.rs", nowhere, "`app`: linking with `cc` failed", "nowhere"),
        ("panics", "derive/src/lib.rs", panics, "`app`: proc macro panicked", "on purpose"),
    ] {
        let place = with_igor(Place::with(name, LAYERS));
        place.write("work/src/main.rs", "derive::make!();\nfn main() {}\n");
        place.write(&format!("work/{file}"), text);
        let (ours, theirs) = (frc(&place, &["build"], &[]), cargo(&place, &["build"], &[]));
        assert_eq!((ours.code, theirs.code), (Some(101), Some(101)), "{}", ours.all());
        ours.assert_says(&["rung R0, Cargo builds everything: ", why]);
        for ran in [&ours, &theirs] {
            assert!(ran.messages.iter().any(|line| line.contains(told)), "{told}: {}", ran.all());
        }
    }
}

#[test]
#[ignore = "needs Igor, named by FRC_IGOR"]
fn the_times_add_up() {
    let place = with_igor(Place::with("times", LAYERS));
    let start = Instant::now();
    let ran = good(frc(&place, &["build"], &[]));
    let whole = start.elapsed();
    let line = ran.summary.last().expect("a line with times");
    let (parts, total) = line.split_once(" = ").expect("a sum");
    let seconds = |text: &str| -> f64 { text.trim_end_matches('s').parse().expect("seconds") };
    let sum: f64 = parts.split(" + ").map(|part| seconds(part.rsplit(' ').next().expect("a time"))).sum();
    assert!((sum - seconds(total)).abs() < 0.02, "{line}");
    let missing = whole.saturating_sub(Duration::from_secs_f64(seconds(total)));
    assert!(missing < whole / 20, "{missing:?} of {whole:?} are not in `{line}`");
}
