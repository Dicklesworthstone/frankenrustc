//! The store: what one project has compiled of the packages from a registry, others use, and nobody gets anything wrong by it.

use crate::both::{self, Ran, run};
use crate::builds::with_igor;
use crate::place::{Place, tools};
use std::fs::{self, File};
use std::os::unix::fs::MetadataExt as _;
use std::path::{Path, PathBuf};
use std::time::{Duration, SystemTime};
use std::{env, thread};
#[cfg(target_os = "linux")]
use std::{
    io::{BufRead as _, BufReader},
    process::{Command, Stdio},
    time::Instant,
};

/// Where Cargo has its downloads. The names in it are like those of a registry.
const REGISTRY: &str = "home/cargo/registry/src/here";

/// Three packages from a registry, and two projects that need them. The build script of `scripted` reads a variable and a
/// file without saying so, `plain` reads a variable and a file that rustc knows of, and `maker` is a macro. The projects see
/// at compile time whether everything is as `EXPECTED` says, which are the lengths of all of these.
const FILES: &[(&str, &str)] = &[
    (
        ".cargo/config.toml",
        "[source.crates-io]\nreplace-with = \"here\"\n[source.here]\ndirectory = \"home/cargo/registry/src/here\"\n",
    ),
    ("home/note", "1"),
    ("home/silent", "1"),
    (
        "home/cargo/registry/src/here/maker/Cargo.toml",
        "[package]\nname = \"maker\"\nversion = \"1.0.0\"\nedition = \"2021\"\n[lib]\nproc-macro = true\n",
    ),
    (
        "home/cargo/registry/src/here/maker/src/lib.rs",
        "use proc_macro::TokenStream;\n\
         #[proc_macro] pub fn one(_: TokenStream) -> TokenStream { \"1\".parse().unwrap() }\n\
         /// Whether the build script of a package has made the file `more`.\n\
         #[proc_macro] pub fn has_more(_: TokenStream) -> TokenStream {\n\
         \x20   let out = std::env::var(\"OUT_DIR\").unwrap();\n\
         \x20   std::path::Path::new(&out).join(\"more\").exists().to_string().parse().unwrap()\n\
         }\n",
    ),
    (
        "home/cargo/registry/src/here/plain/Cargo.toml",
        "[package]\nname = \"plain\"\nversion = \"1.0.0\"\nedition = \"2021\"\n[dependencies]\nmaker = \"1\"\n",
    ),
    (
        "home/cargo/registry/src/here/plain/src/lib.rs",
        "pub const ONE: usize = maker::one!();\n\
         pub const CHOICE: usize = match option_env!(\"CHOICE\") { Some(text) => text.len(), None => 0 };\n\
         pub const NOTE: usize = include_str!(concat!(env!(\"HOME\"), \"/note\")).len();\n\
         pub fn unused() { let unused = 1; }\n",
    ),
    (
        "home/cargo/registry/src/here/scripted/Cargo.toml",
        "[package]\nname = \"scripted\"\nversion = \"1.0.0\"\nedition = \"2021\"\n[dependencies]\nplain = \"1\"\n",
    ),
    (
        "home/cargo/registry/src/here/scripted/build.rs",
        r#"
        use std::{env, fs, process::Command, thread, time::Duration};
        fn main() {
            let out = env::var("OUT_DIR").unwrap();
            let wanted = env::var("WANTED").unwrap_or_default();
            let silent = fs::read_to_string(env::var("HOME").unwrap() + "/silent").unwrap();
            if let Some(seconds) = env::args().nth(1) {
                let (home, mut left) = (env::var("HOME").unwrap(), seconds.parse::<u32>().unwrap() * 100);
                while left > 0 && fs::metadata(format!("{home}/end")).is_err() {
                    thread::sleep(Duration::from_millis(10));
                    left -= 1;
                }
                fs::write(out + "/made.rs", "pub const WANTED: usize = 99; pub const SILENT: usize = 99;").unwrap();
                fs::write(home + "/ended", "").unwrap();
                return;
            }
            if let Ok(seconds) = env::var("SLOW") {
                // It leaves itself behind, and that spoils everything after a while.
                Command::new(env::current_exe().unwrap()).arg(&seconds).spawn().unwrap(); // ubs:ignore - this program
                fs::write(env::var("HOME").unwrap() + "/started", seconds).unwrap();
                thread::sleep(Duration::from_secs(100));
            }
            if env::var("OUTSIDE").is_ok() {
                println!("cargo::rustc-link-search=native=/opt/libraries");
            }
            let text = format!("// {out}\npub const WANTED: usize = {}; pub const SILENT: usize = {};", wanted.len(), silent.len());
            fs::write(out + "/made.rs", text).unwrap();
            println!("cargo::rerun-if-changed=build.rs");
            println!("cargo::rustc-cfg=ran");
            println!("cargo::rustc-check-cfg=cfg(ran)");
        }
        "#,
    ),
    (
        "home/cargo/registry/src/here/scripted/src/lib.rs",
        "#[cfg(ran)] include!(concat!(env!(\"OUT_DIR\"), \"/made.rs\"));\npub const ONE: usize = plain::ONE;\n",
    ),
    ("home/cargo/registry/src/here/maker/.cargo-checksum.json", r#"{"files":{}}"#),
    ("home/cargo/registry/src/here/plain/.cargo-checksum.json", r#"{"files":{}}"#),
    ("home/cargo/registry/src/here/scripted/.cargo-checksum.json", r#"{"files":{}}"#),
];

/// A project that uses all of it.
const PROJECT: &[(&str, &str)] = &[
    (
        "Cargo.toml",
        "[package]\nname = \"NAME\"\nversion = \"0.1.0\"\nedition = \"2024\"\n[workspace]\n\
         [dependencies]\nplain = \"1\"\nscripted = \"1\"\n",
    ),
    (
        "src/main.rs",
        "const fn as_expected(text: &[u8]) -> bool {\n\
         \x20   text[0] - b'0' == scripted::WANTED as u8 && text[1] - b'0' == scripted::SILENT as u8\n\
         \x20       && text[2] - b'0' == plain::CHOICE as u8 && text[3] - b'0' == plain::NOTE as u8\n\
         }\n\
         const _: () = assert!(as_expected(env!(\"EXPECTED\").as_bytes()));\n\
         fn main() { println!(\"{} {} {}\", scripted::ONE, scripted::WANTED, plain::CHOICE); }\n",
    ),
];

/// What the projects expect if nobody sets anything: no `WANTED`, a `silent` and no `CHOICE`, and a `note`.
const USUAL: (&str, &str) = ("EXPECTED", "0101");

fn new_place(name: &str) -> Place {
    let place = Place::new(name);
    for (path, text) in FILES {
        place.write(path, text);
    }
    for project in ["one", "two", "three"] {
        for (path, text) in PROJECT {
            place.write(&format!("{project}/{path}"), &text.replace("NAME", project));
        }
    }
    place
}

#[track_caller]
fn check(place: &Place, project: &str, more: &[(&str, &str)]) -> Ran {
    let ran = frc(place, project, &["check"], more);
    assert_eq!(ran.code, Some(0), "{}", ran.all());
    ran.assert_says(&["rung R1"]);
    ran
}

fn frc(place: &Place, project: &str, arguments: &[&str], more: &[(&str, &str)]) -> Ran {
    let more: Vec<_> = [USUAL].iter().chain(more).copied().collect();
    run(place, Path::new(env!("CARGO_BIN_EXE_frc")), &place.folder.join(project), arguments, &more)
}

/// The folder in the store for what one frc builds.
fn store(place: &Place) -> PathBuf {
    let all = fs::read_dir(place.folder.join("home/.cache/frc")).expect("a store").flatten().map(|entry| entry.path());
    let mut sections: Vec<_> = all.filter(|path| path.join("units").is_dir()).collect();
    assert_eq!(sections.len(), 1, "{sections:?}");
    sections.remove(0)
}

/// The files in the units of a package, in the store or in a project.
fn files(folder: &Path, package: &str) -> Vec<PathBuf> {
    let units = fs::read_dir(folder.join("units")).into_iter().flatten().flatten();
    let is_wanted = |path: &PathBuf| path.file_name().is_some_and(|name| name.to_string_lossy().starts_with(package));
    let units = units.map(|entry| entry.path()).filter(is_wanted);
    units.flat_map(|unit| fs::read_dir(unit).expect("a folder").flatten().map(|entry| entry.path())).collect()
}

#[test]
fn what_one_project_has_compiled_others_use() {
    let place = new_place("common");
    assert_eq!(check(&place, "one", &[]).built(), ["maker", "one", "plain", "scripted"]);
    assert_eq!(check(&place, "one", &[]).built(), [""; 0]);
    let second = check(&place, "two", &[]);
    // Each project runs the build script.
    assert_eq!(second.built(), ["scripted", "two"]);
    second.assert_says(&["1 compiled, 1 build scripts run, 4 up to date, 4 of them in the store"]);
    assert_eq!(check(&place, "two", &[]).built(), [""; 0]);
    let own = |project: &str, package: &str| files(&place.folder.join(project).join("target/frc/debug"), package);
    for package in ["maker", "plain", "scripted"] {
        assert_eq!(own("one", package).len() + own("two", package).len(), 0, "{package} is in a project");
        assert!(!files(&store(&place), package).is_empty(), "{package} is not in the store");
    }
    assert!(own("one", "one").len() + own("two", "two").len() > 1, "a project is in the store");
    let all = place.folder.join("home/.cache/frc");
    assert_eq!(fs::metadata(all).expect("a folder").mode() & 0o777, 0o700, "nobody else may look into it");
    // The same is true for everything else that Cargo would do: its warnings, and no warning about `plain`.
    let more = [USUAL, ("CARGO_TARGET_DIR", "of-cargo")];
    let cargo = run(&place, &tools().0, &place.folder.join("three"), &["check"], &more);
    assert_eq!(cargo.built(), ["maker", "plain", "scripted", "three"]);
    assert!(!cargo.all().contains("unused variable") && !second.all().contains("unused variable"));
}

/// A project gets what it would have without a store, whatever others have put there. `EXPECTED` says whether it has.
#[test]
fn what_is_different_here_is_built_here() {
    let place = new_place("apart");
    check(&place, "one", &[]);
    // A build script reads a variable and says nothing about it.
    let wanted = [("WANTED", "xx"), ("EXPECTED", "2101")];
    assert_eq!(check(&place, "two", &wanted).built(), ["scripted", "two"]);
    let again = check(&place, "two", &wanted);
    assert_eq!(again.built(), [""; 0], "the project knows that it has its own");
    again.assert_says(&["0 build scripts run"]);
    // rustc says that it has read this one.
    let choice = [("CHOICE", "xxx"), ("EXPECTED", "0131")];
    assert_eq!(check(&place, "three", &choice).built(), ["plain", "scripted", "three"]);
    assert_eq!(check(&place, "three", &choice).built(), [""; 0]);
    // All of it stays as it was for the others.
    assert_eq!(check(&place, "one", &[]).built(), [""; 0]);
    fs::rename(place.folder.join("three/target"), place.folder.join("old-target")).expect("a folder");
    assert_eq!(check(&place, "three", &[]).built(), ["scripted", "three"]);
    // Files are the same as variables.
    for (file, expected) in [("home/note", "0102"), ("home/silent", "0202")] {
        place.write(file, "12");
        let target = place.folder.join("target").join(expected).display().to_string();
        check(&place, "two", &[("CARGO_TARGET_DIR", &target), ("EXPECTED", expected)]);
    }
}

#[test]
fn what_somebody_has_removed_is_built_again() {
    let place = new_place("removed");
    check(&place, "one", &[]);
    check(&place, "two", &[]);
    for package in ["plain", "maker", "scripted"] {
        let files = files(&store(&place), package);
        assert!(!files.is_empty());
        files.iter().filter(|file| file.is_file()).for_each(|file| fs::remove_file(file).expect("a file"));
        // It says the same as before, so nobody has to build what needs it.
        assert_eq!(check(&place, "one", &[]).built(), [package], "{package} was removed");
        assert_eq!(check(&place, "two", &[]).built(), if package == "scripted" { vec!["scripted"] } else { vec![] });
    }
    // Somebody has changed it.
    let made = files(&store(&place), "scripted").into_iter().find(|path| path.ends_with("made.rs")).expect("a file");
    fs::write(&made, "pub const WANTED: usize = 7;").expect("a file");
    assert_eq!(check(&place, "three", &[]).built(), ["scripted", "three"]);
    assert!(fs::read_to_string(&made).expect("a file").contains("SILENT"));
    // Somebody has removed it, and then somebody else has made something else there.
    fs::remove_file(&made).expect("a file");
    check(&place, "two", &[("WANTED", "xx"), ("EXPECTED", "2101")]);
    assert!(fs::read_to_string(&made).expect("a file").contains("WANTED: usize = 2"));
    assert!(check(&place, "one", &[]).built().contains(&"scripted".to_owned()));
}

/// Here the build script makes no file, so there is none that looks different when another project has put its own there.
#[test]
fn nobody_sees_files_that_their_build_script_has_not_made() {
    let place = new_place("nothing");
    for (path, text) in [
        ("Cargo.toml", "[package]\nname = \"quiet\"\nversion = \"1.0.0\"\n[dependencies]\nmaker = \"1\"\n"),
        (".cargo-checksum.json", r#"{"files":{}}"#),
        ("src/lib.rs", "pub const HAS_MORE: bool = maker::has_more!();"),
        (
            "build.rs",
            "use std::{env::var, fs, path::Path};\n\
             fn main() {\n\
             \x20   println!(\"cargo:rerun-if-changed=build.rs\");\n\
             \x20   if Path::new(&var(\"HOME\").unwrap()).join(\"more\").exists() {\n\
             \x20       fs::write(var(\"OUT_DIR\").unwrap() + \"/more\", \"\").unwrap();\n\
             \x20   }\n\
             }\n",
        ),
    ] {
        place.write(&format!("{REGISTRY}/quiet/{path}"), text);
    }
    for (project, has_more) in [("one", false), ("two", true)] {
        let manifest = PROJECT[0].1.replace("NAME", project).replace("plain = \"1\"\nscripted", "quiet");
        place.write(&format!("{project}/Cargo.toml"), &manifest);
        let program = format!("const _: () = assert!(quiet::HAS_MORE == {has_more});\nfn main() {{}}\n");
        place.write(&format!("{project}/src/main.rs"), &program);
    }
    assert_eq!(check(&place, "one", &[]).built(), ["maker", "one", "quiet"]);
    // It is cleaned out of the store, and then the other project is the first to need it.
    let records = fs::read_dir(store(&place).join("records")).expect("a folder").flatten().map(|entry| entry.path());
    let is_quiet = |path: &PathBuf| path.file_name().is_some_and(|name| name.to_string_lossy().starts_with("quiet"));
    let records: Vec<PathBuf> = records.filter(is_quiet).collect();
    assert!(records.len() > 2, "{records:?}");
    records.iter().for_each(|record| fs::remove_file(record).expect("a file"));
    place.write("home/more", "");
    assert_eq!(check(&place, "two", &[]).built(), ["quiet", "two"]);
    fs::remove_file(place.folder.join("home/more")).expect("a file");
    check(&place, "one", &[]);
}

#[test]
fn without_a_store_everything_is_in_the_project() {
    let place = new_place("without");
    place.write("no-folder", "");
    let no_folder = place.folder.join("no-folder").display().to_string();
    for (project, set, says) in [
        ("one", ("FRC_STORE", "off"), None),
        ("two", ("FRC_STORE", no_folder.as_str()), Some("without the store")),
        ("three", ("FRC_STORE_LIMIT", "much"), Some("a number of gigabytes")),
    ] {
        let ran = check(&place, project, &[set]);
        let mut all = ["maker", "plain", "scripted", project];
        all.sort_unstable();
        assert_eq!(ran.built(), all);
        assert_eq!(says.is_some(), ran.summary.iter().any(|line| line.contains("store")), "{}", ran.all());
        says.iter().for_each(|says| ran.assert_says(&[says]));
        assert_eq!(check(&place, project, &[set]).built(), [""; 0]);
    }
    assert!(!place.folder.join("home/.cache").exists());
    // One with a name of its own.
    let named = place.folder.join("named").display().to_string();
    for (project, built) in [("one", 4), ("two", 2)] {
        fs::rename(place.folder.join(project).join("target"), place.folder.join(format!("{project}-target"))).unwrap();
        assert_eq!(check(&place, project, &[("FRC_STORE", &named)]).built().len(), built);
    }
}

#[test]
fn a_package_that_is_wrong_is_wrong_in_the_same_way() {
    let place = new_place("wrong-package");
    let (source, script) = (format!("{REGISTRY}/plain/src/lib.rs"), format!("{REGISTRY}/scripted/build.rs"));
    for (project, file, text) in
        [("one", source, "pub const ONE: u8 = \"\";"), ("two", script, "fn main() { panic!(\"no\") }")]
    {
        let before = fs::read_to_string(place.folder.join(&file)).expect("a file");
        place.write(&file, text);
        let ours = frc(&place, project, &["check"], &[]);
        let more = [USUAL, ("CARGO_TARGET_DIR", "of-cargo")];
        let theirs = run(&place, &tools().0, &place.folder.join(project), &["check"], &more);
        if project == "one" {
            // Whether something else is still running at that moment is chance.
            let lines = |ran: &Ran| {
                let is_chance = |line: &String| line.contains("waiting for other jobs to finish");
                ran.sorted().into_iter().filter(|line| !is_chance(line)).collect::<Vec<_>>()
            };
            assert_eq!(lines(&ours), lines(&theirs));
            assert_eq!((ours.code, theirs.code), (Some(1), Some(101)));
        } else {
            // Cargo has the last word about a build script that fails.
            ours.assert_says(&["rung R0", "scripted"]);
            assert_eq!(ours.code, theirs.code);
        }
        place.write(&file, &before);
        let target = place.folder.join("target").join(project).display().to_string();
        check(&place, project, &[("CARGO_TARGET_DIR", &target)]);
    }
}

/// Somebody looks for a defect in a package, and changes it where Cargo has put it.
#[test]
fn a_change_to_a_package_stays_where_it_was_made() {
    let place = new_place("changed-package");
    let file = format!("{REGISTRY}/plain/src/lib.rs");
    let before = fs::read_to_string(place.folder.join(&file)).expect("a file");
    let in_new_folder = |folder: &str, more: &[(&str, &str)]| {
        let target = place.folder.join("target").join(folder).display().to_string();
        let more: Vec<_> = more.iter().copied().chain([("CARGO_TARGET_DIR", target.as_str())]).collect();
        check(&place, "one", &more).built()
    };
    // `CHOICE` is not there, and with the change that counts as a text of three letters.
    let (old, new) = ("None => 0", "None => 3");
    assert_eq!(in_new_folder("first", &[]).len(), 4);
    place.change(&file, old, new);
    assert_eq!(in_new_folder("first", &[]), [""; 0], "Cargo also looks at it only if nothing is there yet");
    assert_eq!(in_new_folder("second", &[("EXPECTED", "0131")]), ["one", "plain", "scripted"]);
    // Somebody removes what the store has. Now it gets the changed one, and what needs it is built again.
    let files = files(&store(&place), "plain");
    files.iter().for_each(|file| fs::remove_file(file).expect("a file"));
    let changed = ("EXPECTED", "0131");
    assert_eq!(in_new_folder("first", &[changed]), ["one", "plain", "scripted"]);
    // The file has a new time, so nobody knows that it is the old one again.
    place.write(&file, &before);
    assert_eq!(in_new_folder("third", &[]), ["one", "plain", "scripted"]);
    assert_eq!(in_new_folder("first", &[changed]), [""; 0]);
}

/// What a build script says about folders that are not its own cannot be compared, so each project has it for itself.
#[test]
fn what_cannot_be_compared_is_not_in_the_store() {
    let place = new_place("outside");
    let outside = |project: &str| {
        let ran = frc(&place, project, &["check", "-v"], &[("OUTSIDE", "1")]);
        assert_eq!(ran.code, Some(0), "{}", ran.all());
        ran
    };
    let first = outside("one");
    assert!(first.all().contains("nobody can compare what the build script of `scripted` makes"), "{}", first.all());
    assert_eq!(outside("one").built(), [""; 0]);
    // The next project does not try it, so its script runs only once.
    let second = outside("two");
    assert!(second.all().contains("the store cannot have what the build script of `scripted`"), "{}", second.all());
    for project in ["one", "two"] {
        assert!(!files(&place.folder.join(project).join("target/frc/debug"), "scripted").is_empty(), "{project}");
    }
}

/// It links macros, and it can make other files from the same C.
#[test]
fn with_another_compiler_everything_is_made_again() {
    let place = new_place("compiler");
    let before = place.environment["PATH"].clone();
    let real = env::split_paths(&before).map(|folder| folder.join("cc")).find(|path| path.is_file());
    let real = real.expect("a C compiler");
    place.program("other/cc", format!("#!/bin/sh\nexec {} \"$@\"\n", real.display()).as_bytes());
    let other = ("PATH", format!("{}:{before}", place.folder.join("other").display()));
    check(&place, "one", &[]);
    let all = ["maker", "plain", "scripted", "two"];
    assert_eq!(check(&place, "two", &[(other.0, &other.1)]).built(), all);
    assert_eq!(check(&place, "three", &[]).built(), ["scripted", "three"]);
}

#[test]
fn two_builds_at_the_same_time_build_everything_once() {
    let place = new_place("together");
    let ran: Vec<Ran> = thread::scope(|scope| {
        let builds = ["one", "two", "three"].map(|project| (project, scope.spawn(|| check(&place, project, &[]))));
        builds.into_iter().map(|(_, build)| build.join().expect("it is good")).collect()
    });
    let built = |package: &str| ran.iter().flat_map(Ran::built).filter(|name| name == package).count();
    assert_eq!((built("plain"), built("maker"), built("scripted")), (1, 1, 3));
}

/// `frc check` in a project, for a test that does something while it runs.
#[cfg(target_os = "linux")]
fn start(place: &Place, project: &str) -> Command {
    let mut command = both::command(place, Path::new(env!("CARGO_BIN_EXE_frc")), &place.folder.join(project));
    command.arg("check").env(USUAL.0, USUAL.1);
    command
}

#[cfg(target_os = "linux")]
fn wait_for(path: &Path) {
    let start = Instant::now();
    while !path.exists() {
        assert!(start.elapsed() < Duration::from_secs(60), "there is no {}", path.display());
        thread::sleep(Duration::from_millis(10));
    }
}

/// Kills a build while a build script works. That leaves a program behind, for some seconds or until there is a file `end`.
#[cfg(target_os = "linux")]
fn kill_one(place: &Place, seconds: &str) {
    let mut first = start(place, "one").env("SLOW", seconds).stderr(Stdio::null()).spawn().expect("frc starts");
    wait_for(&place.folder.join("home/started"));
    first.kill().expect("our own child");
    first.wait().expect("it is gone");
}

/// The next build must wait for what a killed one has left.
#[test]
#[cfg(target_os = "linux")]
fn nobody_builds_while_programs_of_a_killed_build_still_work() {
    let place = new_place("orphan");
    kill_one(&place, "60");
    let mut second = start(&place, "two").stderr(Stdio::piped()).spawn().expect("frc starts");
    let lines = BufReader::new(second.stderr.take().expect("a pipe")).lines();
    let mut said = Vec::new();
    for line in lines.map(|line| line.expect("UTF-8")) {
        if line.contains("Blocking") {
            place.write("home/end", "");
        }
        said.push(line);
    }
    assert!(second.wait().expect("our own child").success(), "{said:?}");
    assert!(said.iter().any(|line| line.contains("Blocking")), "{said:?}");
    wait_for(&place.folder.join("home/ended"));
    // Nobody has spoiled it afterwards.
    assert_eq!(check(&place, "two", &[]).built(), [""; 0]);
    assert_eq!(check(&place, "three", &[]).built(), ["scripted", "three"]);
}

/// But it does not wait for ever.
#[test]
#[cfg(target_os = "linux")]
fn a_program_that_never_ends_stops_nobody() {
    let place = new_place("endless");
    kill_one(&place, "40");
    let start = Instant::now();
    let second = check(&place, "two", &[]);
    assert!(second.built().contains(&"scripted".to_owned()), "{}", second.all());
    assert!(start.elapsed() < Duration::from_secs(35), "it has waited for the end");
    assert!(!files(&place.folder.join("two/target/frc/debug"), "scripted").is_empty(), "it is in the store");
}

/// A unit that somebody has not used for hours could be removed at any moment, so a build says that it uses it.
#[test]
fn what_is_used_again_stays() {
    let place = new_place("used");
    check(&place, "one", &[]);
    let long_ago = SystemTime::now() - Duration::from_secs(100 * 60 * 60);
    let age = || {
        let records = fs::read_dir(store(&place).join("records")).expect("a folder").flatten();
        let records =
            records.map(|entry| entry.path()).filter(|path| path.extension().is_some_and(|name| name == "json"));
        let records: Vec<PathBuf> = records.collect();
        assert!(records.len() > 3, "{records:?}");
        for record in &records {
            File::open(record).expect("a file").set_modified(long_ago).expect("our own file");
        }
    };
    // There may be nothing in the store. With other flags everything in it is new, and then what is old goes.
    let more = [("FRC_STORE_LIMIT", "0"), ("RUSTFLAGS", "--cfg other")];
    age();
    assert_eq!(check(&place, "one", &[("FRC_STORE_LIMIT", "0")]).built(), [""; 0]);
    assert_eq!(check(&place, "two", &more).built(), ["maker", "plain", "scripted", "two"]);
    assert_eq!(check(&place, "one", &[]).built(), [""; 0], "it was used just before");
    age();
    assert_eq!(check(&place, "two", &[("FRC_STORE_LIMIT", "0"), ("RUSTFLAGS", "--cfg new")]).built().len(), 4);
    assert_eq!(check(&place, "one", &[]).built(), ["maker", "plain", "scripted"], "nobody has used it");
}

/// The same with our machine code and our linker, for programs that run.
#[test]
#[ignore = "needs Igor, named by FRC_IGOR"]
fn programs_are_built_from_the_store() {
    let place = with_igor(new_place("common-programs"));
    let run = |project: &str, arguments: &[&str]| {
        let ran = frc(&place, project, arguments, &[]);
        assert_eq!(ran.code, Some(0), "{}", ran.all());
        ran
    };
    assert_eq!(run("one", &["run"]).output, "1 0 0\n");
    let second = run("two", &["run"]);
    assert_eq!((second.output.as_str(), second.built()), ("1 0 0\n", vec!["scripted".to_owned(), "two".to_owned()]));
    second.assert_says(&["rung R1", "1 compiled, 1 build scripts run"]);
    second.assert_says(&["functions by frc"]);
    assert_eq!(run("two", &["run"]).built(), [""; 0]);
    assert_eq!(run("two", &["test"]).built(), ["two"]);
}
