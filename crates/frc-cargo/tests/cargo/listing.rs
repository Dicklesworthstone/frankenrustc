//! Which files belong to a package, against `cargo package --list`. Cargo makes that list with the same function that it uses
//! to see whether a build script has to run again.

use crate::place::Place;
use asupersync::runtime::RuntimeBuilder;
use asupersync::types::Budget;
use frc_cargo::listing::files;
use std::fs;
use std::os::unix::fs::symlink;
use std::path::Path;
use std::process::Command;

const MANIFEST: &str = "[package]\nname = \"app\"\nversion = \"0.1.0\"\nedition = \"2024\"\n[workspace]\n";

/// What a package may have in its folder. `kept` is what git is told to track although it is ignored.
const FILES: &[(&str, &str)] = &[
    ("Cargo.toml", MANIFEST),
    ("Cargo.lock", "version = 4\n\n[[package]]\nname = \"app\"\nversion = \"0.1.0\"\n"),
    ("src/lib.rs", ""),
    ("build.rs", "fn main() {}\n"),
    (".gitignore", "*.log\n/ignored/\n/target\n"),
    (".settings", ""),
    (".hidden/a.txt", ""),
    (".hidden/b.log", ""),
    ("a b \u{e9}.txt", ""),
    ("data/target/a.txt", ""),
    ("data/a.log", ""),
    ("data/kept.log", ""),
    ("ignored/a.txt", ""),
    ("target/made.txt", ""),
    ("target/kept.txt", ""),
    ("inner/Cargo.toml", "[package]\nname = \"inner\"\nversion = \"0.1.0\"\nedition = \"2024\"\n"),
    ("inner/src/lib.rs", ""),
    ("inner/deep/a.txt", ""),
    ("circle/a.txt", ""),
    ("../outside/a.txt", ""),
    ("../outside/.b.txt", ""),
    ("../outside/c.log", ""),
    ("../outside/other/Cargo.toml", "[package]\nname = \"other\"\nversion = \"0.1.0\"\nedition = \"2024\"\n"),
    ("../outside/other/src/lib.rs", ""),
];

const LINKS: &[(&str, &str)] = &[
    ("outside", "../outside"),
    ("data/to-a-file", "../src/lib.rs"),
    ("to-nothing", "nowhere"),
    ("to-itself", "."),
    ("circle/again", "../circle"),
];

fn git(place: &Place, folder: &Path, arguments: &[&str]) {
    let mut git = Command::new("git");
    git.args(arguments).current_dir(folder).env_clear().envs(&place.environment);
    let output = git.output().expect("git is installed");
    assert!(output.status.success(), "git {arguments:?}: {}", String::from_utf8_lossy(&output.stderr));
}

/// A package in the folder `app` below the folder of the test. `manifest` is what its manifest says besides.
fn package(name: &str, manifest: &str) -> Place {
    let place = Place::new(name);
    FILES.iter().for_each(|(file, text)| place.write(&format!("app/{file}"), text));
    place.write("app/Cargo.toml", &MANIFEST.replace("[workspace]", &format!("{manifest}[workspace]")));
    LINKS.iter().for_each(|(link, end)| symlink(end, place.folder.join("app").join(link)).expect("a link"));
    place
}

/// Tells git about everything that it does not ignore, except for the lock file, and about two files that it does. Then come
/// things that git does not know yet, and a repository inside of it.
fn track(place: &Place, repository: &Path) {
    let app = place.folder.join("app");
    git(place, repository, &["init", "-q"]);
    git(place, &app, &["add", ".", ":!Cargo.lock"]);
    git(place, &app, &["add", "-f", "data/kept.log", "target/kept.txt"]);
    place.write("app/new.txt", "");
    place.write("app/new.log", "");
    place.write("app/gone.txt", "");
    git(place, &app, &["add", "gone.txt"]);
    fs::remove_file(app.join("gone.txt")).expect("it is there");
    for file in [".gitignore", "a.txt", ".b.txt", "a.part", "target/a.txt", "inner/Cargo.toml", "inner/a.txt"] {
        place.write(&format!("app/module/{file}"), if file == ".gitignore" { "*.part\n" } else { "" });
    }
    git(place, &app.join("module"), &["init", "-q"]);
}

/// Our list and that of Cargo, for a manifest below the folder of the test. Cargo makes some files itself when it packs.
fn lists(place: &Place, app: &str, target: &str, more: &[(&str, &str)]) -> (Vec<String>, Vec<String>) {
    let app = place.folder.join(app);
    let manifest = app.join("Cargo.toml").display().to_string();
    let build = place.find(&place.folder, &["build", "--manifest-path", &manifest], None).expect("Cargo knows it");
    let package = (0..).map(|n| build.package(n)).find(|package| package.name == "app").expect("it is there");
    let mut environment = place.environment.clone();
    environment.extend(more.iter().map(|(name, value)| ((*name).to_owned(), (*value).to_owned())));
    let runtime = RuntimeBuilder::new().worker_threads(1).build().expect("a runtime");
    let cx = runtime.handle().request_cx_with_budget(Budget::INFINITE);
    let ours = runtime.block_on(files(&cx, package, &app.join(target), &environment));
    let name = |file: &Path| file.strip_prefix(&package.folder).expect("inside").display().to_string();

    let arguments = ["package", "--list", "--allow-dirty", "--offline", "--manifest-path", &manifest];
    let output = place.cargo(&place.folder, &arguments, more);
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
    let theirs = String::from_utf8(output.stdout).expect("UTF-8");
    let is_made = |file: &&str| matches!(*file, "Cargo.toml.orig" | ".cargo_vcs_info.json" | "Cargo.lock");
    let mut theirs: Vec<String> = theirs.lines().filter(|file| !is_made(file)).map(str::to_owned).collect();
    theirs.sort();
    let mut ours: Vec<String> = ours.iter().map(|file| name(file)).collect();
    ours.sort();
    (ours, theirs)
}

#[test]
fn a_package_has_the_files_that_cargo_sees() {
    type Prepare = fn(&Place);
    let cases: [(&str, Prepare, bool, &[&str]); 4] = [
        ("no git", |_| {}, true, &["a b \u{e9}.txt", "data/target/a.txt", "data/a.log", "outside/a.txt"]),
        (
            "git at the top",
            |place| track(place, &place.folder.join("app")),
            false,
            &[
                ".settings",
                ".hidden/a.txt",
                "data/kept.log",
                "target/kept.txt",
                "new.txt",
                "module/.b.txt",
                "outside/c.log",
            ],
        ),
        ("git above", |place| track(place, &place.folder), true, &[".settings", "target/kept.txt", "new.txt"]),
        (
            "git for something else",
            |place| {
                git(place, &place.folder, &["init", "-q"]);
                git(place, &place.folder, &["add", "app/src"]);
            },
            true,
            &["data/a.log", "ignored/a.txt"],
        ),
    ];
    for (name, prepare, has_lock, some) in cases {
        let place = package(&format!("listing {name}"), "");
        prepare(&place);
        let (mut ours, theirs) = lists(&place, "app", "target", &[]);
        assert_eq!(ours.iter().any(|file| file == "Cargo.lock"), has_lock, "{name}");
        ours.retain(|file| file != "Cargo.lock");
        assert_eq!(ours, theirs, "{name}");
        for file in some {
            assert!(ours.iter().any(|own| own == file), "{name}: {file} is not there");
        }
    }
}

/// Where we do not follow every rule, more files count than for Cargo.
#[test]
fn no_file_that_cargo_sees_is_missing() {
    let whole: &[&str] = &[".settings", ".hidden/b.log", "data/a.log", "ignored/a.txt"];
    let place = package("listing include", "include = [\"src\", \"*.log\", \".hidden\"]\n");
    track(&place, &place.folder.join("app"));
    let include = lists(&place, "app", "target", &[]);
    let place = package("listing exclude", "exclude = [\"data\"]\n");
    track(&place, &place.folder);
    let exclude = lists(&place, "app", "target", &[]);
    // git refuses to read it, and Cargo does not see a repository.
    let place = package("listing broken", "");
    place.write("app/.git", "gitdir: nowhere\n");
    let broken = lists(&place, "app", "target", &[]);
    // The repository is above the folder that it really is, and not above its name. Cargo finds it and then no file in it.
    let place = package("listing linked", "");
    track(&place, &place.folder);
    let elsewhere = Place::new("listing name");
    symlink(place.folder.join("app"), elsewhere.folder.join("named")).expect("a link");
    let linked = lists(&elsewhere, "named", "target", &[]);

    let mut cases = vec![
        ("include", include, whole),
        ("exclude", exclude, &[".settings", "data/kept.log"]),
        ("broken", broken, whole),
        ("linked", linked, whole),
    ];
    // Each of these sends git elsewhere.
    for (name, value) in [("GIT_DIR", "/nowhere"), ("GIT_WORK_TREE", "/"), ("GIT_INDEX_FILE", "/nowhere/index")] {
        cases.push((name, lists(&place, "app", "target", &[(name, value)]), whole));
    }
    for (name, (ours, theirs), some) in cases {
        let missing: Vec<&String> = theirs.iter().filter(|file| !ours.contains(file)).collect();
        assert!(missing.is_empty(), "{name}: {missing:?}");
        assert_eq!(theirs.is_empty(), name == "linked", "{name}");
        for file in some {
            assert!(ours.iter().any(|own| own == file), "{name}: {file} is not there");
        }
        let is_git = |file: &String| file.split('/').any(|name| name == ".git");
        assert!(!ours.iter().any(is_git), "{name}: git's own files are there");
    }
}

/// What a build writes is no reason to build again, wherever the user wants to have it. Cargo sees it if git does not ignore
/// it, and runs the script each time.
#[test]
fn the_folder_for_results_does_not_count() {
    for has_git in [false, true] {
        let place = package(&format!("listing results {has_git}"), "");
        if has_git {
            track(&place, &place.folder);
        }
        place.write("app/out/made.txt", "");
        let (mut ours, mut theirs) = lists(&place, "app", "out", &[]);
        assert!(theirs.iter().any(|file| file == "out/made.txt"), "{theirs:?}");
        ours.retain(|file| file != "Cargo.lock");
        theirs.retain(|file| file != "out/made.txt");
        assert_eq!(ours, theirs);
    }
}
