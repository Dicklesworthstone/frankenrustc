//! When an answer is kept and when Cargo has to be asked again, and that Cargo's refusals stay Cargo's.

use crate::place::{Place, SHARED, tools};
use frc_cargo::{Build, Problem};
use std::fs;
use std::os::unix::fs::PermissionsExt as _;
use std::path::PathBuf;

struct Kept {
    place: Place,
    store: PathBuf,
}

impl Kept {
    /// A workspace whose answer is kept already.
    fn new(name: &str) -> Kept {
        Kept::of(Place::with_workspace(name))
    }

    fn of(place: Place) -> Kept {
        let store = place.folder.join("store");
        let kept = Kept { place, store };
        let first = kept.find(&["build"]);
        assert!(!first.was_kept && first.not_kept.is_none(), "{:?}", first.not_kept);
        let second = kept.find(&["build"]);
        assert!(second.was_kept, "nothing has changed");
        assert_eq!(said(second), said(first));
        kept
    }

    fn find(&self, arguments: &[&str]) -> Build {
        let found = self.place.find(&self.place.work(), arguments, Some(&self.store));
        found.unwrap_or_else(|problem| panic!("{arguments:?}: {problem}")) // ubs:ignore - the test fails
    }

    /// Cargo was asked again, and we know what it says now. After that the new answer is kept.
    fn is_asked_again(&self, arguments: &[&str], why: &str) -> Build {
        let now = self.find(arguments);
        assert!(!now.was_kept, "{why}: the old answer was taken");
        let fresh = self.place.find(&self.place.work(), arguments, None).expect("a build");
        assert_eq!(said(now), said(fresh.clone()), "{why}");
        assert!(self.find(arguments).was_kept, "{why}: the new answer was not kept");
        fresh
    }

    /// Cargo refuses this, and so do we, with the same words.
    fn refuses(&self, arguments: &[&str]) -> String {
        let (place, work) = (&self.place, self.place.work());
        let cargo = place.cargo(&work, &[arguments, &["--unit-graph", "-Zunstable-options"]].concat(), &[]);
        assert!(!cargo.status.success(), "{arguments:?}: Cargo takes it");
        let words = String::from_utf8(cargo.stderr).expect("UTF-8");
        let code = cargo.status.code().expect("a code");
        let problem = place.find(&work, arguments, Some(&self.store)).expect_err("we take it");
        assert_eq!(problem, Problem::Refused { code, messages: words.clone() }, "{arguments:?}");
        words
    }
}

/// A build without what differs between a kept answer and a new one.
pub fn said(mut build: Build) -> Build {
    (build.messages, build.was_kept, build.not_kept) = (String::new(), false, None);
    build
}

#[test]
fn sources_do_not_matter() {
    let kept = Kept::new("sources");
    kept.place.change("work/app/src/lib.rs", "pub fn all", "pub fn more() {}\npub fn all");
    kept.place.write("work/app/src/other.rs", "");
    kept.place.write("work/app/build.rs", "fn main() {}");
    kept.place.write("work/notes.txt", "");
    kept.place
        .write("work/crates/outside/Cargo.toml", "[package]\nname = \"outside\"\nversion = \"2.0.0\"\n[workspace]\n");
    assert!(kept.find(&["build"]).was_kept);
}

#[test]
fn manifests_and_the_lock_file_matter() {
    let kept = Kept::new("manifests");
    let place = &kept.place;
    let before = kept.find(&["build"]);
    place.change("work/app/Cargo.toml", "default = [\"color\"]", "default = [\"color\", \"extra\"]");
    let now = kept.is_asked_again(&["build"], "a feature");
    assert!(now.graph.units.len() > before.graph.units.len());
    place.change("work/Cargo.toml", "codegen-units = 3", "codegen-units = 5");
    kept.is_asked_again(&["build"], "a profile");
    place.change("work/Cargo.toml", "dead_code = \"allow\"", "dead_code = \"deny\"");
    kept.is_asked_again(&["build"], "a lint");
    place.change("work/crates/deep/Cargo.toml", "0.0.0", "0.0.1");
    kept.is_asked_again(&["build"], "the version of a package");
    // Nothing that is built needs this one.
    place.change("work/crates/archive/Cargo.toml", "0.8.0", "0.8.1");
    kept.is_asked_again(&["build"], "a member that is not built");
    place.change("work/patched/two/Cargo.toml", "1.5.0", "1.6.0");
    kept.is_asked_again(&["build"], "a patch");
    place.change("work/far/Cargo.toml", "1.0.0", "1.0.1");
    kept.is_asked_again(&["build"], "a package for another platform");
    place.change("work/Cargo.lock", "version = 4", "version = 4 # the same");
    kept.is_asked_again(&["build"], "the lock file");
}

#[test]
fn a_workspace_that_appears_around_a_package_matters() {
    let mut place = Place::new("around");
    // Cargo looks no further up than its own folder.
    place.environment.insert("CARGO_HOME".into(), place.folder.display().to_string());
    place.write("work/Cargo.toml", "[package]\nname = \"alone\"\nversion = \"0.1.0\"\nedition = \"2024\"\n");
    place.write("work/src/lib.rs", "");
    let kept = Kept { store: place.folder.join("store"), place };
    assert_eq!(kept.find(&["build"]).root, kept.place.work());
    assert!(kept.find(&["build"]).was_kept);
    kept.place
        .write("Cargo.toml", "[workspace]\nmembers = [\"work\"]\nresolver = \"3\"\n[profile.dev]\nopt-level = 1\n");
    let now = kept.is_asked_again(&["build"], "a manifest further up");
    assert_eq!((now.root, now.graph.units[0].profile.opt_level.as_str()), (kept.place.folder.clone(), "1"));
}

#[test]
fn a_change_at_the_wrong_moment_is_seen() {
    let kept = Kept::new("moment");
    let place = &kept.place;
    // This Cargo reads everything. Then somebody changes the manifest, before we read it.
    let change = |when: &str| {
        let text = format!(
            "#!/bin/sh\n\"{}\" \"$@\"\ncode=$?\n{when} && echo '# another line' >> \"{}\" && : > \"{}\"\nexit $code\n",
            tools().0.display(),
            place.work().join("Cargo.toml").display(),
            place.folder.join("changed").display(),
        );
        place.write("cargo", &text);
        fs::set_permissions(place.folder.join("cargo"), fs::Permissions::from_mode(0o755)).expect("a program");
    };
    let find = || place.find_with(&place.folder.join("cargo"), &place.work(), &["build"], Some(&kept.store));
    change(&format!("[ ! -e \"{}\" ]", place.folder.join("changed").display()));
    let first = find().expect("a build");
    assert!(!first.was_kept && first.not_kept.is_none(), "{:?}", first.not_kept);
    assert!(find().expect("a build").was_kept);
    let lines = fs::read_to_string(place.work().join("Cargo.toml")).expect("a file");
    assert_eq!(lines.matches("# another line").count(), 1);
    // And here it never stops.
    change("true");
    let other = find().expect("a build");
    assert!(!other.was_kept && other.not_kept.is_some());
    assert!(!find().expect("a build").was_kept);
}

#[test]
fn files_that_appear_matter() {
    let kept = Kept::new("appear");
    let place = &kept.place;
    place.write("work/app/src/bin/fifth.rs", "fn main() {}");
    let now = kept.is_asked_again(&["build"], "a program");
    assert!(now.graph.units.iter().any(|unit| unit.target.name == "fifth"));
    place.write("work/crates/deep/build.rs", "fn main() {}");
    kept.is_asked_again(&["build"], "a build script");
    place.write("work/crates/new/Cargo.toml", "[package]\nname = \"new\"\nversion = \"0.1.0\"\nedition = \"2021\"\n");
    place.write("work/crates/new/src/lib.rs", "");
    kept.is_asked_again(&["build"], "a member");
    place.write("work/crates/for-unix/README.md", "");
    kept.is_asked_again(&["build"], "a file with a description");
    fs::rename(place.folder.join("work/app/src/bin/fifth.rs"), place.folder.join("work/fifth.rs")).expect("a file");
    kept.is_asked_again(&["build"], "a program that is gone");
    // A manifest in a folder above could be that of a workspace.
    place.write("Cargo.toml", "[workspace]\nmembers = []\n");
    assert!(kept.find(&["build"]).was_kept, "our own manifest already has a workspace");
}

#[test]
fn the_configuration_matters() {
    let mut kept = Kept::new("configuration");
    kept.place.write(".cargo/config.toml", "[build]\nrustflags = [\"--cfg\", \"a\"]\n");
    let now = kept.is_asked_again(&["build"], "a file further up");
    assert_eq!(now.platforms[0].flags, ["--cfg", "a"]);
    kept.place.write("home/cargo/config.toml", "include = [\"more.toml\"]\n[env]\nHERE = \"1\"\n");
    kept.place.write("home/cargo/more.toml", "");
    kept.is_asked_again(&["build"], "a file in Cargo's folder");
    kept.place.write("home/cargo/more.toml", "[env]\nTHERE = \"1\"\n");
    let now = kept.is_asked_again(&["build"], "a file that another one includes");
    assert_eq!(now.variables.len(), 2);
    kept.place.environment.insert("HERE".into(), "2".into());
    let now = kept.is_asked_again(&["build"], "a variable that `[env]` names");
    assert_eq!(now.variables.len(), 1);
    kept.place.environment.insert("UNRELATED".into(), "2".into());
    assert!(kept.find(&["build"]).was_kept, "nobody asks for this variable");
}

#[test]
fn arguments_and_variables_matter() {
    let mut kept = Kept::new("arguments");
    let host = kept.find(&["build"]).platforms[0].triple.clone();
    for arguments in [
        &["build", "--release"][..],
        &["build", "--features", "extra"],
        &["build", "--target", &host],
        &["check"],
        &["build", "--locked"],
        &["build", "--offline", "--workspace"],
    ] {
        kept.is_asked_again(arguments, &arguments.join(" "));
    }
    for (name, value) in [
        ("RUSTFLAGS", "--cfg a"),
        ("CARGO_PROFILE_DEV_OPT_LEVEL", "1"),
        ("CARGO_BUILD_TARGET", &host),
        ("CARGO_INCREMENTAL", "0"),
    ] {
        kept.place.environment.insert(name.into(), value.into());
        kept.is_asked_again(&["build"], name);
    }
    // The first answer is still there.
    for name in ["RUSTFLAGS", "CARGO_PROFILE_DEV_OPT_LEVEL", "CARGO_BUILD_TARGET", "CARGO_INCREMENTAL"] {
        kept.place.environment.remove(name);
    }
    assert!(kept.find(&["build"]).was_kept);
}

#[test]
fn a_damaged_file_is_not_used() {
    let kept = Kept::new("damaged");
    let file = fs::read_dir(&kept.store).expect("the store").next().expect("one file").expect("one file").path();
    let whole = fs::read_to_string(&file).expect("a text");
    for damaged in ["", "{}", &whole[..whole.len() / 2], &whole.replacen("\"version\":1", "\"version\":0", 1)] {
        assert_ne!(damaged, whole);
        fs::write(&file, damaged).expect("a file");
        kept.is_asked_again(&["build"], "a damaged file");
    }
}

#[test]
fn what_cargo_refuses_is_refused_with_its_words() {
    let kept = Kept::new("refused");
    let place = &kept.place;
    assert!(kept.refuses(&["build", "--features", "nothing"]).contains("nothing"));
    assert!(kept.refuses(&["build", "-p", "nobody"]).contains("nobody"));
    assert!(kept.refuses(&["build", "--jobs", "many"]).contains("many"));
    assert!(kept.refuses(&["build", "--profile", "none"]).contains("none"));
    // An answer is kept for each of these. It must not hide that the project is wrong now.
    kept.find(&["build", "--locked"]);
    place.change("work/crates/deep/Cargo.toml", "0.0.0", "0.0.1");
    assert!(kept.refuses(&["build", "--locked"]).contains("lock file"));
    place.change("work/app/Cargo.toml", "[features]", "[features]\ndefault = []");
    assert!(kept.refuses(&["build"]).contains("default"));
    place.change("work/app/Cargo.toml", "[features]\ndefault = []", "[features]");
    place.change("work/Cargo.toml", "[workspace]", "[workspace");
    assert!(kept.refuses(&["build"]).contains("Cargo.toml"));

    // Nobody has this package here, and `--offline` forbids to fetch it.
    let kept = Kept::of(Place::with("offline", SHARED));
    kept.find(&["build", "--offline"]);
    kept.place.change("work/Cargo.toml", "[dependencies]", "[dependencies]\nserde = \"1\"");
    assert!(kept.refuses(&["build", "--offline"]).contains("offline"));
}

#[test]
fn what_we_cannot_do_is_named() {
    let named = |place: &Place, arguments: &[&str], name: &str| match place.find(&place.work(), arguments, None) {
        Err(Problem::Unsupported(why)) => assert!(why.contains(name), "{arguments:?}: {why}"),
        other => panic!("{arguments:?}: {other:?}"),
    };
    let mut place = Place::with_workspace("named");
    named(&place, &["build", "-Zbuild-std"], "-Zbuild-std");
    named(&place, &["check", "--tests"], "--tests");
    // Cargo itself can work with each of these.
    let rustc = tools().1.display().to_string();
    place.write("wrapper", "#!/bin/sh\nexec \"$@\"\n");
    let wrapper = place.folder.join("wrapper");
    fs::set_permissions(&wrapper, fs::Permissions::from_mode(0o755)).expect("a program");
    for (name, value, named_as) in [
        ("RUSTC_WRAPPER", wrapper.display().to_string(), "`rustc-wrapper`"),
        ("RUSTC", rustc, "`rustc`"),
        ("CARGO_UNSTABLE_GC", "true".to_owned(), "`CARGO_UNSTABLE_GC`"),
        ("CARGO_BUILD_WARNINGS", "allow".to_owned(), "`allow` is configured as `warnings`"),
    ] {
        place.environment.insert(name.into(), value);
        named(&place, &["build"], named_as);
        place.environment.remove(name);
    }
    place.write("home/cargo/config.toml", "[build]\nwarnings = \"allow\"\n");
    named(&place, &["build"], "`allow` is configured as `warnings`");
    place.write("home/cargo/config.toml", "[build]\nwarnings = \"warn\"\n");
    assert!(place.find(&place.work(), &["build"], None).is_ok(), "this is what happens anyway");
    for level in ["\"deny\"", "{ level = \"forbid\", priority = 1 }"] {
        let lint = format!("[workspace.lints.cargo]\nunused_dependencies = {level}\n[workspace.lints.rust]");
        place.change("work/Cargo.toml", "[workspace.lints.rust]", &lint);
        named(&place, &["build"], "`unused_dependencies` is denied");
        place.change("work/Cargo.toml", &lint, "[workspace.lints.rust]");
    }
    place.change("work/Cargo.toml", "\"crates/*\"]", "\"crates/[a-z]*\"]");
    named(&place, &["build"], "crates/[a-z]*");
    // Cargo only builds something with this if it has no warning about a manifest.
    let manifest = "[package]\nname = \"one\"\nversion = \"0.1.0\"\nedition = \"2024\"\n[workspace]\n";
    let mut place = Place::with("denied", &[("Cargo.toml", manifest), ("src/lib.rs", "")]);
    place.environment.insert("CARGO_BUILD_WARNINGS".into(), "deny".into());
    named(&place, &["build"], "`deny` is configured as `warnings`");
}
