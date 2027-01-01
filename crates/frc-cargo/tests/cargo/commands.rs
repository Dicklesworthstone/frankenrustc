//! Our command lines against Cargo's. Cargo builds a workspace, and so do we, one command after the other. Both start rustc
//! through a program that writes down the folder, the arguments and the variables. The build scripts write down theirs
//! themselves. In the end each run of Cargo has to be one of ours, with nothing different but the names of folders.

use crate::calls::{self, Call, Calls, Role};
use crate::place::{OWN_FOLDER, Place, SHARED};
use frc_cargo::Build;
use frc_cargo::arguments::{Arguments, Task};
use frc_cargo::command::{Command, Commands, FileKind, Folders, Part};
use frc_cargo::graph::{Kind, Mode, Unit};
use frc_cargo::json;
use frc_cargo::script::Said;
use frc_cargo::value::Value;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::os::unix::fs::PermissionsExt as _;
use std::path::{Path, PathBuf};
use std::process;

/// What both did.
struct Both {
    place: Place,
    build: Build,
    /// Where our results are.
    folders: Folders,
    /// How many programs have started after the build.
    starts: usize,
}

/// Builds with Cargo and with our commands, and compares them.
fn compare(place: Place, folder: &str, arguments: &[&str]) -> Both {
    let folder = place.folder.join(folder);
    let recorder = calls::recorder(&place);
    // What stands at the end may be for the tests.
    let arguments = [&arguments[..1], &["-j", "4"], &arguments[1..]].concat();

    let (cargo_records, target) = (place.folder.join("theirs"), place.folder.join("target"));
    fs::create_dir_all(&cargo_records).expect("a folder");
    let to_target = ["--target-dir", target.to_str().expect("UTF-8")];
    let for_cargo = [&arguments[..1], &to_target, &arguments[1..]].concat();
    let (for_cargo, more) = calls::for_cargo(&recorder, &cargo_records, &for_cargo);
    let said = place.cargo(&folder, &texts(&for_cargo), &pairs(&more));
    assert!(said.status.success(), "{arguments:?}: {}", String::from_utf8_lossy(&said.stderr));

    let build = place.find(&folder, &arguments, None);
    let build = build.unwrap_or_else(|problem| panic!("{arguments:?}: {problem}")); // ubs:ignore - the test fails
    let (records, output) = (place.folder.join("ours"), place.folder.join("output"));
    fs::create_dir_all(&records).expect("a folder");
    let folders = folders(&build, &output);
    let commands = Commands::new(&build, &place.environment, &folders, 4);
    let (mut ours, mut theirs) = both_empty(&build, &commands, &folders, &target);
    let mut said: BTreeMap<u32, Said> = BTreeMap::new();
    // The last one that may start is always the next one. So nothing works only because something else happened to be there.
    let mut open = to_build(&build);
    while !open.is_empty() {
        let is_ready = |unit: &u32| commands.waits_for(*unit).iter().all(|(need, _)| !open.contains(need));
        let next = open.iter().rposition(is_ready).expect("one that waits for nothing");
        let unit = open.remove(next);
        let command = commands.command(unit, |script| said.get(&script)).expect("a command");
        let (call, text) = carry_out(&command, &place, &commands.folder(unit), &recorder, &records);
        // What the real run uses is also what the real workspaces are compared with.
        assert_eq!(call, Call::of(&command, &place.environment));
        ours.add(&commands.folder(unit), call);
        if build.graph.unit(unit).mode == Mode::RunScript {
            said.insert(unit, Said::read(&text, build.package(unit)).expect("words for Cargo"));
        } else {
            for file in commands.files(unit).expect("files") {
                assert!(file.path.exists(), "{command:?} made no {} ({:?})", file.path.display(), file.kind);
            }
        }
    }
    for (from, to) in to_build(&build).into_iter().flat_map(|unit| commands.published(unit).expect("files")) {
        fs::create_dir_all(to.parent().expect("a folder")).expect("a folder");
        fs::hard_link(&from, &to).unwrap_or_else(|error| panic!("{}: {error}", to.display())); // ubs:ignore - the same
    }
    let of_all = place.setting(&folder, &arguments).expect("a setting").arguments;
    let starts = starts(&build, &commands, &said, &of_all, &folder).expect("commands");
    for command in &starts {
        let (call, _) = carry_out(command, &place, &output, &recorder, &records);
        assert_eq!(call, Call::of(command, &place.environment));
        ours.add_start(call);
    }
    calls::add_cargo(&mut theirs, &cargo_records, &target);
    calls::compare(ours, theirs).unwrap_or_else(|why| panic!("{arguments:?}: {why}")); // ubs:ignore - the test fails
    compare_published(&build, &commands, &folders, &target);
    Both { place, build, folders, starts: starts.len() }
}

pub fn texts(texts: &[String]) -> Vec<&str> {
    texts.iter().map(String::as_str).collect()
}

pub fn pairs<'a>(pairs: &'a [(&'static str, String)]) -> Vec<(&'a str, &'a str)> {
    pairs.iter().map(|(name, value)| (*name, value.as_str())).collect()
}

/// Everything that has to be built, in an order in which nothing comes before what it needs.
pub fn to_build(build: &Build) -> Vec<u32> {
    let mut units = build.graph.order();
    units.retain(|unit| build.graph.unit(*unit).mode != Mode::DocTest);
    units
}

/// What has to start after a build for somebody who is in `folder`.
pub fn starts(
    build: &Build,
    commands: &Commands,
    said: &BTreeMap<u32, Said>,
    arguments: &Arguments,
    folder: &Path,
) -> Result<Vec<Command>, String> {
    let (said, theirs) = (|script: u32| said.get(&script), &arguments.of_programs);
    match arguments.task {
        Task::Build | Task::Check => Ok(Vec::new()),
        Task::Run => {
            let mut programs =
                build.graph.roots.iter().filter(|root| build.graph.unit(**root).target.is_program()).copied();
            let (Some(program), None) = (programs.next(), programs.next()) else {
                return Err("there is not one program".into());
            };
            Ok(vec![commands.run(program, said, theirs, folder)?])
        }
        Task::Test => {
            let tests = build.graph.roots_for(Mode::Test);
            let tests = tests.map(|test| commands.start(test, said, theirs, arguments.is_quiet));
            let examples = build.graph.roots_for(Mode::DocTest);
            let examples = examples.map(|library| commands.doc_test(library, said, theirs, arguments.is_quiet, "auto"));
            tests.chain(examples).collect()
        }
    }
}

/// The folders for our results in `output`.
pub fn folders(build: &Build, output: &Path) -> Folders {
    let profile = match build.graph.unit(build.graph.roots[0]).profile.name.as_str() {
        "dev" | "test" => "debug",
        "bench" => "release",
        other => other,
    };
    // In reality the last of them has nothing to do with the project.
    let [target, units, common] = ["target", "target/frc", "common"].map(|name| output.join(name));
    Folders { units, common: Some(common), target, profile: profile.to_owned() }
}

/// The platforms for which there are results. Our own has no name.
fn platforms(build: &Build) -> impl Iterator<Item = Option<&str>> {
    build.platforms.iter().skip(1).map(|platform| Some(platform.triple.as_str())).chain([None])
}

/// Our calls and Cargo's before there are any, with names for what both make besides the results of each call. Ours is in
/// `folders`, and Cargo's in `target`.
pub fn both_empty(build: &Build, commands: &Commands, folders: &Folders, target: &Path) -> (Calls, Calls) {
    let output = folders.target.parent().expect("a folder");
    let (mut ours, mut theirs) = (Calls::new(output), Calls::new(target));
    let of_cargo = Folders { target: target.to_owned(), ..folders.clone() };
    // Cargo has its tests where it has built them.
    for test in build.graph.roots_for(Mode::Test) {
        for (from, to) in commands.published(test).expect("files") {
            ours.second(to.parent().expect("a folder"), from.parent().expect("a folder"));
        }
    }
    for platform in platforms(build) {
        ours.name(&folders.results(platform), "<out>");
        theirs.name(&of_cargo.results(platform), "<out>");
        theirs.name(&target.join(platform.unwrap_or_default()).join("tmp"), "<out>/tmp");
    }
    ours.name(&folders.units.join("tmp"), "<out>/tmp");
    ours.name(&folders.units.join("incremental"), "<out>/incremental");
    (ours, theirs)
}

/// What Cargo has put where people look for it has to be what we would put there.
fn compare_published(build: &Build, commands: &Commands, folders: &Folders, target: &Path) {
    let mut ours: Vec<PathBuf> = Vec::new();
    for unit in to_build(build) {
        for (from, to) in commands.published(unit).expect("files") {
            assert!(from.exists(), "{}", from.display());
            let to = to.strip_prefix(&folders.target).expect("a result");
            if build.graph.unit(unit).mode == Mode::Test {
                assert!(has_test(target, to), "Cargo has no test like {}", to.display());
            } else {
                ours.push(to.to_owned());
            }
        }
    }
    let of_cargo = Folders { target: target.to_owned(), ..folders.clone() };
    let mut theirs = Vec::new();
    for folder in platforms(build).map(|platform| of_cargo.results(platform)) {
        let files = [folder.join("examples"), folder].into_iter().filter_map(|folder| fs::read_dir(folder).ok());
        for file in files.flatten().map(|file| file.expect("a file").path()) {
            // Cargo also says there what each of them was made from.
            let is_hidden = file.file_name().is_some_and(|name| name.to_string_lossy().starts_with('.'));
            if file.is_file() && !is_hidden && file.extension().is_none_or(|end| end != "d") {
                theirs.push(file.strip_prefix(target).expect("a result").to_owned());
            }
        }
    }
    ours.sort();
    theirs.sort();
    assert_eq!(ours, theirs);
}

/// Whether Cargo has a program where we have the test `own`, which is `debug/build/app/HASH/out/it-HASH` in the folder for
/// results, if the hashes do not count.
fn has_test(target: &Path, own: &Path) -> bool {
    let is_hash = |text: &str| text.len() == 16 && text.bytes().all(|byte| byte.is_ascii_hexdigit());
    let hash = own.ancestors().nth(2).and_then(Path::file_name).and_then(|name| name.to_str()).expect("a hash");
    let name =
        own.file_name().and_then(|name| name.to_str()).and_then(|name| name.strip_suffix(hash)).expect("its name");
    let all = target.join(own.ancestors().nth(3).expect("the folder of the package"));
    assert!(is_hash(hash), "{}", own.display());
    fs::read_dir(all).expect("a folder").flatten().any(|folder| {
        let hash = folder.file_name().into_string().expect("UTF-8");
        let program = folder.path().join("out").join(format!("{name}{hash}"));
        is_hash(&hash) && program.metadata().is_ok_and(|data| data.permissions().mode() & 0o111 != 0)
    })
}

/// Starts one of our commands. Gives what it was started with, and what it printed.
fn carry_out(command: &Command, place: &Place, out: &Path, recorder: &Path, records: &Path) -> (Call, Vec<u8>) {
    fs::create_dir_all(out).expect("a folder");
    let is_script = Role::of(&command.program) == Role::Script;
    let program = if is_script { &command.program } else { recorder };
    let mut process = process::Command::new(program); // ubs:ignore - what we have just built
    process.env_clear().envs(&place.environment).env("RECORDS", records).current_dir(&command.folder);
    for name in &command.without {
        process.env_remove(name);
    }
    if !is_script {
        process.arg(&command.program);
    }
    process.args(&command.arguments).envs(&command.variables);
    let child = process.stdout(process::Stdio::piped()).stderr(process::Stdio::piped()).spawn().expect("it starts");
    let record = records.join(child.id().to_string());
    let output = child.wait_with_output().expect("it ends");
    assert!(output.status.success(), "{command:#?}\n{}", String::from_utf8_lossy(&output.stderr));
    let record = if is_script { out.join("seen") } else { record };
    (Call::read(&record, is_script), output.stdout)
}

impl Both {
    /// How many units there are of a mode.
    fn count(&self, mode: Mode) -> usize {
        self.build.graph.units.iter().filter(|unit| unit.mode == mode).count()
    }

    /// What one of our programs prints.
    fn run(&self, name: &str) -> String {
        let commands = Commands::new(&self.build, &self.place.environment, &self.folders, 4);
        let units = 0..self.build.graph.units.len() as u32;
        let is_it = |unit: &u32| {
            let unit = self.build.graph.unit(*unit);
            unit.mode == Mode::Build && unit.target.is_program() && unit.target.name == name
        };
        let unit = units.clone().find(is_it).expect("the program");
        let files = commands.files(unit).expect("files");
        let file = files.iter().find(|file| file.kind == FileKind::Other).expect("an executable");
        let folders = units.map(|unit| commands.folder(unit)).chain([self.build.platforms[0].libraries.clone()]);
        let libraries = std::env::join_paths(folders).expect("no `:` in a folder");
        let variable = if cfg!(target_os = "macos") { "DYLD_FALLBACK_LIBRARY_PATH" } else { "LD_LIBRARY_PATH" };
        let mut program = process::Command::new(&file.path); // ubs:ignore - what we have just built
        let output = program.env(variable, libraries).output().expect("it starts");
        assert!(output.status.success(), "{name}: {output:?}");
        String::from_utf8(output.stdout).expect("UTF-8")
    }
}

/// What the programs of the workspace print, with the features that they have then.
const COLOR: &str = "7 1 22 unix three fast 2 2 with \"quotes\" and é\n";

#[test]
fn a_plain_build_is_the_same() {
    let both = compare(Place::with_workspace("plain"), "work", &["build"]);
    assert_eq!(both.run("my-app"), format!("my-app {COLOR}"));
    assert_eq!(both.run("third"), "third\n");
    // Those of `my-app`, `lib-a` and `one`.
    assert_eq!(both.count(Mode::RunScript), 3);
}

#[test]
fn everything_in_the_workspace_is_the_same() {
    let both = compare(Place::with_workspace("all"), "work", &["build", "--workspace", "--all-targets"]);
    assert!(both.count(Mode::Test) >= 15, "{} tests", both.count(Mode::Test));
    assert_eq!(both.run("show"), COLOR);
    let packages = (0..both.build.graph.units.len()).map(|unit| both.build.package(unit as u32));
    let for_c: BTreeSet<&str> =
        packages.filter(|package| package.has_c_library).map(|package| &*package.name).collect();
    assert_eq!(for_c, BTreeSet::from(["shared-one"]), "neither a library for archives nor a macro is one for C");
    let commands = Commands::new(&both.build, &both.place.environment, &both.folders, 4);
    let common = both.build.graph.order().into_iter().find(|unit| commands.is_common(*unit));
    assert_eq!(common, None, "what lies in `vendor` belongs to the project, and somebody can change it");
}

/// Packages that Cargo has downloaded have another folder than the rest, and everything else is still the same.
#[test]
fn what_all_projects_can_use_is_the_same() {
    let place = Place::with_workspace("downloaded");
    let registry = "home/cargo/registry/src/here";
    fs::create_dir_all(place.folder.join("home/cargo/registry/src")).expect("a folder");
    fs::rename(place.work().join("vendor"), place.folder.join(registry)).expect("a folder");
    place.change("work/.cargo/config.toml", "\"vendor\"", &format!("{:?}", place.folder.join(registry)));
    // What this finds is for programs at run time too.
    let search = "cargo::rustc-link-search=/opt/of-one\\ncargo::rustc-link-search={out}";
    place.change(&format!("{registry}/one/build.rs"), "cargo::rustc-link-search=/opt/of-one", search);
    let both = compare(place, "work", &["build", "--workspace", "--all-targets"]);
    assert_eq!(both.run("my-app"), format!("my-app {COLOR}"));

    let (place, work) = (&both.place, both.place.work());
    let common = |build: &Build, commands: &Commands| -> Vec<String> {
        let all = build.graph.order().into_iter().filter(|unit| commands.is_common(*unit));
        let named = |unit| {
            let Unit { target, mode, .. } = build.graph.unit(unit);
            format!("{} {:?} {mode:?}", build.package(unit).name, target.kind)
        };
        all.map(named).collect::<BTreeSet<_>>().into_iter().collect()
    };
    let mut commands = Commands::new(&both.build, &place.environment, &both.folders, 4);
    let (one, three) = (["one Library Build", "one Script Build", "one Script RunScript"], "three Library Build");
    assert_eq!(common(&both.build, &commands), [&one[..], &[three]].concat());

    // What needs something that the project has for itself is for the project too. Only the script is not touched by this.
    for unit in both.build.graph.order() {
        if both.build.graph.unit(unit).mode == Mode::RunScript {
            commands.keep_apart(unit);
        }
        commands.follow(unit);
    }
    assert_eq!(common(&both.build, &commands), ["one Script Build"]);

    let asked = |arguments: &[&str]| {
        let build = place.find(&work, arguments, None).expect("a build");
        common(&build, &Commands::new(&build, &place.environment, &both.folders, 4))
    };
    // The user wants to have this one, so it is a part of the project.
    assert_eq!(asked(&["build", "-p", "three"]), one);
    // `two` is patched, and somebody can change it.
    place.change(&format!("{registry}/three/Cargo.toml"), "one = \"1\"", "one = \"1\"\ntwo = \"1\"");
    assert_eq!(asked(&["build"]), one);
}

#[test]
fn an_optimized_build_is_the_same() {
    let both = compare(Place::with_workspace("release"), "work", &["build", "--release", "--workspace"]);
    assert_eq!(both.run("my-app"), format!("my-app {COLOR}"));
}

#[test]
fn a_profile_of_their_own_is_the_same() {
    let arguments = ["build", "-p", "my-app", "--no-default-features", "--profile", "fast"];
    let both = compare(Place::with_workspace("fast"), "work", &arguments);
    assert_eq!(both.run("my-app"), "my-app 7 1 22 unix fast 2 2 with \"quotes\" and é\n");
    compare(Place::with_workspace("no-lto"), "work", &["build", "--workspace", "--profile", "plain"]);
}

#[test]
fn a_check_is_the_same() {
    let both = compare(Place::with_workspace("check"), "work", &["check", "--workspace"]);
    assert!(both.count(Mode::Check) >= 10 && both.count(Mode::Build) >= 4, "{:?}", both.build.graph.units.len());
}

#[test]
fn tests_start_the_same() {
    let arguments = ["test", "--workspace", "--", "--test-threads", "2", "--color=never"];
    let both = compare(Place::with_workspace("tests"), "work", &arguments);
    let count = |mode: Mode| both.build.graph.roots_for(mode).count();
    assert!(count(Mode::Test) >= 15 && count(Mode::DocTest) >= 5, "{} {}", count(Mode::Test), count(Mode::DocTest));
    assert_eq!(both.starts, count(Mode::Test) + count(Mode::DocTest));
}

#[test]
fn some_tests_start_the_same() {
    let arguments = ["test", "-p", "my-app", "--features", "extra", "-q", "it", "--", "--nocapture", "-"];
    let both = compare(Place::with_workspace("some-tests"), "work", &arguments);
    assert_eq!(both.starts, both.build.graph.roots_for(Mode::Test).count(), "with a name there are no examples");
    let arguments = ["test", "--release", "--doc", "-q", "-p", "my-app", "-p", "lib-b", "-p", "macros", "my name"];
    let both = compare(Place::with_workspace("doc-tests"), "work/app", &arguments);
    assert_eq!(both.starts, 3);
    // Only rustc and rustdoc get to know the folder that the script names, and not the tests.
    assert_eq!(compare(Place::with("own-folder", OWN_FOLDER), "work", &["test"]).starts, 2);
    // Cargo itself cannot build the tests of the shared library.
    compare(Place::with("shared-tests", SHARED), "work", &["test"]);
}

/// A profile has another name for tests. What it says is the same, so nothing has to be built twice.
#[test]
fn a_test_needs_what_a_build_makes() {
    let place = Place::with("names", SHARED);
    // This one starts the program.
    place.write("work/tests/all.rs", "");
    let names = |arguments: &[&str]| {
        let build = place.find(&place.work(), arguments, None).expect("a build");
        let folders = folders(&build, &place.folder.join("output"));
        let commands = Commands::new(&build, &place.environment, &folders, 4);
        let units =
            (0..).zip(&build.graph.units).filter(|(_, unit)| matches!(unit.mode, Mode::Build | Mode::RunScript));
        units.map(|(unit, _)| commands.unique_name(unit)).collect::<BTreeSet<_>>()
    };
    let (built, tested) = (names(&["build"]), names(&["test"]));
    assert!(built.len() > 4 && built.is_subset(&tested), "{built:?} {tested:?}");
    let other = names(&["build", "--release"]);
    assert!(other.is_disjoint(&built), "{built:?} {other:?}");
}

#[test]
fn a_program_starts_the_same() {
    let arguments = ["run", "--bin", "my-app", "--release", "a b", "--release", "--", "-q", "", "é'"];
    let both = compare(Place::with_workspace("run"), "work/app", &arguments);
    assert_eq!(both.starts, 1);
    let arguments = ["run", "-p", "my-app", "--example=show", "--profile", "plain", "--", "--", "-"];
    compare(Place::with_workspace("run-example"), "work/crates", &arguments);
    compare(Place::with("run-shared", SHARED), "work", &["run"]);
}

#[test]
fn another_platform_is_the_same() {
    let place = Place::with_workspace("platform");
    let host = place.find(&place.work(), &["build"], None).expect("a build").platforms[0].triple.clone();
    let both = compare(place, "work/app", &["build", "--target", &host, "--features", "extra"]);
    assert_eq!(both.run("second-tool"), "second-tool 17 1 22 unix three b fast 2 2 with \"quotes\" and é\n");
    let arguments = ["test", "--target", &host, "--features", "extra"];
    compare(Place::with_workspace("platform-tests"), "work/app", &arguments);
}

#[test]
fn configured_flags_and_variables_are_the_same() {
    let mut place = Place::with_workspace("configured");
    place.write(
        "home/cargo/config.toml",
        "[build]\nrustflags = [\"--cfg\", \"never\"]\n[env]\nOF_HOME = \"1\"\nPATH = \"not this one\"\nCARGO_PKG_NAME = \"nor this\"\n\
         [target.'cfg(unix)']\nrustflags = [\"--cfg\", \"of_home\"]\n",
    );
    place.write(
        ".cargo/config.toml",
        "include = [{ path = \"more.toml\", optional = true }]\n[env]\nFORCED = { value = \"x\", force = true }\n\
         OWN = \"1\"\nNEAR = { value = \"a/b\", relative = true }\n[target.'cfg(unix)']\nlinker = \"tools/own-cc\"\n\
         [target.'cfg(not(windows))']\nrustflags = \"--cfg of_place\"\n[target.'cfg(windows)']\nrustflags = [\"--wrong\"]\n",
    );
    place.write(".cargo/more.toml", "[env]\nOF_HOME = \"2\"\nOWN = \"2\"\n");
    place.program("tools/own-cc", b"#!/bin/sh\nexec cc \"$@\"\n");
    place.environment.insert("FORCED".into(), "y".into());
    place.environment.insert("RUSTDOCFLAGS".into(), "--cfg  of_docs".into());
    let both = compare(place, "work", &["test"]);
    assert_eq!(both.build.platforms[0].flags, ["--cfg", "of_place", "--cfg", "of_home"]);

    let mut place = Place::with_workspace("flags");
    place.environment.insert("RUSTFLAGS".into(), " -C  target-cpu=native --cfg=mine".into());
    let both = compare(place, "work", &["build", "--workspace"]);
    assert_eq!(both.build.platforms[0].flags, ["-C", "target-cpu=native", "--cfg=mine"]);
}

#[test]
fn only_programs_wait_for_machine_code() {
    let place = Place::with("waits", SHARED);
    place.write("work/twice/src/lib.rs", "pub const MORE: bool = third::IT;");
    place.write(
        "work/twice/Cargo.toml",
        "[package]\nname = \"twice\"\n[features]\nmore = []\n[dependencies]\nthird = { path = \"../third\" }\n",
    );
    place.write("work/third/src/lib.rs", "pub const IT: bool = true;");
    place.write("work/third/Cargo.toml", "[package]\nname = \"third\"\n");
    place.write("work/tests/all.rs", "");
    let build = place.find(&place.work(), &["build", "--all-targets"], None).expect("a build");
    let folders = folders(&build, &place.folder.join("output"));
    let commands = Commands::new(&build, &place.environment, &folders, 4);
    // Names and not numbers, without what is there twice.
    let waits = |name: &str, kind: Kind| {
        let is_it = |unit: &u32| {
            let Unit { target, mode, .. } = build.graph.unit(*unit);
            target.name == name && target.kind == kind && *mode != Mode::RunScript
        };
        let unit = build.graph.order().into_iter().find(is_it).expect("a unit");
        let waits = commands.waits_for(unit).into_iter();
        let name = |need: u32| {
            let Unit { target, mode, .. } = build.graph.unit(need);
            let end = if *mode == Mode::RunScript { " runs" } else { "" };
            format!("{}{end}", target.name)
        };
        waits.map(|(need, part)| (name(need), part)).collect::<BTreeSet<_>>()
    };
    let (some, all) = (Part::Metadata, Part::Everything);
    let named = |list: &[(&str, Part)]| list.iter().map(|(name, part)| ((*name).to_owned(), *part)).collect();
    assert_eq!(waits("twice", Kind::Library), named(&[("third", some)]));
    // A shared library is linked, and so is a program, also with what its libraries need.
    let of_program = [
        ("build-script-build", all),
        ("build-script-build runs", all),
        ("shared", all),
        ("third", all),
        ("twice", all),
    ];
    assert_eq!(waits("uses", Kind::Program), named(&of_program));
    assert_eq!(waits("build-script-build", Kind::Script), named(&of_program[2..]));
    // It starts the program `uses`, but not while it is compiled.
    assert_eq!(waits("all", Kind::Test), named(&of_program));
}

#[test]
fn results_go_where_cargo_puts_them() {
    let mut place = Place::with_workspace("results");
    let compare = |place: &Place, end: &str| {
        for folder in ["work", "work/app"] {
            let folder = place.folder.join(folder);
            let said = place.cargo(&folder, &["metadata", "--no-deps", "--offline", "--format-version", "1"], &[]);
            let said = String::from_utf8(said.stdout).expect("UTF-8");
            let said = json::read(&said).expect("JSON");
            let setting = place.setting(&folder, &["build"]).expect("a setting");
            assert_eq!(said.at(&["target_directory"]).and_then(Value::text), setting.target.to_str());
            assert!(setting.target.ends_with(end), "{setting:?}");
        }
    };
    compare(&place, "work/target");
    place.write("home/cargo/config.toml", "[build]\ntarget-dir = \"far\"\njobs = 3\n");
    compare(&place, "home/far");
    place.write(".cargo/config.toml", "[build]\ntarget-dir = \"near/results\"\n");
    compare(&place, "near/results");
    place.environment.insert("CARGO_BUILD_TARGET_DIR".into(), "of-build".into());
    compare(&place, "of-build");
    place.environment.insert("CARGO_TARGET_DIR".into(), "../of-all".into());
    compare(&place, "../of-all");

    let setting = |arguments: &[&str]| place.setting(&place.work(), &[&["build"], arguments].concat());
    assert!(setting(&["--target-dir", "named"]).is_ok_and(|setting| setting.target == place.work().join("named")));
    let jobs = |arguments: &[&str]| setting(arguments).map(|setting| setting.jobs);
    let all = jobs(&["-j", "default"]).expect("a number");
    assert!(all > 0);
    assert_eq!((jobs(&[]), jobs(&["-j2"]), jobs(&["--jobs=-1000000"])), (Ok(3), Ok(2), Ok(1)));
    assert!(jobs(&["-j0"]).is_err() && jobs(&["-j", "many"]).is_err());
    place.environment.insert("CARGO_TARGET_DIR".into(), String::new());
    assert!(place.setting(&place.work(), &["build"]).is_err(), "Cargo refuses an empty name");
}

#[test]
fn each_profile_has_the_folder_that_cargo_gives_it() {
    let files = [("Cargo.toml", "[package]\nname = \"one\"\n[profile.own]\ninherits = \"dev\"\n"), ("src/lib.rs", "")];
    let place = Place::with("profiles", &files);
    for profile in ["dev", "test", "release", "bench", "own"] {
        let arguments = ["build", "--offline", "--profile", profile, "--target-dir", profile];
        let output = place.cargo(&place.work(), &arguments, &[]);
        assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
        let setting = place.setting(&place.work(), &arguments).expect("a setting");
        let folders = fs::read_dir(&setting.target).expect("the folder for results").flatten();
        let folders: Vec<_> = folders.filter(|entry| entry.path().is_dir()).map(|entry| entry.file_name()).collect();
        assert_eq!(folders, [setting.profile_folder()], "{profile}");
    }
    // The configuration can name one for all commands that do not.
    let mut place = place;
    let of = |place: &Place, arguments: &[&str]| place.setting(&place.work(), arguments).expect("a setting").profile;
    assert_eq!([of(&place, &["run"]), of(&place, &["test"])], ["dev", "test"]);
    place.write("work/.cargo/config.toml", "[build]\nprofile = \"own\"\n");
    assert_eq!([of(&place, &["run"]), of(&place, &["test"]), of(&place, &["build", "-r"])], ["own", "own", "release"]);
    place.environment.insert("CARGO_BUILD_PROFILE".into(), "bench".into());
    for (arguments, folder) in
        [(&["build", "--offline"][..], "release"), (&["test", "--offline", "--no-run"], "release")]
    {
        let target = format!("of-{}", arguments[0]);
        let arguments = [arguments, &["--target-dir", &target]].concat();
        let output = place.cargo(&place.work(), &arguments, &[]);
        assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
        let setting = place.setting(&place.work(), &arguments).expect("a setting");
        assert_eq!((setting.profile.as_str(), setting.profile_folder()), ("bench", folder));
        assert!(setting.target.join(folder).is_dir(), "{}", String::from_utf8_lossy(&output.stderr));
    }
}

#[test]
fn shared_libraries_are_the_same() {
    let both = compare(Place::with("shared", SHARED), "work", &["build"]);
    assert_eq!(both.run("uses"), "5 true 5 false\n");
    // Here the library is what was asked for.
    compare(Place::with("shared-itself", SHARED), "work", &["build", "-p", "shared"]);
}
