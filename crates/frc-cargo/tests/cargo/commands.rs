//! Our command lines against Cargo's. Cargo builds a workspace, and so do we, one command after the other. Both start rustc
//! through a program that writes down the folder, the arguments and the variables. The build scripts write down theirs
//! themselves. In the end each run of Cargo has to be one of ours, with nothing different but the names of folders.

use crate::calls::{self, Call, Calls};
use crate::place::{Place, SHARED};
use frc_cargo::Build;
use frc_cargo::command::{Command, Commands, FileKind};
use frc_cargo::graph::Mode;
use frc_cargo::script::Said;
use std::collections::BTreeMap;
use std::fs;
use std::os::unix::fs::PermissionsExt as _;
use std::path::{Path, PathBuf};
use std::process;

/// What both did.
struct Both {
    place: Place,
    build: Build,
    /// Where our results are.
    output: PathBuf,
}

/// Builds with Cargo and with our commands, and compares them.
fn compare(place: Place, folder: &str, arguments: &[&str]) -> Both {
    let folder = place.folder.join(folder);
    let recorder = calls::recorder(&place);
    let arguments: Vec<&str> = arguments.iter().copied().chain(["-j", "4"]).collect();

    let (cargo_records, target) = (place.folder.join("theirs"), place.folder.join("target"));
    fs::create_dir_all(&cargo_records).expect("a folder");
    let text = |path: &Path| path.to_str().expect("UTF-8").to_owned();
    let more = [("RUSTC_WRAPPER", text(&recorder)), ("RECORDS", text(&cargo_records))];
    let more = more.each_ref().map(|(name, value)| (*name, value.as_str()));
    let to_target = ["--target-dir", target.to_str().expect("UTF-8")];
    let said = place.cargo(&folder, &[&arguments[..], &to_target].concat(), &more);
    assert!(said.status.success(), "{arguments:?}: {}", String::from_utf8_lossy(&said.stderr));

    let build = place.find(&folder, &arguments, None);
    let build = build.unwrap_or_else(|problem| panic!("{arguments:?}: {problem}")); // ubs:ignore - the test fails
    let (records, output) = (place.folder.join("ours"), place.folder.join("output"));
    fs::create_dir_all(&records).expect("a folder");
    let commands = Commands::new(&build, &place.environment, &output, 4);
    let (mut ours, mut theirs) = both_empty(&build, &output, &target);
    let mut said: BTreeMap<u32, Said> = BTreeMap::new();
    for unit in build.graph.order() {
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
    calls::add_cargo(&mut theirs, &cargo_records, &target);
    calls::compare(ours, theirs).unwrap_or_else(|why| panic!("{arguments:?}: {why}")); // ubs:ignore - the test fails
    Both { place, build, output }
}

/// Our calls and Cargo's before there are any, with names for what both make besides the results of each call. Ours is in
/// `output`, and Cargo's in `target`.
pub fn both_empty(build: &Build, output: &Path, target: &Path) -> (Calls, Calls) {
    let (mut ours, mut theirs) = (Calls::new(output), Calls::new(target));
    ours.name(output, "<out>");
    let profile = match build.graph.unit(build.graph.roots[0]).profile.name.as_str() {
        "dev" | "test" => "debug",
        "bench" => "release",
        other => other,
    };
    for triple in build.platforms.iter().skip(1).map(|platform| platform.triple.as_str()).chain([""]) {
        theirs.name(&target.join(triple).join(profile), "<out>");
        theirs.name(&target.join(triple).join("tmp"), "<out>/tmp");
    }
    (ours, theirs)
}

/// Starts one of our commands. Gives what it was started with, and what it printed.
fn carry_out(command: &Command, place: &Place, out: &Path, recorder: &Path, records: &Path) -> (Call, Vec<u8>) {
    fs::create_dir_all(out).expect("a folder");
    let is_script = !command.program.ends_with("rustc");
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
        let commands = Commands::new(&self.build, &self.place.environment, &self.output, 4);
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
fn another_platform_is_the_same() {
    let place = Place::with_workspace("platform");
    let host = place.find(&place.work(), &["build"], None).expect("a build").platforms[0].triple.clone();
    let both = compare(place, "work/app", &["build", "--target", &host, "--features", "extra"]);
    assert_eq!(both.run("second-tool"), "second-tool 17 1 22 unix three b fast 2 2 with \"quotes\" and é\n");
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
    place.write("tools/own-cc", "#!/bin/sh\nexec cc \"$@\"\n");
    fs::set_permissions(place.folder.join("tools/own-cc"), fs::Permissions::from_mode(0o755)).expect("a program");
    place.environment.insert("FORCED".into(), "y".into());
    let both = compare(place, "work", &["build"]);
    assert_eq!(both.build.platforms[0].flags, ["--cfg", "of_place", "--cfg", "of_home"]);

    let mut place = Place::with_workspace("flags");
    place.environment.insert("RUSTFLAGS".into(), " -C  target-cpu=native --cfg=mine".into());
    let both = compare(place, "work", &["build", "--workspace"]);
    assert_eq!(both.build.platforms[0].flags, ["-C", "target-cpu=native", "--cfg=mine"]);
}

#[test]
fn shared_libraries_are_the_same() {
    let both = compare(Place::with("shared", SHARED), "work", &["build"]);
    assert_eq!(both.run("uses"), "5 true 5 false\n");
    // Here the library is what was asked for.
    compare(Place::with("shared-itself", SHARED), "work", &["build", "-p", "shared"]);
}
