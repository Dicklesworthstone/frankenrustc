//! The command line, the folder and the variables of each run of rustc and of each build script, and of the programs and
//! tests that start after a build.
//!
//! Which arguments there are, and in which order, follows Cargo at commit 09f5d233d6a3eca7f7eeae6b6d637bf81bc3c00d:
//! `src/compiler/{mod,lto,custom_build,compilation,unit,artifact,crate_type}.rs`,
//! `src/compiler/build_runner/{mod,compilation_files}.rs`, `src/compiler/job_queue/mod.rs` and
//! `src/ops/cargo_{run,test}.rs`. Cargo is available under MIT or Apache-2.0.
//!
//! Two things are our own: the folders for the results, and the hashes that keep two versions of a crate apart. Cargo's
//! arguments for the width and the links of a terminal are left out.

use crate::Build;
use crate::config::Environment;
use crate::facts::digest;
use crate::graph::{Kind, Lto, Mode, Profile, Unit};
use crate::manifest::{Package, relative};
use crate::script::{LinkFor, Said, folder_of};
use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

/// The variable in which the system looks for folders with shared libraries.
const LIBRARY_PATH: &str = if cfg!(target_os = "macos") { "DYLD_FALLBACK_LIBRARY_PATH" } else { "LD_LIBRARY_PATH" };

/// A program to start.
#[derive(Clone, Debug, PartialEq)]
pub struct Command {
    pub program: PathBuf,
    pub folder: PathBuf,
    pub arguments: Vec<String>,
    /// These are set in addition to those that we have ourselves.
    pub variables: BTreeMap<String, String>,
    /// These must not be passed on.
    pub without: Vec<&'static str>,
}

/// A file that a run of rustc makes.
#[derive(Clone, Debug, PartialEq)]
pub struct File {
    pub path: PathBuf,
    pub kind: FileKind,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FileKind {
    /// Other crates are linked with it.
    Library,
    /// What other crates have to know about it: `.rmeta`.
    Metadata,
    /// A program, or a library for others than rustc.
    Other,
}

/// How much of a unit has to be there before another one can start.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Part {
    /// What others have to know about it. rustc writes this before it makes machine code, and says so.
    Metadata,
    Everything,
}

/// Where the results of a build go.
#[derive(Clone, Debug, PartialEq)]
pub struct Folders {
    /// For everything that only builds need. Nobody else may use it.
    pub units: PathBuf,
    /// For units that all projects can have in common, if there is such a folder. See [`Commands::is_common`].
    pub common: Option<PathBuf>,
    /// Cargo's folder for all results: `target`. What people want to have goes to the same places as with Cargo.
    pub target: PathBuf,
    /// The name of the folder for the profile: `debug`.
    pub profile: String,
}

impl Folders {
    /// The folder with the programs for a platform. Our own has no name if the user did not name one.
    pub fn results(&self, platform: Option<&str>) -> PathBuf {
        let folder = platform.map_or_else(|| self.target.clone(), |platform| self.target.join(platform));
        folder.join(&self.profile)
    }
}

/// What rustc has to make for link-time optimization.
#[derive(Clone, Debug, PartialEq)]
enum Bitcode {
    /// Optimize everything together here, in the way that is named.
    Run(Option<String>),
    /// Not even within the crate.
    Off,
    /// Bitcode alone.
    NoObject,
    Both,
    OnlyObject,
}

/// Which build scripts have a say in a unit.
#[derive(Clone, Debug, Default)]
struct Scripts {
    /// Those of crates that end up in the same file.
    linked: Vec<u32>,
    /// Those of crates that run while this one is compiled.
    plugins: Vec<u32>,
}

/// Everything that takes the whole graph to find out.
pub struct Commands<'b> {
    build: &'b Build,
    environment: &'b Environment,
    folders: &'b Folders,
    jobs: usize,
    /// For `-C metadata`: which crate this is, without the flags of the user.
    identities: Vec<String>,
    /// For names of files and folders: the same with the flags.
    hashes: Vec<String>,
    bitcode: Vec<Bitcode>,
    scripts: Vec<Scripts>,
    /// The packages that were asked for.
    primary: BTreeSet<&'b str>,
    /// Folders with shared libraries of Rust that run while we build.
    shared: BTreeSet<PathBuf>,
    /// For `check` Cargo has no folder for results, so nothing from there is in the library path.
    is_check: bool,
    /// Which units go to [`Folders::common`].
    common: Vec<bool>,
}

impl<'b> Commands<'b> {
    pub fn new(build: &'b Build, environment: &'b Environment, folders: &'b Folders, jobs: usize) -> Commands<'b> {
        let units = &build.graph.units;
        let mut commands = Commands {
            build,
            environment,
            folders,
            jobs,
            identities: vec![String::new(); units.len()],
            hashes: vec![String::new(); units.len()],
            bitcode: lto(build),
            scripts: vec![Scripts::default(); units.len()],
            primary: build.graph.roots.iter().map(|root| build.graph.unit(*root).package.as_str()).collect(),
            shared: BTreeSet::new(),
            is_check: build.graph.roots.iter().any(|root| build.graph.unit(*root).mode == Mode::Check),
            common: vec![false; units.len()],
        };
        for unit in build.graph.order() {
            commands.name(unit);
            commands.common[unit as usize] = folders.common.is_some() && commands.can_be_common(unit);
            commands.scripts[unit as usize] = commands.scripts_of(unit);
        }
        let shared = (0..).zip(units).filter(|(_, unit)| unit.platform.is_none() && unit.target.has_type("dylib"));
        commands.shared = shared.map(|(n, _)| commands.folder(n)).collect();
        commands
    }

    fn package(&self, unit: u32) -> &'b Package {
        self.build.package(unit)
    }

    /// What build scripts get to know about the name of a profile.
    fn profile_kind(&self, unit: &Unit) -> &'static str {
        if self.build.is_release(&unit.profile.name) { "release" } else { "debug" }
    }

    /// Finds the hashes of a unit. Those of what it needs must be there already.
    fn name(&mut self, n: u32) {
        let unit = self.build.graph.unit(n);
        let package = self.package(n);
        // The same project in another folder gets the same names.
        let place = if package.is_local {
            format!("path+{}#{}@{}", relative(&package.folder, &self.build.root), package.name, package.version)
        } else {
            unit.package.clone()
        };
        let target = &unit.target;
        // `dev` and `test` are the same profile under two names. Nobody gets to know the name.
        let profile = Profile { name: self.profile_kind(unit).into(), ..unit.profile.clone() };
        let mut identity = format!(
            "frc-cargo 2\n{}\n{place}\n{:?} {} {:?}\n{:?} {:?} {}\n{:?}\n{profile:?} {:?}\n",
            self.build.version,
            target.kind,
            target.name,
            target.crate_types,
            unit.mode,
            unit.platform,
            unit.is_std,
            unit.features,
            self.bitcode[n as usize],
        );
        let mut whole = String::new();
        for need in &unit.needs {
            identity.push_str(&format!("{} {}\n", need.name, self.identities[need.unit as usize]));
            whole.push_str(&format!("{}\n", self.hashes[need.unit as usize]));
        }
        let platform = self.build.platform(unit);
        whole.push_str(&format!("{:?} {:?}\n{identity}", platform.flags, platform.linker));
        let short = |text: &str| digest(text.as_bytes())[..16].to_owned();
        self.identities[n as usize] = short(&identity);
        self.hashes[n as usize] = short(&whole);
    }

    /// A name for a unit that no other one has: `regex-0123456789abcdef`.
    pub fn unique_name(&self, unit: u32) -> String {
        format!("{}-{}", self.package(unit).name, self.hashes[unit as usize])
    }

    /// The folder for the results of a unit. For a build script that runs it is `OUT_DIR`.
    pub fn folder(&self, unit: u32) -> PathBuf {
        self.home(unit).join("units").join(self.unique_name(unit))
    }

    /// The folder in which everything about a unit is: that of the project, or the one for all projects.
    pub fn home(&self, unit: u32) -> &'b Path {
        let common = self.folders.common.as_ref().filter(|_| self.is_common(unit));
        common.unwrap_or(&self.folders.units)
    }

    /// Whether the results of a unit are those of all projects. They are if Cargo has downloaded its package, the command does
    /// not name it, and the same is true for everything that it needs: what is there contains the names of folders.
    pub fn is_common(&self, unit: u32) -> bool {
        self.common[unit as usize]
    }

    /// Those of what the unit needs must be known already.
    fn can_be_common(&self, n: u32) -> bool {
        let unit = self.build.graph.unit(n);
        // Folders with shared libraries of Rust are in the commands of everybody.
        let is_usual =
            matches!(unit.mode, Mode::Build | Mode::Check | Mode::RunScript) && !unit.target.has_type("dylib");
        let is_named = self.primary.contains(unit.package.as_str());
        let is_downloaded = self.package(n).is_downloaded && !unit.is_std;
        is_usual && is_downloaded && !is_named && unit.needs.iter().all(|need| self.is_common(need.unit))
    }

    /// Gives a unit to the project, because something else has its place in the folder for all.
    pub fn keep_apart(&mut self, unit: u32) {
        self.common[unit as usize] = false;
    }

    /// Gives a unit to the project if one that it needs belongs there. It must be known where those are.
    pub fn follow(&mut self, unit: u32) {
        let is_common = self.build.graph.unit(unit).needs.iter().all(|need| self.is_common(need.unit));
        self.common[unit as usize] &= is_common;
    }

    /// The results of a unit that people want to have, and where each has to be for them.
    pub fn published(&self, n: u32) -> Result<Vec<(PathBuf, PathBuf)>, String> {
        let unit = self.build.graph.unit(n);
        let target = &unit.target;
        let mut folder = self.folders.results(unit.platform.as_deref());
        if unit.mode == Mode::Test {
            // Tests look for other files by the place of their own program.
            folder.extend(["build", &self.package(n).name, &self.hashes[n as usize], "out"]);
            let seen = |path: PathBuf| {
                let place = folder.join(path.file_name().unwrap_or_default());
                (path, place)
            };
            return Ok(self.files(n)?.into_iter().map(|file| seen(file.path)).collect());
        }
        if unit.mode != Mode::Build || target.kind == Kind::Script {
            return Ok(Vec::new());
        }
        if target.kind == Kind::Example {
            folder.push("examples");
        }
        let is_root = self.build.graph.roots.contains(&n);
        let mut found = Vec::new();
        for (crate_type, file) in target.crate_types.iter().zip(self.files(n)?) {
            // Programs and shared libraries of Rust are always wanted. Libraries for rustc are of no use without the others.
            let is_wanted = match crate_type.as_str() {
                "lib" | "rlib" => false,
                "dylib" => true,
                _ => is_root || target.kind == Kind::Program,
            };
            if is_wanted {
                let (before, after) = self.build.platform(unit).name_of(crate_type)?;
                let name = if crate_type == "bin" { target.name.clone() } else { target.crate_name() };
                found.push((file.path, folder.join(format!("{before}{name}{after}"))));
            }
        }
        Ok(found)
    }

    /// What the names of the files of a unit have in common: `regex-0123456789abcdef`.
    fn stem(&self, n: u32) -> String {
        let unit = self.build.graph.unit(n);
        let hash = if has_hash(unit) { format!("-{}", self.hashes[n as usize]) } else { String::new() };
        unit.target.crate_name() + &hash
    }

    /// The file in which rustc says what it has read for a unit.
    pub fn sources(&self, n: u32) -> PathBuf {
        self.folder(n).join(self.stem(n) + ".d")
    }

    /// The files that rustc makes for a unit.
    pub fn files(&self, n: u32) -> Result<Vec<File>, String> {
        let unit = self.build.graph.unit(n);
        let folder = self.folder(n);
        let name = self.stem(n);
        let metadata = File { path: folder.join(format!("lib{name}.rmeta")), kind: FileKind::Metadata };
        if unit.mode == Mode::Check {
            return Ok(vec![metadata]);
        }
        let types = if unit.mode == Mode::Test {
            vec!["bin"]
        } else {
            unit.target.crate_types.iter().map(String::as_str).collect()
        };
        let mut files = Vec::new();
        for crate_type in types {
            let (before, after) = self.build.platform(unit).name_of(crate_type)?;
            let kind = if is_linkable(crate_type) { FileKind::Library } else { FileKind::Other };
            files.push(File { path: folder.join(format!("{before}{name}{after}")), kind });
        }
        let is_split = self.build.is_nightly && can_split(unit);
        if is_split || !needs_objects(unit) {
            files.push(metadata);
        }
        Ok(files)
    }

    /// What has to be there before a unit can start, by number. The rules are those of `src/compiler/job_queue/mod.rs`.
    pub fn waits_for(&self, n: u32) -> Vec<(u32, Part)> {
        let graph = &self.build.graph;
        let unit = graph.unit(n);
        // Tests start the programs of their package. To compile them, nobody has to have the programs.
        let is_used = |need: &u32| !matches!(graph.unit(*need).target.kind, Kind::Program | Kind::Test);
        let mut found: BTreeMap<u32, Part> = BTreeMap::new();
        let mut open = Vec::new();
        for need in unit.needs.iter().map(|need| need.unit).filter(is_used) {
            let part = if only_metadata(unit, graph.unit(need)) { Part::Metadata } else { Part::Everything };
            found.insert(need, part);
            open.push(need);
        }
        // What it needs may have started with less. The linker takes all of it.
        while let Some(next) = open.pop().filter(|_| needs_objects(unit)) {
            for need in graph.unit(next).needs.iter().map(|need| need.unit) {
                if found.insert(need, Part::Everything).is_none() {
                    open.push(need);
                }
            }
        }
        found.into_iter().collect()
    }

    /// The scripts whose words count for a unit. Those of what it needs must be there already.
    fn scripts_of(&self, n: u32) -> Scripts {
        let unit = self.build.graph.unit(n);
        let mut scripts = Scripts::default();
        if unit.target.kind != Kind::Script {
            scripts.linked.extend(self.own_scripts(n));
        }
        let mut needs: Vec<u32> = unit.needs.iter().map(|need| need.unit).collect();
        needs.sort_by(|a, b| self.compare(*a, *b));
        for need in needs {
            let target = &self.build.graph.unit(need).target;
            let theirs = &self.scripts[need as usize].linked;
            if target.is_for_host() {
                scripts.plugins.extend(theirs);
            } else if target.is_linkable() {
                for script in theirs {
                    if !scripts.linked.contains(script) {
                        scripts.linked.push(*script);
                    }
                }
            }
        }
        scripts
    }

    /// The runs of build scripts of the package itself.
    fn own_scripts(&self, n: u32) -> impl Iterator<Item = u32> {
        let unit = self.build.graph.unit(n);
        let needs = unit.needs.iter().map(|need| (need.unit, self.build.graph.unit(need.unit)));
        needs.filter(|(_, other)| other.mode == Mode::RunScript && other.package == unit.package).map(|(n, _)| n)
    }

    /// The order of packages: by name, version and origin.
    fn compare(&self, a: u32, b: u32) -> Ordering {
        let (one, other) = (self.package(a), self.package(b));
        let origin = |unit: u32| &self.build.graph.unit(unit).package;
        let by_version = || compare_versions(&one.version, &other.version);
        one.name.cmp(&other.name).then_with(by_version).then_with(|| origin(a).cmp(origin(b)))
    }

    /// The command for a unit. `said` knows what the build scripts have printed that it needs.
    pub fn command<'s>(&self, unit: u32, said: impl Fn(u32) -> Option<&'s Said>) -> Result<Command, String> {
        let said = known(said);
        match self.build.graph.unit(unit).mode {
            Mode::RunScript => self.script(unit, said),
            Mode::Doc | Mode::DocTest => Err("nobody builds documentation".into()),
            _ => self.rustc(unit, said),
        }
    }

    /// How rustc and rustdoc name the source of a unit, and the folder in which they start.
    fn source(&self, n: u32) -> (&Path, &Path) {
        let (source, package, root) = (&self.build.graph.unit(n).target.source, self.package(n), &self.build.root);
        match source.strip_prefix(root) {
            Ok(source) if package.is_local => (source, root),
            _ => (source, &package.folder),
        }
    }

    /// Variables that tell the tests of a package where its programs are.
    fn programs(&self, n: u32, variables: &mut BTreeMap<String, String>) {
        let unit = self.build.graph.unit(n);
        if let Kind::Test | Kind::Bench = unit.target.kind {
            let programs = self.folders.results(unit.platform.as_deref());
            for name in self.package(n).names(Kind::Program) {
                variables.insert(format!("CARGO_BIN_EXE_{name}"), text(&programs.join(name)));
            }
        }
    }

    fn rustc<'s>(&self, n: u32, said: impl Fn(u32) -> Result<&'s Said, String>) -> Result<Command, String> {
        let unit = self.build.graph.unit(n);
        let package = self.package(n);
        let target = &unit.target;
        let (source, folder) = self.source(n);
        let mut arguments = Arguments::default();
        self.base(n, source, &mut arguments)?;
        self.needs(n, &mut arguments)?;
        if !package.is_local || unit.is_std {
            arguments.pair("--cap-lints", "allow");
        }
        arguments.0.extend(self.build.platform(unit).flags.iter().cloned());
        if target.kind == Kind::Library && unit.mode == Mode::Test {
            arguments.one("-Adead_code_pub_in_binary");
        }
        arguments.one("--force-warn=unused_crate_dependencies");

        let mut variables = self.variables(package);
        if target.is_program() {
            variables.insert("CARGO_BIN_NAME".into(), target.name.clone());
        }
        variables.insert("CARGO_CRATE_NAME".into(), target.crate_name());
        if self.primary.contains(unit.package.as_str()) {
            variables.insert("CARGO_PRIMARY_PACKAGE".into(), "1".into());
        }
        if let Kind::Test | Kind::Bench = target.kind {
            variables.insert("CARGO_TARGET_TMPDIR".into(), text(&self.folders.units.join("tmp")));
            self.programs(n, &mut variables);
        }
        if let Some(script) = unit.needs.iter().find(|need| self.build.graph.unit(need.unit).mode == Mode::RunScript) {
            variables.insert("OUT_DIR".into(), text(&self.folder(script.unit)));
        }

        // What the build scripts want.
        let scripts = &self.scripts[n as usize];
        self.add_native(n, scripts, &said, &mut arguments)?;
        variables
            .insert(LIBRARY_PATH.into(), self.library_path(self.shared.iter().cloned().collect(), scripts, &said)?);
        for script in self.own_scripts(n) {
            let said = said(script)?;
            said.cfgs.iter().for_each(|cfg| arguments.pair("--cfg", cfg));
            said.check_cfgs.iter().for_each(|cfg| arguments.pair("--check-cfg", cfg));
            variables.extend(said.variables.iter().cloned());
        }
        let program = self.build.rustc.clone();
        Ok(Command { program, folder: folder.to_owned(), arguments: arguments.0, variables, without: Vec::new() })
    }

    /// How `cargo run` starts a program for a user who is in `folder`. `arguments` are theirs.
    pub fn run<'s>(
        &self,
        n: u32,
        said: impl Fn(u32) -> Option<&'s Said>,
        arguments: &[String],
        folder: &Path,
    ) -> Result<Command, String> {
        let mut command = self.start(n, said, arguments, false)?;
        // The program can see how it was called.
        if let Ok(program) = command.program.strip_prefix(folder) {
            let is_here = program.parent() == Some(Path::new(""));
            command.program = if is_here { Path::new(".").join(program) } else { program.to_owned() };
        }
        command.folder = folder.to_owned();
        Ok(command)
    }

    /// How `cargo test` starts a test. `arguments` are those of the user.
    pub fn start<'s>(
        &self,
        n: u32,
        said: impl Fn(u32) -> Option<&'s Said>,
        arguments: &[String],
        is_quiet: bool,
    ) -> Result<Command, String> {
        let said = known(said);
        let unit = self.build.graph.unit(n);
        let platform = self.build.platform(unit);
        if let Some(runner) = &platform.runner {
            return Err(format!("the configuration names `{runner}` for starting programs"));
        }
        let program = self.published(n)?.into_iter().next().ok_or("there is no program to start")?.1;
        let mut folders = self.native_folders(unit.platform.as_deref(), &said)?;
        folders.push(self.folders.results(unit.platform.as_deref()));
        folders.extend(self.shared_for(unit.platform.as_deref()));
        folders.push(platform.libraries.clone());
        let mut variables = self.surroundings(n, folders, &said)?;
        self.programs(n, &mut variables);
        let mut arguments = arguments.to_vec();
        if unit.mode == Mode::Test && is_quiet && self.package(n).has_harness(&unit.target) {
            arguments.push("--quiet".into());
        }
        let folder = self.package(n).folder.clone();
        Ok(Command { program, folder, arguments, variables, without: Vec::new() })
    }

    /// How `cargo test` has rustdoc compile and run the examples in the documentation of a library. `arguments` are those of
    /// the user, for the tests, and `color` is `always`, `never` or `auto`.
    pub fn doc_test<'s>(
        &self,
        n: u32,
        said: impl Fn(u32) -> Option<&'s Said>,
        arguments: &[String],
        is_quiet: bool,
        color: &str,
    ) -> Result<Command, String> {
        let said = known(said);
        let unit = self.build.graph.unit(n);
        let platform = self.build.platform(unit);
        if let Some(runner) = &platform.runner {
            return Err(format!("the configuration names `{runner}` for starting programs"));
        }
        let (package, target) = (self.package(n), &unit.target);
        let (source, folder) = self.source(n);
        let of_tests = arguments;
        let mut arguments = Arguments::default();
        arguments.one(&format!("--edition={}", target.edition));
        target.crate_types.iter().for_each(|name| arguments.pair("--crate-type", name));
        arguments.pair("--color", color);
        arguments.pair("--crate-name", &target.crate_name());
        arguments.one("--test");
        arguments.one(&text(source));
        arguments.pair("--test-run-directory", &text(&package.folder));
        if let Some(name) = &unit.platform {
            arguments.pair("--target", name);
        }
        if let Some(linker) = &platform.linker {
            arguments.codegen(&format!("linker={linker}"));
        }
        if unit.profile.panic != "unwind" {
            arguments.codegen(&format!("panic={}", unit.profile.panic));
        }
        self.all_native(&said)?.iter().for_each(|folder| arguments.pair("-L", folder));
        of_tests.iter().for_each(|argument| arguments.pair("--test-args", argument));
        if is_quiet {
            arguments.pair("--test-args", "--quiet");
        }
        arguments.0.extend(package.lints.iter().cloned());
        let has_options = self.externs(n, &mut arguments)?;
        self.search_indirect(n, &mut arguments);
        self.add_lto(n, &mut arguments);
        self.add_features(n, &mut arguments);
        for script in self.own_scripts(n) {
            let said = said(script)?;
            said.cfgs.iter().for_each(|cfg| arguments.pair("--cfg", cfg));
            said.check_cfgs.iter().for_each(|cfg| arguments.pair("--check-cfg", cfg));
            let wanted = said.link_args.iter().filter(|(end, _)| end.applies_to(target, unit.mode));
            wanted.for_each(|(_, argument)| arguments.codegen(&format!("link-arg={argument}")));
        }
        arguments.0.extend(platform.doc_flags.iter().cloned());
        arguments.pair("--error-format", "human");
        if has_options {
            arguments.one("-Zunstable-options");
        }

        // It also starts what it has compiled, so it gets the folders that tests get. Cargo takes them from our own platform.
        let mut folders = self.native_folders(None, &said)?;
        folders.extend(self.shared.iter().cloned());
        let mut variables = self.surroundings(n, folders, &said)?;
        variables.insert("CARGO_CRATE_NAME".into(), target.crate_name());
        if let Some(script) = self.own_scripts(n).next() {
            // A script can also name another folder for what it builds.
            let other = said(script)?.variables.iter().rfind(|(name, _)| name == "OUT_DIR");
            let folder = other.map_or_else(|| text(&self.folder(script)), |(_, folder)| folder.clone());
            variables.insert("OUT_DIR".into(), folder);
        }
        let program = self.build.rustc.with_file_name("rustdoc");
        Ok(Command { program, folder: folder.to_owned(), arguments: arguments.0, variables, without: Vec::new() })
    }

    /// The variables of a program that starts after the build. `folders` are those in which it finds shared libraries.
    fn surroundings<'s>(
        &self,
        n: u32,
        folders: Vec<PathBuf>,
        said: &impl Fn(u32) -> Result<&'s Said, String>,
    ) -> Result<BTreeMap<String, String>, String> {
        let mut variables: BTreeMap<String, String> = self.build.variables.iter().cloned().collect();
        variables.insert(LIBRARY_PATH.into(), self.library_path(folders, &Scripts::default(), said)?);
        for script in self.own_scripts(n) {
            // Only what is compiled with this folder gets to know it.
            let theirs = said(script)?.variables.iter().filter(|(name, _)| name != "OUT_DIR");
            variables.extend(theirs.cloned());
        }
        variables.extend(self.about(self.package(n)));
        Ok(variables)
    }

    /// All folders with libraries that any build script has named, as it wrote them.
    fn all_native<'s>(&self, said: &impl Fn(u32) -> Result<&'s Said, String>) -> Result<Vec<String>, String> {
        let units = (0..).zip(&self.build.graph.units);
        let scripts = units.filter(|(_, unit)| unit.mode == Mode::RunScript).map(|(n, _)| n);
        let mut folders = BTreeSet::new();
        for script in scripts {
            folders.extend(said(script)?.library_folders.iter().map(PathBuf::from));
        }
        Ok(folders.iter().map(|folder| text(folder)).collect())
    }

    /// Those of them that are inside our own folders. In any other Cargo does not look for shared libraries.
    fn native_folders<'s>(
        &self,
        platform: Option<&str>,
        said: &impl Fn(u32) -> Result<&'s Said, String>,
    ) -> Result<Vec<PathBuf>, String> {
        let units = (0..).zip(&self.build.graph.units);
        let scripts = units.filter(|(_, unit)| unit.mode == Mode::RunScript && unit.platform.as_deref() == platform);
        let ours: Vec<PathBuf> = scripts.map(|(n, _)| self.folder(n)).chain([self.folders.results(platform)]).collect();
        let folders = self.all_native(said)?;
        let folders = folders.iter().map(|folder| folder_of(folder));
        Ok(folders.filter(|folder| ours.iter().any(|own| folder.starts_with(own))).map(Path::to_owned).collect())
    }

    /// The folders with shared libraries of Rust for a platform.
    fn shared_for(&self, platform: Option<&str>) -> BTreeSet<PathBuf> {
        let units = (0..).zip(&self.build.graph.units);
        let shared = units.filter(|(_, unit)| unit.platform.as_deref() == platform && unit.target.has_type("dylib"));
        shared.map(|(n, _)| self.folder(n)).collect()
    }

    /// The arguments that depend on nothing but the unit and its package.
    fn base(&self, n: u32, source: &Path, arguments: &mut Arguments) -> Result<(), String> {
        let unit = self.build.graph.unit(n);
        let package = self.package(n);
        let platform = self.build.platform(unit);
        let (target, profile) = (&unit.target, &unit.profile);
        let is_test = unit.mode == Mode::Test;
        arguments.pair("--crate-name", &target.crate_name());
        arguments.one(&format!("--edition={}", target.edition));
        arguments.one(&text(source));
        arguments.one("--error-format=json");
        arguments.one("--json=diagnostic-rendered-ansi,artifacts,future-incompat,unused-externs-silent");
        if !is_test {
            target.crate_types.iter().for_each(|name| arguments.pair("--crate-type", name));
        }
        if unit.mode == Mode::Check {
            arguments.one("--emit=dep-info,metadata");
        } else if self.build.is_nightly && can_split(unit) {
            arguments.one("--emit=dep-info,metadata,link");
            arguments.pair("-Z", "embed-metadata=no");
        } else if self.build.is_nightly || needs_objects(unit) {
            arguments.one("--emit=dep-info,link");
        } else {
            arguments.one("--emit=dep-info,metadata,link");
        }
        let is_plugin = target.is_for_host() && target.kind != Kind::Script;
        let is_shared = !is_test && target.has_type("dylib") && !self.primary.contains(unit.package.as_str());
        if is_plugin || is_shared {
            arguments.codegen("prefer-dynamic");
        }
        let is_optimized = profile.opt_level != "0";
        if is_optimized {
            arguments.codegen(&format!("opt-level={}", profile.opt_level));
        }
        if profile.panic != "unwind" {
            arguments.codegen(&format!("panic={}", profile.panic));
        }
        if profile.panic == "immediate-abort" {
            arguments.pair("-Z", "unstable-options");
        }
        self.add_lto(n, arguments);
        if let Some(name) = &profile.codegen_backend {
            arguments.pair("-Z", &format!("codegen-backend={name}"));
        }
        if let Some(count) = profile.codegen_units {
            arguments.codegen(&format!("codegen-units={count}"));
        }
        if profile.debug != "0" {
            arguments.codegen(&format!("debuginfo={}", profile.debug));
            if let Some(split) = profile.split_debug.as_ref().filter(|split| platform.splits.contains(split)) {
                arguments.codegen(&format!("split-debuginfo={split}"));
            }
        }
        if package.is_local && !unit.is_std {
            arguments.0.extend(package.lints.iter().cloned());
        }
        arguments.0.extend(profile.rustflags.iter().cloned());
        // Only what differs from rustc's own choice for this level of optimization.
        let (assertions, overflow) = (profile.debug_assertions, profile.overflow_checks);
        if assertions == is_optimized {
            arguments.codegen(if assertions { "debug-assertions=on" } else { "debug-assertions=off" });
        }
        if assertions != overflow {
            arguments.codegen(if overflow { "overflow-checks=on" } else { "overflow-checks=off" });
        }
        if is_test && package.has_harness(target) {
            arguments.one("--test");
            if profile.panic != "unwind" {
                arguments.pair("-Z", "panic-abort-tests");
            }
        } else if is_test {
            arguments.pair("--cfg", "test");
        }
        self.add_features(n, arguments);
        arguments.codegen(&format!("metadata={}", self.identities[n as usize]));
        if has_hash(unit) {
            arguments.codegen(&format!("extra-filename=-{}", self.hashes[n as usize]));
        }
        if profile.rpath {
            arguments.codegen("rpath");
        }
        arguments.pair("--out-dir", &text(&self.folder(n)));
        if let Some(name) = &unit.platform {
            arguments.pair("--target", name);
        }
        if let Some(linker) = &platform.linker {
            arguments.codegen(&format!("linker={linker}"));
        }
        if profile.incremental {
            arguments.codegen(&format!("incremental={}", text(&self.folders.units.join("incremental"))));
        }
        if let Some(strip) = &profile.strip {
            arguments.codegen(&format!("strip={strip}"));
        }
        if unit.is_std {
            return Err("`-Zbuild-std` is not supported".into());
        }
        Ok(())
    }

    /// What a unit has to do for link-time optimization.
    fn add_lto(&self, n: u32, arguments: &mut Arguments) {
        match &self.bitcode[n as usize] {
            Bitcode::Run(None) => arguments.codegen("lto"),
            Bitcode::Run(Some(name)) => arguments.codegen(&format!("lto={name}")),
            Bitcode::Off => ["lto=off", "embed-bitcode=no"].iter().for_each(|option| arguments.codegen(option)),
            Bitcode::Both => {}
            Bitcode::NoObject => arguments.codegen("linker-plugin-lto"),
            Bitcode::OnlyObject => arguments.codegen("embed-bitcode=no"),
        }
    }

    /// The features that a unit has, and those that its package knows.
    fn add_features(&self, n: u32, arguments: &mut Arguments) {
        let quoted = |name: &String| format!("\"{name}\"");
        let features = &self.build.graph.unit(n).features;
        features.iter().for_each(|name| arguments.pair("--cfg", &format!("feature={}", quoted(name))));
        arguments.pair("--check-cfg", "cfg(docsrs,test)");
        let features: Vec<String> = self.package(n).features.iter().map(quoted).collect();
        arguments.pair("--check-cfg", &format!("cfg(feature, values({}))", features.join(", ")));
    }

    /// Where rustc finds the crates that a unit needs.
    fn needs(&self, n: u32, arguments: &mut Arguments) -> Result<(), String> {
        self.search_indirect(n, arguments);
        if self.externs(n, arguments)? {
            arguments.pair("-Z", "unstable-options");
        }
        Ok(())
    }

    /// The folders in which rustc looks for crates that nothing names.
    fn search_indirect(&self, n: u32, arguments: &mut Arguments) {
        for folder in self.indirect(n) {
            arguments.pair("-L", &format!("dependency={}", text(&folder)));
        }
    }

    /// The files of the crates that the source of a unit names. True if it takes an unstable option to say so.
    fn externs(&self, n: u32, arguments: &mut Arguments) -> Result<bool, String> {
        let unit = self.build.graph.unit(n);
        let mut has_options = false;
        for need in &unit.needs {
            let other = self.build.graph.unit(need.unit);
            if !other.target.is_linkable() || other.mode == Mode::Doc {
                continue;
            }
            let mut options = Vec::new();
            options.extend(need.no_prelude.then_some("noprelude"));
            options.extend(need.no_unused.then_some("nounused"));
            has_options |= !options.is_empty();
            let options = if options.is_empty() { String::new() } else { options.join(",") + ":" };
            let is_metadata_enough = other.mode == Mode::Check || only_metadata(unit, other);
            for file in self.files(need.unit)? {
                let is_wanted = match file.kind {
                    FileKind::Metadata => is_metadata_enough || self.build.is_nightly,
                    FileKind::Library => !is_metadata_enough,
                    FileKind::Other => false,
                };
                if is_wanted {
                    arguments.pair("--extern", &format!("{options}{}={}", need.name, text(&file.path)));
                }
            }
        }
        if unit.target.has_type("proc-macro") {
            arguments.pair("--extern", "proc_macro");
        }
        Ok(has_options)
    }

    /// The folders of crates that are only needed by what a unit needs, sorted. What a procedural macro needs is inside it.
    fn indirect(&self, n: u32) -> BTreeSet<PathBuf> {
        let graph = &self.build.graph;
        let is_script = |unit: u32| graph.unit(unit).target.kind == Kind::Script;
        let is_macro = |unit: u32| graph.unit(unit).target.has_type("proc-macro");
        let mut seen = vec![false; graph.units.len()];
        let mut is_indirect = vec![false; graph.units.len()];
        let mut open: Vec<u32> =
            graph.unit(n).needs.iter().map(|need| need.unit).filter(|need| !is_script(*need)).collect();
        while let Some(unit) = open.pop() {
            if std::mem::replace(&mut seen[unit as usize], true) || is_macro(unit) {
                continue;
            }
            for need in graph.unit(unit).needs.iter().map(|need| need.unit).filter(|need| !is_script(*need)) {
                is_indirect[need as usize] = true;
                open.push(need);
            }
        }
        (0..).zip(is_indirect).filter(|(_, is)| *is).map(|(unit, _)| self.folder(unit)).collect()
    }

    /// Folders, libraries and arguments for the linker that build scripts ask for.
    fn add_native<'s>(
        &self,
        n: u32,
        scripts: &Scripts,
        said: &impl Fn(u32) -> Result<&'s Said, String>,
        arguments: &mut Arguments,
    ) -> Result<(), String> {
        let unit = self.build.graph.unit(n);
        let mut folders = Vec::new();
        for script in &scripts.linked {
            let own = self.folder(*script);
            folders.extend(
                said(*script)?.library_folders.iter().map(|folder| (!folder_of(folder).starts_with(&own), folder)),
            );
        }
        // What scripts have built themselves comes first.
        folders.sort_by_key(|(is_elsewhere, _)| *is_elsewhere);
        folders.iter().for_each(|(_, folder)| arguments.pair("-L", folder));
        for script in &scripts.linked {
            let is_own = self.build.graph.unit(*script).package == unit.package;
            let said = said(*script)?;
            // A program gets the libraries through the library of its package.
            if is_own && (unit.target.kind == Kind::Library || !self.package(n).has_library) {
                said.libraries.iter().for_each(|name| arguments.pair("-l", name));
            }
            for (end, argument) in &said.link_args {
                if end.applies_to(&unit.target, unit.mode) && (is_own || *end == LinkFor::CLibraries) {
                    arguments.codegen(&format!("link-arg={argument}"));
                }
            }
        }
        Ok(())
    }

    /// The value of [`LIBRARY_PATH`]: some folders, what was there before, and what plugins need.
    fn library_path<'s>(
        &self,
        mut folders: Vec<PathBuf>,
        scripts: &Scripts,
        said: &impl Fn(u32) -> Result<&'s Said, String>,
    ) -> Result<String, String> {
        let before = self.environment.get(LIBRARY_PATH).filter(|before| !before.is_empty());
        let before: Vec<PathBuf> = before.into_iter().flat_map(std::env::split_paths).collect();
        let is_new = !before.starts_with(&folders);
        folders = if is_new { folders.into_iter().chain(before.iter().cloned()).collect() } else { before.clone() };
        if cfg!(target_os = "macos") && before.is_empty() {
            // The variable takes the place of these.
            folders.extend(self.environment.get("HOME").map(|home| Path::new(home).join("lib")));
            folders.extend(["/usr/local/lib".into(), "/usr/lib".into()]);
        }
        let is_empty = folders.is_empty();
        for script in scripts.plugins.iter().filter(|_| !self.is_check) {
            let theirs = said(*script)?.library_folders.iter().map(|folder| folder_of(folder));
            // Cargo looks only at what was built in its own folder for results, and so do we.
            let Folders { units, common, target, .. } = self.folders;
            let ours = |folder: &&Path| [units, target].into_iter().chain(common).any(|own| folder.starts_with(own));
            folders.extend(theirs.filter(ours).map(Path::to_owned));
        }
        if is_empty && !folders.is_empty() {
            // Cargo adds them to a list with one empty name, which stands for the folder in which the program runs.
            folders.insert(0, PathBuf::new());
        }
        Ok(folders.iter().map(|folder| text(folder)).collect::<Vec<_>>().join(":"))
    }

    /// The variables that rustc and build scripts get for a package.
    fn variables(&self, package: &Package) -> BTreeMap<String, String> {
        // Variables of the user never replace one of ours, so these come first.
        let mut variables: BTreeMap<String, String> = self.build.variables.iter().cloned().collect();
        variables.extend(self.about(package));
        variables
    }

    /// What variables say about a package.
    fn about(&self, package: &Package) -> BTreeMap<String, String> {
        let mut variables: BTreeMap<String, String> = package.variables.iter().cloned().collect();
        let version = &package.version;
        let numbers = version.split('+').next().unwrap_or(version);
        let (numbers, pre) = numbers.split_once('-').unwrap_or((numbers, ""));
        let mut numbers = numbers.split('.');
        for name in ["MAJOR", "MINOR", "PATCH"] {
            variables.insert(format!("CARGO_PKG_VERSION_{name}"), numbers.next().unwrap_or_default().to_owned());
        }
        variables.insert("CARGO_PKG_VERSION_PRE".into(), pre.to_owned());
        variables.insert("CARGO_PKG_VERSION".into(), version.clone());
        variables.insert("CARGO_PKG_NAME".into(), package.name.clone());
        variables.insert("CARGO".into(), text(&self.build.cargo));
        variables.insert("CARGO_MANIFEST_DIR".into(), text(&package.folder));
        variables.insert("CARGO_MANIFEST_PATH".into(), text(&package.folder.join("Cargo.toml")));
        variables
    }

    /// The run of a build script.
    fn script<'s>(&self, n: u32, said: impl Fn(u32) -> Result<&'s Said, String>) -> Result<Command, String> {
        let unit = self.build.graph.unit(n);
        let package = self.package(n);
        let profile = &unit.profile;
        let platform = self.build.platform(unit);
        let program = unit.needs.iter().map(|need| need.unit).find(|need| {
            let other = self.build.graph.unit(*need);
            other.mode != Mode::RunScript && other.target.kind == Kind::Script
        });
        let program = self.files(program.ok_or("a build script runs that nobody compiles")?)?;
        let mut variables = self.variables(package);
        let mut set = |name: &str, value: String| variables.insert(name.to_owned(), value);
        set("OUT_DIR", text(&self.folder(n)));
        set("NUM_JOBS", self.jobs.to_string());
        set("TARGET", platform.triple.clone());
        set("HOST", self.build.platforms[0].triple.clone());
        set("DEBUG", (profile.debug != "0").to_string());
        set("OPT_LEVEL", profile.opt_level.clone());
        set("PROFILE", self.profile_kind(unit).to_owned());
        set("RUSTC", text(&self.build.rustc));
        set("RUSTDOC", text(&self.build.rustc.with_file_name("rustdoc")));
        platform.linker.iter().for_each(|linker| drop(set("RUSTC_LINKER", linker.clone())));
        package.links.iter().for_each(|links| drop(set("CARGO_MANIFEST_LINKS", links.clone())));
        set("CARGO_TRIM_PATHS_SCOPE", "none".to_owned());
        set("CARGO_TRIM_PATHS_REMAP", String::new());
        set("CARGO_ENCODED_RUSTFLAGS", platform.flags.join("\x1F"));
        for feature in &unit.features {
            set(&format!("CARGO_FEATURE_{}", upper(feature)), "1".to_owned());
        }
        let mut cfgs = BTreeMap::from([("feature", unit.features.iter().map(String::as_str).collect::<Vec<_>>())]);
        if profile.debug_assertions {
            cfgs.insert("debug_assertions", Vec::new());
        }
        for (name, value) in &platform.cfg {
            match value {
                Some(value) => cfgs.entry(name).or_default().push(value),
                // This one is about rustc's own settings and not about those of the profile.
                None if name == "debug_assertions" => {}
                None => drop(cfgs.insert(name, Vec::new())),
            }
        }
        for (name, values) in cfgs {
            set(&format!("CARGO_CFG_{}", upper(name)), values.join(","));
        }
        for need in unit.needs.iter().filter(|need| self.build.graph.unit(need.unit).mode == Mode::RunScript) {
            let Some(links) = &self.package(need.unit).links else { continue };
            for (key, value) in &said(need.unit)?.metadata {
                set(&format!("DEP_{}_{}", upper(links), upper(key)), value.clone());
            }
        }
        let libraries = self.build.platforms[0].libraries.clone();
        let results = self.folders.results(None);
        let results = (!self.is_check).then_some(&results);
        let folders = results.into_iter().chain(&self.shared).chain([&libraries]).cloned().collect();
        set(LIBRARY_PATH, self.library_path(folders, &self.scripts[n as usize], &said)?);
        Ok(Command {
            program: program.first().ok_or("a build script is not a program")?.path.clone(),
            folder: package.folder.clone(),
            arguments: Vec::new(),
            variables,
            without: vec!["RUSTFLAGS", "RUSTC_WRAPPER", "RUSTC_WORKSPACE_WRAPPER"],
        })
    }
}

#[derive(Default)]
struct Arguments(Vec<String>);

impl Arguments {
    fn one(&mut self, argument: &str) {
        self.0.push(argument.to_owned());
    }

    fn pair(&mut self, name: &str, value: &str) {
        self.0.extend([name.to_owned(), value.to_owned()]);
    }

    fn codegen(&mut self, option: &str) {
        self.pair("-C", option);
    }
}

/// What a build script has said. It is an error if it has not run.
fn known<'s>(said: impl Fn(u32) -> Option<&'s Said>) -> impl Fn(u32) -> Result<&'s Said, String> {
    move |script| said(script).ok_or_else(|| format!("the build script {script} has not run yet"))
}

/// Paths come from UTF-8, so nothing is lost.
fn text(path: &Path) -> String {
    path.display().to_string()
}

/// How names of features and libraries are written in names of variables.
fn upper(name: &str) -> String {
    name.to_uppercase().replace('-', "_")
}

fn is_linkable(crate_type: &str) -> bool {
    matches!(crate_type, "lib" | "rlib" | "dylib" | "proc-macro")
}

/// Whether the machine code of what it needs has to be there, and not only what is in `.rmeta`.
fn needs_objects(unit: &Unit) -> bool {
    matches!(unit.mode, Mode::Test | Mode::DocTest)
        || !unit.target.crate_types.iter().all(|name| name == "lib" || name == "rlib")
}

/// Whether a unit can be compiled before the machine code of one that it needs is there.
fn only_metadata(unit: &Unit, need: &Unit) -> bool {
    unit.mode == Mode::Build && need.mode == Mode::Build && !needs_objects(unit) && !needs_objects(need)
}

/// Whether what others have to know about a crate can be kept out of the library.
fn can_split(unit: &Unit) -> bool {
    unit.mode == Mode::Build
        && unit.target.crate_types.iter().any(|name| matches!(name.as_str(), "lib" | "rlib" | "dylib"))
}

/// Whether the names of the files have the hash in them. The folder has it always.
fn has_hash(unit: &Unit) -> bool {
    let target = &unit.target;
    let has_fixed_name = target.kind == Kind::Script || target.is_program();
    unit.mode != Mode::Build || !(has_fixed_name || target.has_type("dylib") || target.has_type("cdylib"))
}

/// What each unit has to make for link-time optimization.
fn lto(build: &Build) -> Vec<Bitcode> {
    let mut found = vec![None; build.graph.units.len()];
    for root in &build.graph.roots {
        let unit = build.graph.unit(*root);
        let types = &unit.target.crate_types;
        let start = match unit.profile.lto {
            Lto::Local => Bitcode::OnlyObject,
            Lto::Off => Bitcode::Off,
            _ if unit.target.is_for_host() => Bitcode::OnlyObject,
            _ if types.iter().any(|name| makes_object(name)) => object_and_perhaps_bitcode(types),
            _ => Bitcode::NoObject,
        };
        lto_below(build, *root, &start, &mut found);
    }
    // Nobody asks for units that no root needs.
    found.into_iter().map(|bitcode| bitcode.unwrap_or(Bitcode::OnlyObject)).collect()
}

fn lto_below(build: &Build, n: u32, parent: &Bitcode, found: &mut [Option<Bitcode>]) {
    let unit = build.graph.unit(n);
    let program = ["bin".to_owned()];
    let is_test = matches!(unit.mode, Mode::Test | Mode::DocTest);
    let types = if is_test { &program[..] } else { &unit.target.crate_types };
    let makes_object = types.iter().any(|name| makes_object(name));
    let mut bitcode = if unit.target.is_for_host() {
        Bitcode::OnlyObject
    } else if types.iter().all(|name| ends_lto(name)) {
        match &unit.profile.lto {
            Lto::Named(name) => Bitcode::Run(Some(name.clone())),
            Lto::Off => Bitcode::Off,
            Lto::Fat => Bitcode::Run(None),
            Lto::Local => Bitcode::OnlyObject,
        }
    } else {
        match (parent, makes_object) {
            (Bitcode::Run(_), false) => Bitcode::NoObject,
            (Bitcode::Run(_) | Bitcode::NoObject, true) => object_and_perhaps_bitcode(types),
            _ => parent.clone(),
        }
    };
    // Several units can need this one in different ways.
    if let Some(before) = &found[n as usize] {
        bitcode = match (bitcode, before) {
            (bitcode, before) if bitcode == *before => return,
            (Bitcode::Run(how), _) => Bitcode::Run(how),
            (_, Bitcode::Run(how)) => Bitcode::Run(how.clone()),
            (Bitcode::Off, _) | (_, Bitcode::Off) => Bitcode::Off,
            _ => Bitcode::Both,
        };
        if bitcode == *before {
            return;
        }
    }
    found[n as usize] = Some(bitcode.clone());
    for need in &unit.needs {
        lto_below(build, need.unit, &bitcode, found);
    }
}

/// Whether everything can be optimized together when this is made.
fn ends_lto(crate_type: &str) -> bool {
    matches!(crate_type, "bin" | "staticlib" | "cdylib")
}

fn makes_object(crate_type: &str) -> bool {
    ends_lto(crate_type) || matches!(crate_type, "dylib" | "proc-macro")
}

fn object_and_perhaps_bitcode(types: &[String]) -> Bitcode {
    // rustc cannot do it with shared libraries of Rust.
    if types.iter().all(|name| name == "dylib") { Bitcode::OnlyObject } else { Bitcode::Both }
}

/// The order of versions, as <https://semver.org> defines it. What stands behind `+` only decides between equal ones.
fn compare_versions(a: &str, b: &str) -> Ordering {
    let parts = |version: &str| -> (Vec<u64>, String, String) {
        let (rest, build) = version.split_once('+').unwrap_or((version, ""));
        let (numbers, pre) = rest.split_once('-').unwrap_or((rest, ""));
        (numbers.split('.').map(|number| number.parse().unwrap_or(0)).collect(), pre.to_owned(), build.to_owned())
    };
    let (a, b) = (parts(a), parts(b));
    a.0.cmp(&b.0)
        .then_with(|| a.1.is_empty().cmp(&b.1.is_empty()))
        .then_with(|| by_parts(&a.1, &b.1))
        .then_with(|| by_parts(&a.2, &b.2))
}

/// Numbers come before words, and in the order of their values.
fn by_parts(a: &str, b: &str) -> Ordering {
    let part = |text: &str| -> (bool, u64, String) {
        match text.parse() {
            Ok(number) if text.bytes().all(|byte| byte.is_ascii_digit()) => (false, number, String::new()),
            _ => (true, 0, text.to_owned()),
        }
    };
    let parts = |text: &str| -> Vec<_> { text.split('.').filter(|part| !part.is_empty()).map(part).collect() };
    parts(a).cmp(&parts(b))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn versions_are_in_order() {
        let sorted = [
            "0.9.10",
            "1.0.0-alpha",
            "1.0.0-alpha.1",
            "1.0.0-alpha.beta",
            "1.0.0-beta.2",
            "1.0.0-beta.11",
            "1.0.0-rc.1",
            "1.0.0",
            "1.0.0+2",
            "1.0.0+10",
            "1.0.1",
            "1.10.0",
            "2.0.0",
        ];
        for (n, one) in sorted.iter().enumerate() {
            for (m, other) in sorted.iter().enumerate() {
                assert_eq!(compare_versions(one, other), n.cmp(&m), "{one} and {other}");
            }
        }
    }
}
