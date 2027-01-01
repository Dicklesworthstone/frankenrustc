//! What Cargo would build, and how.
//!
//! Cargo decides which crates a build has, with which features and settings. We ask it once, with `--unit-graph`, and keep
//! the answer until something changes that it rests on. From the answer, the manifests and the configuration this crate
//! then makes the command line of every run of rustc and of every build script, as Cargo would.
//!
//! What we do not understand is an error that names it ([`Problem::Unsupported`]). Then the build is Cargo's.

pub mod arguments;
pub mod command;
pub mod config;
pub mod facts;
pub mod graph;
pub mod json;
#[cfg(unix)]
pub mod listing;
pub mod manifest;
pub mod script;
mod store;
pub mod toml;
pub mod tools;
pub mod value;
mod workspace;

use crate::arguments::{Arguments, Task};
use crate::config::{Config, Environment};
use crate::facts::{Fact, Files};
use crate::graph::{Graph, Mode, Unit};
use crate::manifest::Package;
use crate::store::Store;
use crate::tools::{Platform, Role};
use crate::value::Value;
use asupersync::cx::Cx;
use std::collections::BTreeMap;
use std::fmt;
use std::path::{Path, PathBuf};
use std::time::SystemTime;

/// What somebody wants Cargo to do.
#[derive(Clone, Debug)]
pub struct Request<'a> {
    /// The program itself, and not one that looks for the right toolchain first.
    pub cargo: &'a Path,
    pub rustc: &'a Path,
    /// Where the command was given. It has to be absolute and without symbolic links, as the system gives it.
    pub folder: &'a Path,
    /// What stands behind `cargo`: `["build", "--release"]`.
    pub arguments: &'a [String],
    /// All variables. Cargo and rustc get these and no others.
    pub environment: &'a Environment,
    /// The folder in which answers are kept. Without one Cargo is asked each time.
    pub store: Option<&'a Path>,
}

/// Cargo's own folder.
fn home(folder: &Path, environment: &Environment) -> Result<PathBuf, String> {
    let home = environment.get("CARGO_HOME").map(|home| folder.join(home));
    let home = home.or_else(|| Some(Path::new(environment.get("HOME")?).join(".cargo")));
    home.ok_or_else(|| "there is no folder for Cargo's own files".into())
}

/// What a command says besides which crates to build.
#[derive(Clone, Debug, PartialEq)]
pub struct Setting {
    pub arguments: Arguments,
    /// The name of the profile, from the arguments or the configuration.
    pub profile: String,
    /// Cargo's folder for all results.
    pub target: PathBuf,
    /// How many programs may run at the same time.
    pub jobs: usize,
}

impl Setting {
    /// Reads the arguments and the configuration, and does not ask Cargo. An error says what we do not know how to do.
    /// `folder` is where the command was given, as in [`Request`].
    pub fn read(folder: &Path, arguments: &[String], environment: &Environment) -> Result<Setting, String> {
        let arguments = Arguments::read(arguments)?;
        let home = home(folder, environment)?;
        let mut files = Files::new(&home);
        let config = Config::read(&mut files, folder, &home, environment)?;
        let target = match &arguments.target {
            Some(name) if name.is_empty() => return Err("`--target-dir` is empty".into()),
            Some(name) => folder.join(name),
            None => match config.target()? {
                Some(target) => target,
                None => workspace::find(&mut files, folder, arguments.manifest.as_deref(), &home)?.join("target"),
            },
        };
        let jobs = jobs(arguments.jobs.clone().or_else(|| config.jobs()).as_deref())?;
        let usual = if arguments.task == Task::Test { "test" } else { "dev" };
        let profile = arguments.profile.as_deref().or_else(|| config.default_profile()).unwrap_or(usual).to_owned();
        Ok(Setting { arguments, profile, target, jobs })
    }

    /// The name of the folder for results: `debug`.
    pub fn profile_folder(&self) -> &str {
        match self.profile.as_str() {
            "dev" | "test" => "debug",
            "bench" => "release",
            name => name,
        }
    }
}

/// A negative number is how many processors stay free.
fn jobs(wanted: Option<&str>) -> Result<usize, String> {
    let all = std::thread::available_parallelism().map_or(1, usize::from);
    match wanted.map(|text| (text, text.parse::<i32>())) {
        None | Some(("default", _)) => Ok(all),
        Some((text, Ok(0) | Err(_))) => Err(format!("`{text}` is no number of jobs")),
        Some((_, Ok(count))) if count < 0 => Ok(all.saturating_sub(count.unsigned_abs() as usize).max(1)),
        Some((_, Ok(count))) => Ok(count.unsigned_abs() as usize),
    }
}

/// Why there is no [`Build`].
#[derive(Clone, Debug, PartialEq)]
pub enum Problem {
    /// Cargo refuses the project or the arguments, with these words.
    Refused { code: i32, messages: String },
    /// Cargo can build it, but we do not know how.
    Unsupported(String),
    /// Something did not work that has to.
    Failed(String),
}

impl fmt::Display for Problem {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Problem::Refused { messages, .. } => f.write_str(messages.trim_end()),
            Problem::Unsupported(why) => write!(f, "only Cargo can build this: {why}"),
            Problem::Failed(why) => f.write_str(why),
        }
    }
}

impl std::error::Error for Problem {}

/// Everything about a build that is known before it starts.
#[derive(Clone, Debug, PartialEq)]
pub struct Build {
    pub graph: Graph,
    /// The packages that have a unit in the graph, by the names that it has for them.
    packages: BTreeMap<String, Package>,
    /// The folder of the workspace. Cargo starts rustc there for the packages of the user.
    pub root: PathBuf,
    pub cargo: PathBuf,
    pub rustc: PathBuf,
    /// What `rustc -vV` says.
    pub version: String,
    /// Whether rustc has its unstable options. Then Cargo keeps what others have to know about a crate out of its library.
    pub is_nightly: bool,
    /// The first one is our own.
    pub platforms: Vec<Platform>,
    /// Variables that the configuration has for everything that Cargo starts.
    pub variables: Vec<(String, String)>,
    /// The profiles that build scripts know as `release`. All others are `debug` for them.
    releases: Vec<String>,
    /// What Cargo had to say. If the answer was kept, only its warnings.
    pub messages: String,
    /// Whether nobody had to ask Cargo.
    pub was_kept: bool,
    /// Why the answer could not be kept, if that is so.
    pub not_kept: Option<String>,
}

impl Build {
    /// Finds out what Cargo would do, from what is kept or by asking it.
    pub async fn find(cx: &Cx, request: &Request<'_>) -> Result<Build, Problem> {
        let arguments = Arguments::read(request.arguments).map_err(Problem::Unsupported)?;
        // What programs and tests get does not change what Cargo says.
        let request = &Request { arguments: &arguments.of_units, ..request.clone() };
        let store = request.store.map(|folder| Store::new(folder, request));
        if let Some(build) = store.as_ref().and_then(|store| store.load(request.environment)) {
            return Ok(build);
        }
        let mut before: Option<(Graph, Vec<Fact>)> = None;
        loop {
            let start = SystemTime::now();
            let asked = tools::graph(cx, request.cargo, &arguments, request.folder, request.environment);
            let (text, messages) = asked.await?;
            let graph = json::read(&text).map_err(Problem::Unsupported)?;
            let (mut build, facts, asked) = Build::complete_graph(cx, request, &arguments, &graph, messages).await?;
            let Some(store) = &store else { return Ok(build) };
            // Somebody may have changed a file after Cargo read it and before we did. Then the answer does not belong to the
            // facts. It does if Cargo says the same again and the facts were there before it did.
            let is_same = before.as_ref().map(|(graph, old)| (*graph == build.graph, *old == facts));
            if is_same == Some((true, true)) || facts.iter().all(|fact| fact.is_older_than(start)) {
                build.not_kept = store.save(&build, graph, &facts, &asked).err().map(|error| error.to_string());
                return Ok(build);
            }
            if let Some((_, are_facts_same)) = is_same {
                let why =
                    if are_facts_same { "Cargo says something else each time" } else { "files change all the time" };
                build.not_kept = Some(why.into());
                return Ok(build);
            }
            before = Some((build.graph, facts));
        }
    }

    /// Adds to the graph what it does not say. Gives also the facts on which all of it rests, and which variables it matters
    /// to have.
    async fn complete_graph(
        cx: &Cx,
        request: &Request<'_>,
        arguments: &Arguments,
        graph: &Value<'_>,
        messages: String,
    ) -> Result<(Build, Vec<Fact>, Vec<(String, bool)>), Problem> {
        let Request { cargo, rustc, folder, environment, .. } = *request;
        let (version, host) = tools::version(cx, rustc, environment).await?;
        let home = home(folder, environment).map_err(Problem::Unsupported)?;
        let mut files = Files::new(&home);
        files.stamp(cargo);
        files.stamp(rustc);
        let config = Config::read(&mut files, folder, &home, environment).map_err(Problem::Unsupported)?;
        let mut build = Build {
            graph: Graph::read(graph).map_err(Problem::Unsupported)?,
            packages: BTreeMap::new(),
            root: PathBuf::new(),
            cargo: cargo.to_owned(),
            rustc: rustc.to_owned(),
            version,
            is_nightly: false,
            platforms: Vec::new(),
            variables: config.variables(),
            releases: Vec::new(),
            messages,
            was_kept: false,
            not_kept: None,
        };
        build.read_files(&mut files, &config, folder, arguments, &home).map_err(Problem::Unsupported)?;

        let is_apart = arguments.has_platform || config.has_platform();
        let role = if is_apart { Role::OnlyWhileBuilding } else { Role::Everything };
        build.platforms.push(Platform::ask(cx, rustc, environment, &config, &host, role).await?);
        let mut targets: Vec<String> = build.graph.units.iter().filter_map(|unit| unit.platform.clone()).collect();
        targets.sort();
        targets.dedup();
        for target in targets {
            build.platforms.push(Platform::ask(cx, rustc, environment, &config, &target, Role::Target).await?);
        }
        let asked = config.variable_names().map(|name| (name.to_owned(), environment.contains_key(name))).collect();
        Ok((build.complete().map_err(Problem::Unsupported)?, files.into_facts(), asked))
    }

    /// Reads the manifests, and looks at everything else that Cargo has looked at.
    fn read_files(
        &mut self,
        files: &mut Files,
        config: &Config<'_>,
        folder: &Path,
        arguments: &Arguments,
        home: &Path,
    ) -> Result<(), String> {
        config.check()?;
        if self.graph.roots_for(Mode::DocTest).next().is_some() {
            config.check_for_doc_tests()?;
        }
        self.root = workspace::find(files, folder, arguments.manifest.as_deref(), home)?;
        files.text(&self.root.join("Cargo.lock"));
        for unit in &self.graph.units {
            if unit.is_std {
                return Err("`-Zbuild-std` is not supported".into());
            }
            if unit.mode == Mode::Doc {
                return Err("documentation is not supported".into());
            }
            if let Some(file) = unit.platform.as_ref().filter(|platform| platform.ends_with(".json")) {
                return Err(format!("the platform `{file}` is described by a file"));
            }
            if !self.packages.contains_key(&unit.package) {
                let package = Package::read(files, &unit.package, &unit.target.source, home)?;
                self.packages.insert(unit.package.clone(), package);
            }
        }
        let locals = self.packages.values().filter(|package| package.is_local).map(|package| package.folder.clone());
        workspace::look(files, &self.root, locals.chain(config.patches()).collect(), home)?;
        let manifest = files.toml(&self.root.join("Cargo.toml"))?;
        let mut names: Vec<&str> = self.graph.units.iter().map(|unit| unit.profile.name.as_str()).collect();
        names.sort_unstable();
        names.dedup();
        for name in names {
            let mut base = name;
            // Profiles inherit from each other. Cargo has checked that they do not do it in a circle.
            for _ in 0..100 {
                let of_manifest = manifest.as_ref().and_then(|file| file.at(&["profile", base, "inherits"])?.text());
                let Some(next) = config.profile(base, "inherits").or(of_manifest) else { break };
                base = next;
            }
            if let "release" | "bench" = base {
                self.releases.push(name.to_owned());
            }
        }
        Ok(())
    }

    /// Fills in what follows from the rest, and checks that nothing is missing.
    fn complete(mut self) -> Result<Build, String> {
        // As Cargo decides it, from the first line: `rustc 1.103.0-nightly (…)`.
        let first = self.version.lines().next().unwrap_or_default();
        self.is_nightly = first.contains("-nightly") || first.contains("-dev");
        for unit in &self.graph.units {
            if !self.packages.contains_key(&unit.package) {
                return Err(format!("nothing is known about the package `{}`", unit.package));
            }
            let has = |platform: &Platform| unit.platform.as_ref() == Some(&platform.triple);
            if unit.platform.is_some() && !self.platforms.iter().skip(1).any(has) {
                return Err(format!("nothing is known about the platform of `{}`", unit.package));
            }
        }
        if self.platforms.is_empty() { Err("nothing is known about our own platform".into()) } else { Ok(self) }
    }

    /// The package of a unit.
    pub fn package(&self, unit: u32) -> &Package {
        &self.packages[&self.graph.unit(unit).package]
    }

    /// The platform for which a unit is compiled.
    pub fn platform(&self, unit: &Unit) -> &Platform {
        let wanted = unit.platform.as_ref();
        let other = self.platforms.iter().skip(1).find(|platform| Some(&platform.triple) == wanted);
        other.unwrap_or(&self.platforms[0])
    }

    /// Whether build scripts know a profile as `release`.
    pub fn is_release(&self, profile: &str) -> bool {
        self.releases.iter().any(|name| name == profile)
    }

    /// What Cargo says each time. What it does is not repeated: `    Updating crates.io index`.
    fn warnings(&self) -> String {
        let is_step = |line: &str| {
            let word =
                line.split_at_checked(12).filter(|(_, rest)| rest.starts_with(' ')).map(|(word, _)| word.trim_start());
            word.is_some_and(|word| word.starts_with(|c: char| c.is_ascii_uppercase()) && !word.contains(' '))
        };
        self.messages.lines().filter(|line| !is_step(line)).flat_map(|line| [line, "\n"]).collect()
    }
}
