//! The unit graph: every step of a build, as Cargo prints it with `--unit-graph`.
//!
//! Units have the numbers that Cargo gives them. What the graph does not say, for example whether a test has a harness,
//! comes from the manifests ([`crate::manifest`]).

use crate::value::Value;
use std::path::PathBuf;

/// The version of the format that the pinned Cargo prints.
const VERSION: i64 = 1;

/// Every step of a build.
#[derive(Clone, Debug, PartialEq)]
pub struct Graph {
    pub units: Vec<Unit>,
    /// What was asked for. The other units are there because these need them.
    pub roots: Vec<u32>,
}

/// One run of the compiler or of a build script.
#[derive(Clone, Debug, PartialEq)]
pub struct Unit {
    /// Which package it belongs to, as Cargo writes it: `registry+https://…#name@1.2.3`, `path+file:///folder#1.2.3`.
    pub package: String,
    pub target: Target,
    pub profile: Profile,
    /// The target platform that `--target` names. Nothing for what runs while we build, and if there is no `--target`.
    pub platform: Option<String>,
    pub mode: Mode,
    pub features: Vec<String>,
    /// Whether it is a crate of the standard library, with `-Zbuild-std`.
    pub is_std: bool,
    pub needs: Vec<Need>,
}

/// A unit that has to be there before.
#[derive(Clone, Debug, PartialEq)]
pub struct Need {
    pub unit: u32,
    /// What the crate is called in the source that uses it.
    pub name: String,
    pub is_public: bool,
    pub no_prelude: bool,
    pub no_unused: bool,
}

/// The library, a program, a test … of a package.
#[derive(Clone, Debug, PartialEq)]
pub struct Target {
    pub kind: Kind,
    /// `lib`, `bin`, `proc-macro` …, as `--crate-type` takes them.
    pub crate_types: Vec<String>,
    pub name: String,
    pub source: PathBuf,
    pub edition: String,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Library,
    Program,
    Example,
    Test,
    Bench,
    /// `build.rs`
    Script,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    Build,
    /// Compile with the test harness, or with `cfg(test)`.
    Test,
    /// Only check for errors. Cargo does not say whether as a test.
    Check,
    /// Run a build script.
    RunScript,
    /// Anything about documentation.
    Doc,
}

/// How a unit is compiled. What is not set is left to rustc.
#[derive(Clone, Debug, PartialEq)]
pub struct Profile {
    pub name: String,
    pub opt_level: String,
    pub lto: Lto,
    pub codegen_backend: Option<String>,
    pub codegen_units: Option<i64>,
    /// `0`, `1`, `2`, `line-tables-only` … as `-C debuginfo` takes it.
    pub debug: String,
    pub split_debug: Option<String>,
    pub debug_assertions: bool,
    pub overflow_checks: bool,
    pub rpath: bool,
    pub incremental: bool,
    pub panic: String,
    /// `debuginfo`, `symbols`, or nothing.
    pub strip: Option<String>,
    pub rustflags: Vec<String>,
}

/// The `lto` of a profile.
#[derive(Clone, Debug, PartialEq)]
pub enum Lto {
    /// Not between crates.
    Local,
    Off,
    /// `lto = true`
    Fat,
    Named(String),
}

impl Target {
    /// The name with which the source of other crates uses it.
    pub fn crate_name(&self) -> String {
        self.name.replace('-', "_")
    }

    pub fn has_type(&self, name: &str) -> bool {
        self.crate_types.iter().any(|crate_type| crate_type == name)
    }

    /// Whether it runs while we build: a build script or a procedural macro.
    pub fn is_for_host(&self) -> bool {
        self.kind == Kind::Script || self.kind == Kind::Library && self.has_type("proc-macro")
    }

    /// Whether other crates can use it.
    pub fn is_linkable(&self) -> bool {
        self.kind == Kind::Library
            && self.crate_types.iter().any(|name| matches!(name.as_str(), "lib" | "rlib" | "dylib" | "proc-macro"))
    }

    /// Whether it is an executable that people start.
    pub fn is_program(&self) -> bool {
        self.kind == Kind::Program || self.kind == Kind::Example && self.has_type("bin")
    }
}

impl Graph {
    /// Reads what `cargo build --unit-graph` printed.
    pub fn read(file: &Value) -> Result<Graph, String> {
        let version = file.at(&["version"]).and_then(Value::number);
        if version != Some(VERSION) {
            return Err(format!("the version of the unit graph is {version:?} and not {VERSION}"));
        }
        let numbers = |value: Option<&Value>| -> Option<Vec<u32>> {
            value?.list()?.iter().map(|number| number.number()?.try_into().ok()).collect()
        };
        let units = file.at(&["units"]).and_then(Value::list).ok_or("the unit graph has no units")?;
        let read = |(n, unit)| Unit::read(unit).map_err(|what| format!("unit {n} of the unit graph: {what}"));
        let units: Vec<Unit> = units.iter().enumerate().map(read).collect::<Result<_, _>>()?;
        let roots = numbers(file.at(&["roots"])).ok_or("the unit graph has no roots")?;
        let graph = Graph { units, roots };
        graph.check()?;
        Ok(graph)
    }

    /// Whether every number means a unit, and no unit needs itself.
    pub fn check(&self) -> Result<(), String> {
        let needs = self.units.iter().flat_map(|unit| unit.needs.iter().map(|need| need.unit));
        if let Some(unit) = self.roots.iter().copied().chain(needs).find(|unit| *unit as usize >= self.units.len()) {
            return Err(format!("the unit graph has no unit {unit}"));
        }
        let order = self.order();
        if order.len() == self.units.len() { Ok(()) } else { Err("units of the unit graph need each other".into()) }
    }

    pub fn unit(&self, unit: u32) -> &Unit {
        &self.units[unit as usize]
    }

    /// An order in which no unit comes before what it needs. Units in a circle, or behind one, are left out.
    pub fn order(&self) -> Vec<u32> {
        let mut waits: Vec<usize> = self.units.iter().map(|unit| unit.needs.len()).collect();
        let mut users = vec![Vec::new(); self.units.len()];
        for (unit, n) in self.units.iter().zip(0..) {
            for need in &unit.needs {
                users[need.unit as usize].push(n);
            }
        }
        let mut order: Vec<u32> = (0..self.units.len() as u32).filter(|unit| waits[*unit as usize] == 0).collect();
        let mut next = 0;
        while let Some(done) = order.get(next).copied() {
            next += 1;
            for user in &users[done as usize] {
                waits[*user as usize] -= 1;
                if waits[*user as usize] == 0 {
                    order.push(*user);
                }
            }
        }
        order
    }
}

/// The parts of a unit. An error names the one that is missing or that we do not know.
impl Unit {
    fn read(unit: &Value) -> Result<Unit, String> {
        let text = |path: &[&str]| unit.at(path).and_then(Value::text).map(str::to_owned).ok_or_else(|| path.join("."));
        let texts = |path: &[&str]| unit.at(path).and_then(Value::texts).ok_or_else(|| path.join("."));
        let kinds = texts(&["target", "kind"])?;
        let kind = match kinds.first().map(String::as_str) {
            Some("bin") => Kind::Program,
            Some("example") => Kind::Example,
            Some("test") => Kind::Test,
            Some("bench") => Kind::Bench,
            Some("custom-build") => Kind::Script,
            // A library is described by its crate types.
            Some("lib" | "rlib" | "dylib" | "cdylib" | "staticlib" | "proc-macro") => Kind::Library,
            other => return Err(format!("the target kind {other:?} is not known")),
        };
        let mode = match text(&["mode"])?.as_str() {
            "build" => Mode::Build,
            "test" => Mode::Test,
            "check" => Mode::Check,
            "run-custom-build" => Mode::RunScript,
            "doc" | "doctest" | "docscrape" => Mode::Doc,
            other => return Err(format!("the mode `{other}` is not known")),
        };
        let needs = unit.at(&["dependencies"]).and_then(Value::list).ok_or("dependencies")?;
        Ok(Unit {
            package: text(&["pkg_id"])?,
            target: Target {
                kind,
                crate_types: texts(&["target", "crate_types"])?,
                name: text(&["target", "name"])?,
                source: text(&["target", "src_path"])?.into(),
                edition: text(&["target", "edition"])?,
            },
            profile: Profile::read(unit.at(&["profile"]).ok_or("profile")?).map_err(|what| format!("profile: {what}"))?,
            platform: unit.at(&["platform"]).and_then(Value::text).map(str::to_owned),
            mode,
            features: texts(&["features"])?,
            is_std: unit.at(&["is_std"]).and_then(Value::bool).unwrap_or(false),
            needs: needs.iter().map(|need| Need::read(need).ok_or("dependencies")).collect::<Result<_, _>>()?,
        })
    }
}

impl Need {
    fn read(need: &Value) -> Option<Need> {
        let is = |name| need.at(&[name]).and_then(Value::bool).unwrap_or(false);
        Some(Need {
            unit: need.at(&["index"])?.number()?.try_into().ok()?,
            name: need.at(&["extern_crate_name"])?.text()?.to_owned(),
            is_public: is("public"),
            no_prelude: is("noprelude"),
            no_unused: is("nounused"),
        })
    }
}

/// What a profile can say. A setting that we do not know could change the code.
#[rustfmt::skip]
const SETTINGS: [&str; 16] = [
    "name", "opt_level", "lto", "codegen_backend", "codegen_units", "debuginfo", "split_debuginfo", "debug_assertions",
    "overflow_checks", "rpath", "incremental", "panic", "strip", "rustflags", "trim_paths", "hint_mostly_unused",
];

impl Profile {
    fn read(profile: &Value) -> Result<Profile, String> {
        let table = profile.table().ok_or("not an object")?;
        if let Some(name) = table.keys().find(|name| !SETTINGS.contains(&name.as_ref())) {
            return Err(format!("the setting `{name}` is not known"));
        }
        let text = |name: &str| profile.at(&[name]).and_then(Value::text).map(str::to_owned);
        let needed = |name: &str| text(name).ok_or_else(|| name.to_owned());
        let is = |name: &str| profile.at(&[name]).and_then(Value::bool).ok_or_else(|| name.to_owned());
        if needed("trim_paths")? != "none" {
            return Err("`trim-paths` is not supported".into());
        }
        let debug = match profile.at(&["debuginfo"]) {
            Some(Value::Word(word)) => (*word).to_owned(),
            Some(Value::Text(text)) => text.clone().into_owned(),
            _ => return Err("debuginfo".into()),
        };
        // `"None"` or `{"Named": "symbols"}`. It stands behind a word that says whether Cargo could still change its mind.
        let strip = profile.at(&["strip"]).and_then(|strip| strip.at(&["resolved"]).or(strip.at(&["deferred"])));
        let strip = strip.and_then(|strip| match strip.text() {
            Some("None") => Some(None),
            _ => strip.at(&["Named"]).and_then(Value::text).map(|name| Some(name.to_owned())),
        });
        Ok(Profile {
            name: needed("name")?,
            opt_level: needed("opt_level")?,
            lto: match needed("lto")?.as_str() {
                "false" => Lto::Local,
                "off" => Lto::Off,
                "true" => Lto::Fat,
                name => Lto::Named(name.to_owned()),
            },
            codegen_backend: text("codegen_backend"),
            codegen_units: profile.at(&["codegen_units"]).and_then(Value::number),
            debug,
            split_debug: text("split_debuginfo"),
            debug_assertions: is("debug_assertions")?,
            overflow_checks: is("overflow_checks")?,
            rpath: is("rpath")?,
            incremental: is("incremental")?,
            panic: needed("panic")?,
            strip: strip.ok_or("strip")?,
            rustflags: profile.at(&["rustflags"]).and_then(Value::texts).unwrap_or_default(),
        })
    }
}
