//! Keeps what Cargo and rustc said, until something changes that they have looked at.
//!
//! There is one file for each combination of folder, arguments, variables and tools. It has the facts in it on which the
//! answer rests ([`crate::facts`]). Nothing here is needed for a right result: without the file Cargo is asked again.

use crate::config::{Cfg, Environment};
use crate::facts::{Fact, digest};
use crate::graph::{Graph, Kind};
use crate::manifest::Package;
use crate::tools::Platform;
use crate::value::{Table, Value};
use crate::{Build, Request, json};
use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU32, Ordering};

/// The version of the format. Another one is not read.
const VERSION: i64 = 5;

/// The file for one request.
pub struct Store {
    path: PathBuf,
}

impl Store {
    pub fn new(folder: &Path, request: &Request) -> Store {
        // These are the variables that Cargo and rustc look at themselves. Those that `[env]` names are facts.
        let matters =
            |name: &str| ["CARGO", "RUST", "__CARGO"].iter().any(|start| name.starts_with(start)) || name == "HOME";
        let variables: Vec<_> = request.environment.iter().filter(|(name, _)| matters(name)).collect();
        let Request { cargo, rustc, folder: place, arguments, .. } = request;
        let key = format!("{VERSION} {cargo:?} {rustc:?} {place:?} {arguments:?} {variables:?}");
        Store { path: folder.join(digest(key.as_bytes()) + ".json") }
    }

    /// What was kept, if it is still right.
    pub fn load(&self, environment: &Environment) -> Option<Build> {
        let text = fs::read_to_string(&self.path).ok()?;
        let file = json::read(&text).ok()?;
        if file.at(&["version"])?.number()? != VERSION {
            return None;
        }
        for asked in file.at(&["asked"])?.list()? {
            let [name, was_there] = asked.list()? else { return None };
            if environment.contains_key(name.text()?) != was_there.bool()? {
                return None;
            }
        }
        for fact in file.at(&["facts"])?.list()? {
            if !Fact::read(fact)?.holds() {
                return None;
            }
        }
        read_build(&file)
    }

    /// Keeps an answer. `graph` is what Cargo printed, and `asked` are variables with whether they were there.
    pub fn save(&self, build: &Build, graph: Value, facts: &[Fact], asked: &[(String, bool)]) -> io::Result<()> {
        static COUNT: AtomicU32 = AtomicU32::new(0);
        let asked =
            asked.iter().map(|(name, is_there)| Value::List(vec![text(name), Value::Bool(*is_there)])).collect();
        let mut file = write_build(build);
        file.insert("version".into(), number(VERSION));
        file.insert("graph".into(), graph);
        file.insert("facts".into(), Value::List(facts.iter().map(Fact::write).collect()));
        file.insert("asked".into(), Value::List(asked));
        let mut written = String::new();
        json::write(&Value::Table(file), &mut written);
        fs::create_dir_all(self.path.parent().unwrap_or(Path::new(".")))?;
        // Whoever reads at the same time sees the old file or the new one.
        let count = COUNT.fetch_add(1, Ordering::Relaxed);
        let new = self.path.with_extension(format!("{}-{count}.new", std::process::id()));
        fs::write(&new, written)?;
        fs::rename(&new, &self.path)
    }
}

const KINDS: [Kind; 6] = [Kind::Library, Kind::Program, Kind::Example, Kind::Test, Kind::Bench, Kind::Script];

/// Everything about a build but its graph.
fn write_build(build: &Build) -> Table<'static> {
    let packages = build.packages.iter().map(|(id, package)| Value::List(vec![text(id), write_package(package)]));
    table([
        ("root", path(&build.root)),
        ("cargo", path(&build.cargo)),
        ("rustc", path(&build.rustc)),
        ("rustc_says", text(&build.version)),
        ("variables", pairs(&build.variables)),
        ("releases", texts(&build.releases)),
        ("warnings", text(&build.warnings())),
        ("platforms", Value::List(build.platforms.iter().map(write_platform).collect())),
        ("packages", Value::List(packages.collect())),
    ])
}

fn read_build(file: &Value) -> Option<Build> {
    let packages = file.at(&["packages"])?.list()?.iter().map(|one| match one.list()? {
        [id, package] => Some((id.text()?.to_owned(), read_package(package)?)),
        _ => None,
    });
    Build {
        graph: Graph::read(file.at(&["graph"])?).ok()?,
        packages: packages.collect::<Option<_>>()?,
        root: file.at(&["root"])?.text()?.into(),
        cargo: file.at(&["cargo"])?.text()?.into(),
        rustc: file.at(&["rustc"])?.text()?.into(),
        version: file.at(&["rustc_says"])?.text()?.to_owned(),
        is_nightly: false,
        platforms: file.at(&["platforms"])?.list()?.iter().map(read_platform).collect::<Option<_>>()?,
        variables: read_pairs(file.at(&["variables"])?)?,
        releases: file.at(&["releases"])?.texts()?,
        messages: file.at(&["warnings"])?.text()?.to_owned(),
        was_kept: true,
        not_kept: None,
    }
    .complete()
    .ok()
}

fn write_platform(platform: &Platform) -> Value<'static> {
    let names =
        platform.names.iter().map(|(name, before, after)| Value::List(vec![text(name), text(before), text(after)]));
    let cfg = platform.cfg.iter().map(|(name, value)| Value::List(vec![text(name), perhaps(value)]));
    Value::Table(table([
        ("triple", text(&platform.triple)),
        ("flags", texts(&platform.flags)),
        ("doc_flags", texts(&platform.doc_flags)),
        ("cfg", Value::List(cfg.collect())),
        ("names", Value::List(names.collect())),
        ("splits", texts(&platform.splits)),
        ("libraries", path(&platform.libraries)),
        ("linker", perhaps(&platform.linker)),
        ("runner", perhaps(&platform.runner)),
    ]))
}

fn read_platform(platform: &Value) -> Option<Platform> {
    let names = platform.at(&["names"])?.list()?.iter().map(|one| {
        let [name, before, after] = one.texts()?.try_into().ok()?;
        Some((name, before, after))
    });
    let cfg = platform.at(&["cfg"])?.list()?.iter().map(|one| match one.list()? {
        [name, value] => Some((name.text()?.to_owned(), value.text().map(str::to_owned))),
        _ => None,
    });
    Some(Platform {
        triple: platform.at(&["triple"])?.text()?.to_owned(),
        flags: platform.at(&["flags"])?.texts()?,
        doc_flags: platform.at(&["doc_flags"])?.texts()?,
        cfg: cfg.collect::<Option<Vec<Cfg>>>()?,
        names: names.collect::<Option<_>>()?,
        splits: platform.at(&["splits"])?.texts()?,
        libraries: platform.at(&["libraries"])?.text()?.into(),
        linker: platform.at(&["linker"])?.text().map(str::to_owned),
        runner: platform.at(&["runner"])?.text().map(str::to_owned),
    })
}

fn write_package(package: &Package) -> Value<'static> {
    Value::Table(table([
        ("name", text(&package.name)),
        ("version", text(&package.version)),
        ("folder", path(&package.folder)),
        ("is_local", Value::Bool(package.is_local)),
        ("is_downloaded", Value::Bool(package.is_downloaded)),
        ("variables", pairs(&package.variables)),
        ("lints", texts(&package.lints)),
        ("features", texts(&package.features)),
        ("links", perhaps(&package.links)),
        ("has_library", Value::Bool(package.has_library)),
        ("has_c_library", Value::Bool(package.has_c_library)),
        ("has_include", Value::Bool(package.has_include)),
        ("targets", targets(&package.targets)),
        ("without_harness", targets(&package.without_harness)),
    ]))
}

fn read_package(package: &Value) -> Option<Package> {
    Some(Package {
        name: package.at(&["name"])?.text()?.to_owned(),
        version: package.at(&["version"])?.text()?.to_owned(),
        folder: package.at(&["folder"])?.text()?.into(),
        is_local: package.at(&["is_local"])?.bool()?,
        is_downloaded: package.at(&["is_downloaded"])?.bool()?,
        variables: read_pairs(package.at(&["variables"])?)?,
        lints: package.at(&["lints"])?.texts()?,
        features: package.at(&["features"])?.texts()?,
        links: package.at(&["links"])?.text().map(str::to_owned),
        has_library: package.at(&["has_library"])?.bool()?,
        has_c_library: package.at(&["has_c_library"])?.bool()?,
        has_include: package.at(&["has_include"])?.bool()?,
        targets: read_targets(package.at(&["targets"])?)?,
        without_harness: read_targets(package.at(&["without_harness"])?)?,
    })
}

fn targets(targets: &[(Kind, String)]) -> Value<'static> {
    let kind = |kind| KINDS.iter().position(|one| one == kind).unwrap_or_default() as i64;
    Value::List(targets.iter().map(|(own, name)| Value::List(vec![number(kind(own)), text(name)])).collect())
}

fn read_targets(targets: &Value) -> Option<Vec<(Kind, String)>> {
    let read = |one: &Value| match one.list()? {
        [kind, name] => Some((*KINDS.get(usize::try_from(kind.number()?).ok()?)?, name.text()?.to_owned())),
        _ => None,
    };
    targets.list()?.iter().map(read).collect()
}

fn table<const N: usize>(entries: [(&'static str, Value<'static>); N]) -> Table<'static> {
    entries.into_iter().map(|(name, value)| (name.into(), value)).collect()
}

fn text(text: &str) -> Value<'static> {
    Value::Text(text.to_owned().into())
}

fn path(path: &Path) -> Value<'static> {
    text(&path.display().to_string())
}

fn number(number: i64) -> Value<'static> {
    Value::Word(number.to_string().into())
}

fn perhaps(value: &Option<String>) -> Value<'static> {
    value.as_deref().map_or(Value::Nothing, text)
}

fn texts(list: &[String]) -> Value<'static> {
    Value::List(list.iter().map(|one| text(one)).collect())
}

fn pairs(list: &[(String, String)]) -> Value<'static> {
    Value::List(list.iter().map(|(name, value)| Value::List(vec![text(name), text(value)])).collect())
}

fn read_pairs(list: &Value) -> Option<Vec<(String, String)>> {
    list.list()?
        .iter()
        .map(|one| one.texts()?.try_into().ok().map(|[name, value]: [String; 2]| (name, value)))
        .collect()
}
