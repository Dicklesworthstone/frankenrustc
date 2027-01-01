//! What the manifest of a package says about the runs of rustc, and the unit graph does not.
//!
//! The rules follow Cargo at commit 09f5d233d6a3eca7f7eeae6b6d637bf81bc3c00d: `src/workspace/parser/{mod,targets}.rs`,
//! `src/workspace/{workspace,summary,manifest}.rs`. Cargo is available under MIT or Apache-2.0. It has read every manifest
//! before we do, so mistakes in one are not looked for again.

use crate::facts::Files;
use crate::graph::{Kind, Target};
use crate::value::{Table, Value};
use std::cmp::Reverse;
use std::collections::BTreeSet;
use std::path::{Component, Path, PathBuf};
use std::rc::Rc;

/// Features of Cargo that are not finished and would change what we compute.
const UNFINISHED: [&str; 6] = [
    "different-binary-name",
    "metabuild",
    "multiple-build-scripts",
    "open-namespaces",
    "per-package-target",
    "public-dependency",
];

/// What we need to know about a package.
#[derive(Clone, Debug, PartialEq)]
pub struct Package {
    pub name: String,
    pub version: String,
    pub folder: PathBuf,
    /// Whether it lies in a folder of the user, and not in one with things that Cargo downloaded.
    pub is_local: bool,
    /// Whether Cargo has downloaded it into its own folder, where nothing ever changes. A copy in the project is neither this
    /// nor local.
    pub is_downloaded: bool,
    /// `CARGO_PKG_DESCRIPTION` and the like, whose values only the manifest knows.
    pub variables: Vec<(String, String)>,
    /// Arguments for `[lints]`.
    pub lints: Vec<String>,
    /// All features that the package has, sorted.
    pub features: Vec<String>,
    /// The native library that the package says it links.
    pub links: Option<String>,
    pub has_library: bool,
    /// Whether its library is also made as a shared one for C.
    pub has_c_library: bool,
    /// Whether the manifest says which files belong to it.
    pub has_include: bool,
    /// The names of its programs, examples, tests and benchmarks.
    pub targets: Vec<(Kind, String)>,
    /// Targets that bring a `main` of their own for tests.
    pub without_harness: Vec<(Kind, String)>,
}

impl Package {
    /// Reads the manifest of the package with this name in the unit graph. `source` is a file that belongs to it.
    pub fn read(files: &mut Files, id: &str, source: &Path, home: &Path) -> Result<Package, String> {
        let (place, end) = id.rsplit_once('#').ok_or_else(|| format!("`{id}` names no package"))?;
        let place = place.split('?').next().unwrap_or(place);
        let last = place.rsplit('/').next().unwrap_or(place);
        let (name, version) = end.split_once('@').unwrap_or((last, end));
        let is_local = place.starts_with("path+");
        let folder = match place.strip_prefix("path+file://") {
            Some(path) => PathBuf::from(decoded(path)),
            None => outer(files, source, name)?,
        };
        Package::read_in(files, &folder, name, version, is_local, home)
    }

    /// Reads the manifest in a folder.
    pub fn read_in(
        files: &mut Files,
        folder: &Path,
        name: &str,
        version: &str,
        is_local: bool,
        home: &Path,
    ) -> Result<Package, String> {
        // It is enough to look once at a package that somebody downloaded.
        files.is_there(folder);
        let path = folder.join("Cargo.toml");
        let manifest = files.toml(&path)?.ok_or_else(|| format!("{}: there is no such file", path.display()))?;
        for feature in manifest.at(&["cargo-features"]).and_then(Value::texts).unwrap_or_default() {
            if UNFINISHED.contains(&feature.as_str()) {
                return Err(format!("{}: the feature `{feature}` of Cargo is not supported", path.display()));
            }
        }
        let package = manifest.at(&["package"]).or_else(|| manifest.at(&["project"]));
        let package = package.ok_or_else(|| format!("{}: there is no `[package]`", path.display()))?;
        let (root, root_folder) = if inherits(&manifest, package) {
            root_of(files, &path, home)?.ok_or_else(|| format!("{}: there is no workspace", path.display()))?
        } else {
            (manifest.clone(), folder.to_owned())
        };
        let own = Own { files, manifest: &manifest, package, root: &root, root_folder: &root_folder, folder };
        own.read(name, version, is_local)
    }

    /// Whether rustc brings the `main` for the tests of a target.
    pub fn has_harness(&self, target: &Target) -> bool {
        !self.without_harness.iter().any(|(kind, name)| *kind == target.kind && *name == target.name)
    }

    /// The package as Cargo writes it: `app v0.1.0 (/folder)`.
    pub fn described(&self) -> String {
        let place = if self.is_local { format!(" ({})", self.folder.display()) } else { String::new() };
        format!("{} v{}{place}", self.name, self.version)
    }

    /// The names of the targets of a kind.
    pub fn names(&self, kind: Kind) -> impl Iterator<Item = &str> {
        self.targets.iter().filter(move |(own, _)| *own == kind).map(|(_, name)| name.as_str())
    }
}

/// The manifest of one package, with that of its workspace.
struct Own<'f, 'v> {
    files: &'f mut Files,
    manifest: &'v Value<'static>,
    package: &'v Value<'static>,
    root: &'v Value<'static>,
    root_folder: &'v Path,
    folder: &'v Path,
}

impl Own<'_, '_> {
    fn read(mut self, name: &str, version: &str, is_local: bool) -> Result<Package, String> {
        let text = |field: &str| self.field(field).and_then(Value::text).unwrap_or_default().to_owned();
        let authors = self.field("authors").and_then(Value::texts).unwrap_or_default().join(":");
        let mut variables = vec![
            ("CARGO_PKG_AUTHORS", authors),
            ("CARGO_PKG_DESCRIPTION", text("description")),
            ("CARGO_PKG_HOMEPAGE", text("homepage")),
            ("CARGO_PKG_LICENSE", text("license")),
            ("CARGO_PKG_LICENSE_FILE", self.moved("license-file", text("license-file"))),
            ("CARGO_PKG_REPOSITORY", text("repository")),
            ("CARGO_PKG_RUST_VERSION", text("rust-version")),
        ];
        variables.push(("CARGO_PKG_README", self.readme()));
        let mut targets = Vec::new();
        for kind in [Kind::Program, Kind::Example, Kind::Test, Kind::Bench] {
            targets.extend(self.targets(kind, name).into_iter().map(|name| (kind, name)));
        }
        let is_found = self.package.at(&["autolib"]).and_then(Value::bool) != Some(false);
        let library = self.manifest.at(&["lib"]);
        let has_library = self.is_there("src/lib.rs") && is_found || library.is_some();
        let types = library.and_then(|library| library.at(&["crate-type"]).or_else(|| library.at(&["crate_type"])));
        let has_c_library = types.and_then(Value::texts).is_some_and(|types| types.iter().any(|kind| kind == "cdylib"));
        Ok(Package {
            name: name.to_owned(),
            version: version.to_owned(),
            folder: self.folder.to_owned(),
            is_local,
            is_downloaded: !is_local && self.files.is_downloaded(self.folder),
            variables: variables.into_iter().map(|(name, value)| (name.to_owned(), value)).collect(),
            lints: self.lints(is_local)?,
            features: self.features(),
            links: self.package.at(&["links"]).and_then(Value::text).map(str::to_owned),
            has_library,
            has_c_library,
            has_include: self.field("include").and_then(Value::list).is_some_and(|files| !files.is_empty()),
            targets,
            without_harness: self.without_harness(name),
        })
    }

    /// A field of `[package]`, or that of `[workspace.package]` if the package wants it.
    fn field(&self, name: &str) -> Option<&Value<'static>> {
        let field = self.package.at(&[name])?;
        if is_inherited(field) { self.root.at(&["workspace", "package", name]) } else { Some(field) }
    }

    /// A path of the workspace, seen from the package.
    fn moved(&self, field: &str, path: String) -> String {
        if self.package.at(&[field]).is_some_and(is_inherited) && !path.is_empty() {
            relative(&normal(&self.root_folder.join(path)), self.folder)
        } else {
            path
        }
    }

    fn readme(&mut self) -> String {
        let field = self.package.at(&["readme"]);
        let is_inherited = field.is_some_and(is_inherited);
        let (field, folder) = match is_inherited {
            true => (self.root.at(&["workspace", "package", "readme"]), self.root_folder),
            false => (field, self.folder),
        };
        let name = match field {
            Some(Value::Bool(false)) => String::new(),
            Some(Value::Bool(true)) => "README.md".into(),
            Some(value) => value.text().unwrap_or_default().to_owned(),
            None => {
                let mut names = ["README.md", "README.txt", "README"].into_iter();
                names.find(|name| self.files.is_file(&folder.join(name))).unwrap_or_default().to_owned()
            }
        };
        self.moved("readme", name)
    }

    /// The arguments that `[lints]` stands for.
    fn lints(&self, is_local: bool) -> Result<Vec<String>, String> {
        let lints = match self.manifest.at(&["lints"]) {
            Some(lints) if is_inherited(lints) => self.root.at(&["workspace", "lints"]),
            lints => lints,
        };
        let mut found = Vec::new();
        for (tool, lints) in lints.and_then(Value::table).into_iter().flatten() {
            for (name, config) in lints.table().into_iter().flatten() {
                let level = config.text().or_else(|| config.at(&["level"])?.text()).unwrap_or_default();
                if tool == "cargo" {
                    // rustc knows nothing about these. Cargo has them for its own errors, and we do not look for those.
                    if is_local && matches!(level, "deny" | "forbid") {
                        let folder = self.folder.display();
                        return Err(format!("{folder}: `{name}` is denied, and only Cargo looks for that"));
                    }
                    continue;
                }
                let priority = config.at(&["priority"]).and_then(Value::number).unwrap_or(0);
                let tool = if tool == "rust" { String::new() } else { format!("{tool}::") };
                found.push((priority, Reverse(name), format!("--{level}={tool}{name}")));
            }
        }
        found.sort();
        let mut arguments: Vec<String> = found.into_iter().map(|(_, _, argument)| argument).collect();
        let known = lints.and_then(|lints| lints.at(&["rust", "unexpected_cfgs", "check-cfg"])).and_then(Value::texts);
        for cfg in known.unwrap_or_default() {
            arguments.extend(["--check-cfg".to_owned(), cfg]);
        }
        Ok(arguments)
    }

    /// The features in `[features]`, and one for each optional dependency that no feature names with `dep:`.
    fn features(&self) -> Vec<String> {
        let mut features = BTreeSet::new();
        let mut named = BTreeSet::new();
        for (feature, list) in self.manifest.at(&["features"]).and_then(Value::table).into_iter().flatten() {
            features.insert(feature.clone().into_owned());
            let list = list.texts().unwrap_or_default();
            named.extend(
                list.iter()
                    .filter(|text| !text.contains('/'))
                    .filter_map(|text| text.strip_prefix("dep:"))
                    .map(str::to_owned),
            );
        }
        let platforms = self.manifest.at(&["target"]).and_then(Value::table).into_iter().flat_map(Table::values);
        for table in std::iter::once(self.manifest).chain(platforms) {
            for kind in ["dependencies", "build-dependencies", "build_dependencies"] {
                for (name, dependency) in table.at(&[kind]).and_then(Value::table).into_iter().flatten() {
                    let is_optional = dependency.at(&["optional"]).and_then(Value::bool) == Some(true);
                    if is_optional && !named.contains(name.as_ref()) {
                        features.insert(name.clone().into_owned());
                    }
                }
            }
        }
        features.into_iter().collect()
    }

    fn is_there(&mut self, path: &str) -> bool {
        self.files.is_there(&self.folder.join(path))
    }

    /// The names of all targets of a kind: those in the manifest and those that Cargo finds in the usual places.
    fn targets(&mut self, kind: Kind, package: &str) -> Vec<String> {
        let (table, setting, folder) = place(kind);
        let mut found = Vec::new();
        if kind == Kind::Program && self.is_there("src/main.rs") {
            found.push((package.to_owned(), "src/main.rs".to_owned()));
        }
        for source in self.files.sources(&self.folder.join(folder)) {
            let name = source.strip_suffix("/main.rs").or_else(|| source.strip_suffix(".rs")).unwrap_or(&source);
            found.push((name.to_owned(), format!("{folder}/{source}")));
        }
        let listed = self.manifest.at(&[table]).and_then(Value::list);
        let is_old = matches!(self.field("edition").and_then(Value::text), None | Some("2015"));
        let is_wanted = self.package.at(&[setting]).and_then(Value::bool).unwrap_or(listed.is_none() || !is_old);
        let listed = listed.unwrap_or_default();
        let has = |name: &str, path: &str| {
            listed.iter().any(|target| {
                let is_path = |own: &str| normal(Path::new(own)) == Path::new(path);
                target.at(&["name"]).and_then(Value::text) == Some(name)
                    || target.at(&["path"]).and_then(Value::text).is_some_and(is_path)
            })
        };
        let found = found.iter().filter(|(name, path)| is_wanted && !has(name, path)).map(|(name, _)| name.clone());
        let listed = listed.iter().filter_map(|target| target.at(&["name"])?.text().map(str::to_owned));
        let mut names: Vec<String> = listed.chain(found).collect();
        names.sort();
        names
    }

    fn without_harness(&self, package: &str) -> Vec<(Kind, String)> {
        let is_without = |target: &Value| target.at(&["harness"]).and_then(Value::bool) == Some(false);
        let mut found = Vec::new();
        if let Some(library) = self.manifest.at(&["lib"]).filter(|library| is_without(library)) {
            let name =
                library.at(&["name"]).and_then(Value::text).map_or_else(|| package.replace('-', "_"), str::to_owned);
            found.push((Kind::Library, name));
        }
        for kind in [Kind::Program, Kind::Example, Kind::Test, Kind::Bench] {
            for target in self.manifest.at(&[place(kind).0]).and_then(Value::list).unwrap_or_default() {
                if let Some(name) = target.at(&["name"]).and_then(Value::text).filter(|_| is_without(target)) {
                    found.push((kind, name.to_owned()));
                }
            }
        }
        found
    }
}

/// For a kind of target: its table in the manifest, the setting that says whether to look for others, and where they are.
fn place(kind: Kind) -> (&'static str, &'static str, &'static str) {
    match kind {
        Kind::Example => ("example", "autoexamples", "examples"),
        Kind::Test => ("test", "autotests", "tests"),
        Kind::Bench => ("bench", "autobenches", "benches"),
        _ => ("bin", "autobins", "src/bin"),
    }
}

/// `{ workspace = true }`
fn is_inherited(field: &Value) -> bool {
    field.at(&["workspace"]).and_then(Value::bool) == Some(true)
}

/// Whether a manifest takes anything from its workspace that we look at.
fn inherits(manifest: &Value, package: &Value) -> bool {
    let fields = package.table().into_iter().flat_map(Table::values);
    fields.chain(manifest.at(&["lints"])).any(is_inherited)
}

/// The folder of a downloaded package: the nearest one around a source file whose manifest has the right name.
fn outer(files: &mut Files, source: &Path, name: &str) -> Result<PathBuf, String> {
    for folder in source.ancestors().skip(1) {
        let manifest = files.toml(&folder.join("Cargo.toml"))?;
        let own = manifest.as_ref().and_then(|manifest| manifest.at(&["package", "name"])?.text());
        if own == Some(name) {
            return Ok(folder.to_owned());
        }
    }
    Err(format!("{}: no manifest of `{name}` is above this file", source.display()))
}

/// The manifest of the workspace to which a manifest belongs, and its folder. `home` is Cargo's own folder.
pub fn root_of(files: &mut Files, path: &Path, home: &Path) -> Result<Option<(Rc<Value<'static>>, PathBuf)>, String> {
    for folder in path.ancestors().skip(1) {
        let is_own = path.parent() == Some(folder);
        // Packages below these folders belong to nothing further up.
        if !is_own && folder.ends_with("target/package") {
            break;
        }
        if let Some(manifest) = files.toml(&folder.join("Cargo.toml"))? {
            if let Some(workspace) = manifest.at(&["workspace"]) {
                if is_own || !is_excluded(workspace, folder, path) {
                    return Ok(Some((manifest, folder.to_owned())));
                }
            } else if let Some(root) = manifest.at(&["package", "workspace"]).and_then(Value::text) {
                let folder = normal(&folder.join(root));
                return Ok(files.toml(&folder.join("Cargo.toml"))?.map(|manifest| (manifest, folder)));
            }
        }
        if !is_own && folder == home {
            break;
        }
    }
    Ok(None)
}

/// Whether a workspace in `folder` wants to have nothing to do with a path. An entry in `members` that names it wins.
pub fn is_excluded(workspace: &Value, folder: &Path, path: &Path) -> bool {
    let has = |name| {
        let paths = workspace.at(&[name]).and_then(Value::texts).unwrap_or_default();
        paths.iter().any(|own| path.starts_with(folder.join(own)))
    };
    has("exclude") && !has("members")
}

/// The path without `.` and `..`.
pub fn normal(path: &Path) -> PathBuf {
    let mut normal = PathBuf::new();
    for part in path.components() {
        match part {
            Component::CurDir => {}
            Component::ParentDir => {
                normal.pop();
            }
            part => normal.push(part),
        }
    }
    normal
}

/// How a path is written in a folder. Both are absolute.
pub fn relative(path: &Path, folder: &Path) -> String {
    let same = path.components().zip(folder.components()).take_while(|(a, b)| a == b).count();
    let up = folder.components().skip(same).map(|_| Component::ParentDir);
    up.chain(path.components().skip(same)).collect::<PathBuf>().display().to_string()
}

/// A path as a URL writes it, with `%20` for a space.
fn decoded(text: &str) -> String {
    let mut bytes = Vec::with_capacity(text.len());
    let mut rest = text.as_bytes();
    while let Some((byte, tail)) = rest.split_first() {
        let code = text.get(text.len() - tail.len()..).and_then(|tail| tail.get(..2));
        let code = code.filter(|_| *byte == b'%').and_then(|code| u8::from_str_radix(code, 16).ok());
        bytes.push(code.unwrap_or(*byte));
        rest = &tail[2 * usize::from(code.is_some())..];
    }
    String::from_utf8_lossy(&bytes).into_owned()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn paths_are_seen_from_where_they_should() {
        assert_eq!(relative(Path::new("/a/b/LICENSE"), Path::new("/a/b/crates/c")), "../../LICENSE");
        assert_eq!(relative(Path::new("/a/b/c/x"), Path::new("/a/b")), "c/x");
        assert_eq!(normal(Path::new("/a/./b/../c")), Path::new("/a/c"));
        assert_eq!(normal(Path::new("./src/main.rs")), Path::new("src/main.rs"));
        assert_eq!(decoded("/a%20b/%C3%A9/100%"), "/a b/é/100%");
        assert_eq!(decoded("/%zz%2"), "/%zz%2");
    }
}
