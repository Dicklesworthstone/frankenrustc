//! Cargo's configuration: `.cargo/config.toml` of the current folder and of all folders above it, that of Cargo's own
//! folder, and environment variables such as `CARGO_BUILD_RUSTFLAGS`.
//!
//! Which files count and how they are merged follows Cargo at commit 09f5d233d6a3eca7f7eeae6b6d637bf81bc3c00d:
//! `crates/cargo-util-config/src/{loader,config_value,reader,de}.rs`, and for what reaches rustc
//! `src/compiler/build_context/target_info.rs` and `src/context/{mod,target}.rs`. Cfg expressions follow
//! `crates/cargo-platform/src/cfg.rs`. Cargo is available under MIT or Apache-2.0.

use crate::facts::Files;
use crate::value::Value;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::rc::Rc;

/// The variables that this program was started with.
pub type Environment = BTreeMap<String, String>;

/// What the user configured.
pub struct Config<'a> {
    /// From the file that counts least to the one that counts most. The folder is what paths in the file are relative to.
    layers: Vec<(PathBuf, Rc<Value<'static>>)>,
    environment: &'a Environment,
    /// What paths in environment variables are relative to.
    folder: &'a Path,
}

impl<'a> Config<'a> {
    /// Reads the files that count in a folder. `home` is Cargo's own folder.
    pub fn read(
        files: &mut Files,
        folder: &'a Path,
        home: &Path,
        environment: &'a Environment,
    ) -> Result<Self, String> {
        let mut layers = Vec::new();
        let mut is_home_done = false;
        let real = |path: &Path| path.canonicalize().unwrap_or_else(|_| path.to_owned());
        for above in folder.ancestors() {
            let place = above.join(".cargo");
            is_home_done |= real(&place) == real(home);
            add(files, &place, &mut layers)?;
        }
        if !is_home_done {
            add(files, home, &mut layers)?;
        }
        // The nearest file came first.
        layers.reverse();
        Ok(Config { layers: layers.into_iter().flatten().collect(), environment, folder })
    }

    /// The values that files have for a name, from the one that counts least, with the folder of each.
    fn values(&self, path: &[&str]) -> impl DoubleEndedIterator<Item = (&Path, &Value<'static>)> {
        self.layers.iter().filter_map(move |(folder, layer)| Some((folder.as_path(), layer.at(path)?)))
    }

    /// The environment variable that Cargo asks for the same thing.
    fn variable(&self, path: &[&str]) -> Option<&String> {
        let name = path.iter().map(|part| part.replace(['-', '.'], "_").to_uppercase());
        self.environment.get(&format!("CARGO_{}", name.collect::<Vec<_>>().join("_")))
    }

    /// A text, and the folder to which it is relative if it is a path.
    pub fn text(&self, path: &[&str]) -> Option<(&str, &Path)> {
        let of_file = || self.values(path).filter_map(|(folder, value)| Some((value.text()?, folder))).next_back();
        self.variable(path).map(|text| (text.as_str(), self.folder)).or_else(of_file)
    }

    /// A list of words. All lists count, and those in nearer files come later. A single text is split at its spaces.
    fn words(&self, path: &[&str]) -> Option<Vec<String>> {
        let mut words = None;
        for (_, value) in self.values(path) {
            match value.text() {
                Some(text) => words = Some(split(text)),
                None => words.get_or_insert_with(Vec::new).extend(value.texts().unwrap_or_default()),
            }
        }
        if let Some(text) = self.variable(path) {
            words.get_or_insert_with(Vec::new).extend(split(text));
        }
        words
    }

    /// The names that a table has in any file, sorted.
    fn names(&self, path: &[&str]) -> BTreeSet<&str> {
        self.values(path)
            .filter_map(|(_, value)| value.table())
            .flat_map(|table| table.keys().map(|name| name.as_ref()))
            .collect()
    }

    /// Why what we compute from this configuration could differ from what Cargo does, if there is such a reason.
    pub fn check(&self) -> Result<(), String> {
        if let Some(name) = self.names(&["unstable"]).first() {
            return Err(format!("the configuration turns on the unstable feature `{name}`"));
        }
        if let Some(name) = self.environment.keys().find(|name| name.starts_with("CARGO_UNSTABLE_")) {
            return Err(format!("`{name}` turns on an unstable feature"));
        }
        for (name, setting) in [
            ("RUSTC", "rustc"),
            ("RUSTC_WRAPPER", "rustc-wrapper"),
            ("RUSTC_WORKSPACE_WRAPPER", "rustc-workspace-wrapper"),
        ] {
            self.has_no_other(name, setting)?;
        }
        // With `deny` a build fails because of a warning, after everything else went well.
        if let Some((warnings, _)) = self.text(&["build", "warnings"]).filter(|(warnings, _)| *warnings != "warn") {
            return Err(format!("`{warnings}` is configured as `warnings`"));
        }
        for platform in self.names(&["target"]).into_iter().filter(|name| !name.starts_with("cfg(")) {
            let is_table =
                |name: &&str| self.values(&["target", platform, name]).any(|(_, value)| value.table().is_some());
            if let Some(library) = self.names(&["target", platform]).into_iter().find(is_table) {
                return Err(format!("the configuration replaces the build script for the library `{library}`"));
            }
        }
        Ok(())
    }

    /// The same as [`Config::check`], for what only matters if there are doc tests.
    pub fn check_for_doc_tests(&self) -> Result<(), String> {
        self.has_no_other("RUSTDOC", "rustdoc")
    }

    /// An error if the user wants another program in the place of one of the toolchain.
    fn has_no_other(&self, variable: &str, setting: &str) -> Result<(), String> {
        let of_file = || Some(self.text(&["build", setting])?.0);
        match self.environment.get(variable).map(String::as_str).or_else(of_file) {
            Some(value) if !value.is_empty() => Err(format!("`{value}` is configured as `{setting}`")),
            _ => Ok(()),
        }
    }

    /// Whether the configuration names a target platform, as `--target` does.
    pub fn has_platform(&self) -> bool {
        self.variable(&["build", "target"]).is_some() || self.values(&["build", "target"]).next().is_some()
    }

    /// The folder for all results, if a variable or a file names one.
    pub fn target(&self) -> Result<Option<PathBuf>, String> {
        let variable = self.environment.get("CARGO_TARGET_DIR").map(|text| (text.as_str(), self.folder));
        match variable.or_else(|| self.text(&["build", "target-dir"])) {
            Some(("", _)) => Err("the folder for the results is set to an empty text".into()),
            Some((text, folder)) => Ok(Some(folder.join(text))),
            None => Ok(None),
        }
    }

    /// How many jobs there may be at a time: a number or `default`.
    pub fn jobs(&self) -> Option<String> {
        let path = ["build", "jobs"];
        let text = |(_, value): (_, &Value<'static>)| match value {
            Value::Word(text) | Value::Text(text) => Some(text.to_string()),
            _ => None,
        };
        self.variable(&path).cloned().or_else(|| self.values(&path).filter_map(text).next_back())
    }

    /// The names in the `[env]` table. What is in there can depend on whether we have a variable of this name.
    pub fn variable_names(&self) -> impl Iterator<Item = &str> {
        self.names(&["env"]).into_iter()
    }

    /// The `[env]` table: variables for everything that Cargo starts.
    pub fn variables(&self) -> Vec<(String, String)> {
        let mut variables = Vec::new();
        for name in self.names(&["env"]) {
            let is = |what| {
                self.values(&["env", name, what]).filter_map(|(_, value)| value.bool()).next_back() == Some(true)
            };
            let path = ["env", name];
            // `NAME = "value"` or `NAME = { value = "value", … }`
            let mut found = self.values(&path).filter_map(|(folder, value)| {
                let text = value.text().or_else(|| value.at(&["value"])?.text());
                Some((folder, text?))
            });
            let Some((folder, value)) = found.next_back() else { continue };
            if is("force") || !self.environment.contains_key(name) {
                let value = if is("relative") { folder.join(value).display().to_string() } else { value.to_owned() };
                variables.push((name.to_owned(), value));
            }
        }
        variables
    }

    /// The flags that apply to a platform: `rustflags` for rustc, or `rustdocflags`. `cfg` is what rustc says about the
    /// platform. As long as we do not know that, no `target.'cfg(…)'` applies, not even `cfg(not(windows))`.
    pub fn flags(&self, setting: &str, platform: &str, cfg: Option<&[Cfg]>) -> Vec<String> {
        // The first of these that is there wins. They do not add up.
        let variable = setting.to_uppercase();
        if let Some(text) = self.environment.get(&format!("CARGO_ENCODED_{variable}")) {
            return if text.is_empty() { Vec::new() } else { text.split('\x1F').map(str::to_owned).collect() };
        }
        if let Some(text) = self.environment.get(&variable) {
            return text.split(' ').map(str::trim).filter(|word| !word.is_empty()).map(str::to_owned).collect();
        }
        let mut flags = self.words(&["target", platform, setting]).unwrap_or_default();
        for condition in cfg.into_iter().flat_map(|cfg| self.conditions(cfg)) {
            flags.extend(self.words(&["target", condition, setting]).unwrap_or_default());
        }
        if flags.is_empty() { self.words(&["build", setting]).unwrap_or_default() } else { flags }
    }

    /// The program that the user wants for starting programs and tests on a platform, without its arguments.
    pub fn runner(&self, platform: &str, cfg: &[Cfg]) -> Option<String> {
        let mut names = std::iter::once(platform).chain(self.conditions(cfg));
        names.find_map(|name| Some(self.words(&["target", name, "runner"])?.first().cloned().unwrap_or_default()))
    }

    /// The profile for a build if the command names none.
    pub fn default_profile(&self) -> Option<&str> {
        Some(self.text(&["build", "profile"])?.0)
    }

    /// The linker for a platform, if somebody chose one.
    pub fn linker(&self, platform: &str, cfg: &[Cfg]) -> Result<Option<String>, String> {
        let find = |name: &str| {
            let (text, folder) = self.text(&["target", name, "linker"])?;
            // Without a slash it is a program that `PATH` finds.
            Some(if text.contains('/') { folder.join(text).display().to_string() } else { text.to_owned() })
        };
        if let Some(linker) = find(platform) {
            return Ok(Some(linker));
        }
        let mut linkers = self.conditions(cfg).filter_map(find);
        let linker = linkers.next();
        if linkers.next().is_some() { Err("several linkers apply to this platform".into()) } else { Ok(linker) }
    }

    /// The names of the tables `target.'cfg(…)'` that apply, sorted.
    fn conditions(&self, cfg: &[Cfg]) -> impl Iterator<Item = &str> {
        self.names(&["target"]).into_iter().filter(move |name| applies(name, cfg))
    }

    /// The value of a setting of a profile, for example what it inherits from.
    pub fn profile(&self, profile: &str, setting: &str) -> Option<&str> {
        Some(self.text(&["profile", profile, setting])?.0)
    }

    /// The packages that `[patch]` and `paths` put in the place of others.
    pub fn patches(&self) -> Vec<PathBuf> {
        let mut patches = Vec::new();
        for (folder, value) in self.values(&["paths"]) {
            patches.extend(value.texts().unwrap_or_default().iter().map(|path| folder.join(path)));
        }
        for (folder, value) in self.values(&["patch"]) {
            let tables = value.table().into_iter().flat_map(|sources| sources.values()).filter_map(Value::table);
            let paths =
                tables.flat_map(|packages| packages.values()).filter_map(|package| package.at(&["path"])?.text());
            patches.extend(paths.map(|path| folder.join(path)));
        }
        patches
    }
}

/// Reads the configuration file of a folder, and puts it behind the files that it includes.
fn add(files: &mut Files, folder: &Path, layers: &mut Vec<Vec<(PathBuf, Rc<Value<'static>>)>>) -> Result<(), String> {
    // The old name without an extension wins.
    for name in ["config", "config.toml"] {
        let mut found = Vec::new();
        if load(files, &folder.join(name), &mut Vec::new(), &mut found)? {
            layers.push(found);
            break;
        }
    }
    Ok(())
}

/// Whether there is such a file.
fn load(
    files: &mut Files,
    path: &Path,
    outer: &mut Vec<PathBuf>,
    found: &mut Vec<(PathBuf, Rc<Value<'static>>)>,
) -> Result<bool, String> {
    if outer.contains(&path.to_owned()) {
        return Err(format!("{}: the file includes itself", path.display()));
    }
    let Some(table) = files.toml(path)? else { return Ok(false) };
    outer.push(path.to_owned());
    let folder = path.parent().unwrap_or(path);
    for include in table.at(&["include"]).and_then(Value::list).unwrap_or_default() {
        let name = include.text().or_else(|| include.at(&["path"])?.text());
        let name = name.ok_or_else(|| format!("{}: an `include` without a path", path.display()))?;
        load(files, &folder.join(name), outer, found)?;
    }
    outer.pop();
    // Paths in `.cargo/config.toml` are relative to the folder that has `.cargo` in it.
    found.push((folder.parent().unwrap_or(folder).to_owned(), table));
    Ok(true)
}

fn split(text: &str) -> Vec<String> {
    text.split_whitespace().map(str::to_owned).collect()
}

/// `unix`, or `target_os="linux"` with its value.
pub type Cfg = (String, Option<String>);

/// Reads a line that `rustc --print cfg` printed.
pub fn cfg(line: &str) -> Cfg {
    match line.split_once('=') {
        Some((name, value)) => (name.to_owned(), Some(value.trim_matches('"').to_owned())),
        None => (line.to_owned(), None),
    }
}

/// Whether the condition `cfg(…)` is true. What is no such condition, or is not valid, never is.
fn applies(condition: &str, cfg: &[Cfg]) -> bool {
    let inner = condition.strip_prefix("cfg(").and_then(|rest| rest.strip_suffix(')'));
    let Some(words) = inner.and_then(words) else { return false };
    let mut at = 0;
    let value = holds(&words, &mut at, cfg);
    at == words.len() && value == Some(true)
}

#[derive(Debug, PartialEq)]
enum Word<'a> {
    /// `(`, `)`, `,` or `=`
    Sign(char),
    Name(&'a str),
    /// `r#name`, which never is an operator.
    Raw(&'a str),
    Text(&'a str),
}

fn words(text: &str) -> Option<Vec<Word<'_>>> {
    let mut words = Vec::new();
    let mut rest = text.trim_start_matches(' ');
    while let Some(first) = rest.chars().next() {
        let (word, end) = match first {
            '(' | ')' | ',' | '=' => (Word::Sign(first), 1),
            '"' => {
                let end = 1 + rest[1..].find('"')?;
                (Word::Text(&rest[1..end]), end + 1)
            }
            _ => {
                let start = if rest.starts_with("r#") { 2 } else { 0 };
                let is_part = |c: char| c == '_' || c.is_ascii_alphanumeric();
                let end = rest[start..].find(|c| !is_part(c)).map_or(rest.len(), |end| start + end);
                let name = &rest[start..end];
                if name.is_empty() || name.starts_with(|c: char| c.is_ascii_digit()) {
                    return None;
                }
                (if start == 0 { Word::Name(name) } else { Word::Raw(name) }, end)
            }
        };
        words.push(word);
        rest = rest[end..].trim_start_matches(' ');
    }
    Some(words)
}

/// The value of the expression that starts at a word. Nothing if it is not valid.
fn holds(words: &[Word], at: &mut usize, cfg: &[Cfg]) -> Option<bool> {
    let word = words.get(*at)?;
    *at += 1;
    let takes = |sign: char, at: &mut usize| {
        let is_next = words.get(*at) == Some(&Word::Sign(sign));
        *at += usize::from(is_next);
        is_next
    };
    match word {
        Word::Name(name @ ("all" | "any")) => {
            let is_all = *name == "all";
            let mut value = is_all;
            if !takes('(', at) {
                return None;
            }
            while !takes(')', at) {
                let part = holds(words, at, cfg)?;
                value = if is_all { value & part } else { value | part };
                if !takes(',', at) {
                    return takes(')', at).then_some(value);
                }
            }
            Some(value)
        }
        Word::Name("not") => {
            if !takes('(', at) {
                return None;
            }
            let value = holds(words, at, cfg)?;
            takes(')', at).then_some(!value)
        }
        Word::Name(name) | Word::Raw(name) => {
            if takes('=', at) {
                let Some(Word::Text(value)) = words.get(*at) else { return None };
                *at += 1;
                return Some(cfg.iter().any(|(own, own_value)| own == name && own_value.as_deref() == Some(value)));
            }
            match *name {
                "true" => Some(true),
                "false" => Some(false),
                name => Some(cfg.iter().any(|(own, value)| own == name && value.is_none())),
            }
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::toml;

    #[test]
    fn a_platform_has_one_linker() {
        let environment = BTreeMap::new();
        let linker = |text: &str| {
            let layer = Rc::new(toml::read(text).expect("TOML").into_owned());
            let config =
                Config { layers: vec![("/w".into(), layer)], environment: &environment, folder: Path::new("/w") };
            config.linker("the-platform", &[cfg("unix"), cfg("target_os=\"linux\"")])
        };
        let unix = "[target.'cfg(unix)']\nlinker = \"tools/cc\"\n";
        let linux = "[target.'cfg(target_os = \"linux\")']\nlinker = \"clang\"\n";
        let windows = "[target.'cfg(windows)']\nlinker = \"link\"\n";
        let named = "[target.the-platform]\nlinker = \"own-cc\"\n";
        assert_eq!(linker(windows), Ok(None));
        assert_eq!(linker(&[unix, windows].concat()), Ok(Some("/w/tools/cc".into())));
        assert!(linker(&[unix, linux].concat()).is_err_and(|why| why.contains("several linkers")));
        // The name of the platform decides before any condition.
        assert_eq!(linker(&[unix, linux, named].concat()), Ok(Some("own-cc".into())));
    }

    #[test]
    fn conditions_are_what_cargo_makes_of_them() {
        let platform = [
            "unix",
            "target_os=\"linux\"",
            "target_family=\"unix\"",
            "target_feature=\"sse2\"",
            "target_feature=\"fxsr\"",
        ];
        let platform = platform.map(cfg);
        for (condition, is_true) in [
            ("cfg(unix)", true),
            ("cfg(windows)", false),
            ("cfg(target_os = \"linux\")", true),
            ("cfg(target_os = \"macos\")", false),
            ("cfg(target_feature=\"fxsr\")", true),
            ("cfg(target_os)", false),
            ("cfg(not(windows))", true),
            ("cfg(all(unix, not(target_os = \"macos\")))", true),
            ("cfg(all(unix, windows))", false),
            ("cfg(any(windows, target_os = \"linux\",))", true),
            ("cfg(all())", true),
            ("cfg(any())", false),
            ("cfg( any ( unix ) )", true),
            ("cfg(true)", true),
            ("cfg(false)", false),
            ("cfg(r#unix)", true),
            ("cfg(all)", false),
            ("cfg(unix windows)", false),
            ("cfg(all(unix)", false),
            ("cfg(not(windows, windows))", false),
            ("cfg(target_os = linux)", false),
            ("cfg(1unix)", false),
            ("cfg()", false),
            ("unix", false),
        ] {
            assert_eq!(applies(condition, &platform), is_true, "{condition}");
        }
    }
}
