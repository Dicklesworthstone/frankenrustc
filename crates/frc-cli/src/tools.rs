//! The toolchain of a project, and the programs of frc that go with it.
//!
//! Which toolchain it is, rustup decides, from a variable, files named `rust-toolchain` and its own settings. Asking it, and
//! asking rustc and Igor for their versions, takes longer than a build with nothing to do. So the answers are kept, with
//! the facts on which they rest.

use asupersync::cx::Cx;
use frc_cargo::config::Environment;
use frc_cargo::facts::{Fact, Files, digest};
use frc_cargo::json;
use frc_cargo::tools::run;
use frc_cargo::value::{Table, Value};
use std::path::{Path, PathBuf};
use std::{env, fs, io};

/// The variable in which the system looks for folders with shared libraries.
pub const LIBRARY_PATH: &str = "LD_LIBRARY_PATH";

/// The date of the first nightly whose front end has two threads by itself (plan §1).
const PARALLEL_SINCE: &str = "2026-11-14";

/// What a build needs besides the project.
#[derive(Clone, Debug, PartialEq)]
pub struct Tools {
    /// The folder of the toolchain.
    pub sysroot: PathBuf,
    /// The programs themselves, and not those of rustup that look for the right ones.
    pub cargo: PathBuf,
    pub rustc: PathBuf,
    /// What `rustc -vV` says.
    pub version: String,
    /// Or why there is none.
    pub igor: Result<Igor, String>,
}

/// The program `frc-igor`: rustc, with frc's machine code.
#[derive(Clone, Debug, PartialEq)]
pub struct Igor {
    pub path: PathBuf,
    /// What the rustc in it says with `-vV`.
    pub version: String,
    /// What Igor says about itself. Another program says something else.
    pub identity: String,
}

impl Tools {
    /// Our own platform, as rustc calls it.
    pub fn host(&self) -> &str {
        self.version.lines().find_map(|line| line.strip_prefix("host: ")).unwrap_or_default()
    }

    /// Whether rustc's front end works with several threads unless it is told otherwise. Before, that was an experiment.
    pub fn is_parallel(&self) -> bool {
        let value = |name: &str| self.version.lines().find_map(|line| line.strip_prefix(name)).unwrap_or_default();
        let date = value("commit-date: ");
        // Somebody who has built rustc may have no date.
        value("release: ").ends_with("-nightly") && date.starts_with('2') && date >= PARALLEL_SINCE
    }

    /// The folder with the libraries of rustc itself. Igor needs them.
    pub fn libraries(&self) -> PathBuf {
        self.sysroot.join("lib")
    }

    /// Finds the tools for a project, by asking them or in what is kept in a folder. An error says what does not work.
    pub async fn find(cx: &Cx, folder: &Path, environment: &Environment, kept: &Path) -> Result<Tools, String> {
        let rustc = in_path("rustc", environment).ok_or("there is no `rustc`")?;
        let igor = igor(environment);
        let mut files = Files::new(Path::new(""));
        files.stamp(&rustc);
        igor.iter().for_each(|igor| files.stamp(igor));
        for folder in folder.ancestors() {
            files.text(&folder.join("rust-toolchain"));
            files.text(&folder.join("rust-toolchain.toml"));
        }
        let rustup = environment.get("RUSTUP_HOME").map(PathBuf::from);
        let rustup = rustup.or_else(|| Some(Path::new(environment.get("HOME")?).join(".rustup")));
        rustup.iter().for_each(|rustup| files.text(&rustup.join("settings.toml")));

        let variables = ["RUSTUP_TOOLCHAIN", "RUSTUP_HOME", "HOME", "CARGO"].map(|name| environment.get(name));
        let key = digest(format!("1 {folder:?} {rustc:?} {igor:?} {variables:?}").as_bytes());
        let file = kept.join(format!("tools-{}.json", &key[..16]));
        if let Some(tools) = fs::read_to_string(&file).ok().and_then(|text| read(&json::read(&text).ok()?)) {
            return Ok(tools);
        }

        let sysroot = ask(cx, &rustc, &["--print", "sysroot"], Some(folder), environment).await?;
        let sysroot = PathBuf::from(sysroot.trim_end());
        let rustc = sysroot.join("bin/rustc");
        files.stamp(&rustc);
        let version = ask(cx, &rustc, &["-vV"], None, environment).await?;
        let mut tools =
            Tools { cargo: cargo(&sysroot, environment)?, sysroot, rustc, version, igor: Err(String::new()) };
        files.stamp(&tools.cargo);
        tools.igor = match igor {
            Some(path) => ask_igor(cx, &tools, path, environment).await,
            None => Err("there is no `frc-igor` beside `frc`, and `FRC_IGOR` names none".into()),
        };
        // Without the file the same is asked again next time.
        if tools.igor.is_ok() {
            drop(write(&file, &tools, &files.into_facts()));
        }
        Ok(tools)
    }
}

/// The first program with a name in `PATH`.
pub fn in_path(name: &str, environment: &Environment) -> Option<PathBuf> {
    env::split_paths(environment.get("PATH")?).map(|folder| folder.join(name)).find(|path| path.is_file())
}

/// The one that a variable names, or the one beside this program.
fn igor(environment: &Environment) -> Option<PathBuf> {
    if let Some(path) = environment.get("FRC_IGOR") {
        return Some(path.into()).filter(|path: &PathBuf| path.is_file());
    }
    let own = env::current_exe().and_then(fs::canonicalize).ok()?;
    Some(own.with_file_name("frc-igor")).filter(|path| path.is_file())
}

/// The Cargo of a toolchain. If one has started us, it can have another name.
fn cargo(sysroot: &Path, environment: &Environment) -> Result<PathBuf, String> {
    let folder = sysroot.join("bin");
    let ours = environment.get("CARGO").map(PathBuf::from).filter(|path| path.parent() == Some(&folder));
    let cargo = ours.or_else(|| Some(folder.join("cargo"))).filter(|path| path.is_file());
    cargo.or_else(|| in_path("cargo", environment)).ok_or_else(|| "there is no `cargo`".into())
}

async fn ask_igor(cx: &Cx, tools: &Tools, path: PathBuf, environment: &Environment) -> Result<Igor, String> {
    let mut environment = environment.clone();
    add_folder(&mut environment, &tools.libraries());
    let said = ask(cx, &path, &["-vV"], None, &environment).await?;
    let (own, version): (Vec<&str>, Vec<&str>) = said.lines().partition(|line| line.starts_with("igor: "));
    let [identity] = own[..] else { return Err(format!("{} says nothing about itself", path.display())) };
    let version = version.iter().flat_map(|line| [*line, "\n"]).collect();
    Ok(Igor { path, version, identity: identity.to_owned() })
}

/// Lets the system look for shared libraries in one more folder, after all others.
pub fn add_folder(environment: &mut Environment, folder: &Path) {
    let before = environment.get(LIBRARY_PATH).filter(|before| !before.is_empty());
    let all = before.map_or_else(|| folder.display().to_string(), |before| format!("{before}:{}", folder.display()));
    environment.insert(LIBRARY_PATH.to_owned(), all);
}

/// What a program prints.
async fn ask(
    cx: &Cx,
    program: &Path,
    arguments: &[&str],
    folder: Option<&Path>,
    environment: &Environment,
) -> Result<String, String> {
    let name = format!("`{} {}`", program.display(), arguments.join(" "));
    let answer = run(cx, program, arguments, folder, environment).await;
    let answer = answer.map_err(|why| format!("{name} does not work: {why}"))?;
    match String::from_utf8(answer.stdout) {
        Ok(text) if answer.status.success() => Ok(text),
        _ => Err(format!("{name} does not work: {}", String::from_utf8_lossy(&answer.stderr).trim())),
    }
}

fn write(file: &Path, tools: &Tools, facts: &[Fact]) -> io::Result<()> {
    let text = |text: &str| Value::Text(text.to_owned().into());
    let path = |path: &Path| text(&path.display().to_string());
    let Ok(igor) = &tools.igor else { return Ok(()) };
    let table: Table = [
        ("sysroot", path(&tools.sysroot)),
        ("cargo", path(&tools.cargo)),
        ("rustc", path(&tools.rustc)),
        ("version", text(&tools.version)),
        ("igor", Value::List(vec![path(&igor.path), text(&igor.version), text(&igor.identity)])),
        ("facts", Value::List(facts.iter().map(Fact::write).collect())),
    ]
    .into_iter()
    .map(|(name, value)| (name.into(), value))
    .collect();
    let mut written = String::new();
    json::write(&Value::Table(table), &mut written);
    replace(file, &written)
}

/// Writes a file. Whoever reads it at the same time sees the old one or the new one.
pub fn replace(file: &Path, text: &str) -> io::Result<()> {
    fs::create_dir_all(file.parent().unwrap_or(Path::new(".")))?;
    let new = file.with_extension(format!("{}.new", std::process::id()));
    fs::write(&new, text)?;
    fs::rename(&new, file)
}

/// What was kept, if nothing has changed.
fn read(file: &Value) -> Option<Tools> {
    if !file.at(&["facts"])?.list()?.iter().all(|fact| Fact::read(fact).is_some_and(|fact| fact.holds())) {
        return None;
    }
    let text = |name: &str| file.at(&[name])?.text().map(str::to_owned);
    let [path, version, identity] = &file.at(&["igor"])?.texts()?[..] else { return None };
    Some(Tools {
        sysroot: text("sysroot")?.into(),
        cargo: text("cargo")?.into(),
        rustc: text("rustc")?.into(),
        version: text("version")?,
        igor: Ok(Igor { path: path.into(), version: version.clone(), identity: identity.clone() }),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_new_versions_get_more_threads() {
        for (release, date, is_parallel) in [
            ("1.103.0-nightly", "2026-12-25", true),
            ("1.103.0-nightly", "2026-11-14", true),
            ("1.103.0-nightly", "2026-11-13", false),
            ("1.104.0-nightly", "2027-01-20", true),
            ("1.103.0-beta.2", "2027-01-20", false),
            ("1.103.0", "2027-03-01", false),
            ("1.103.0-nightly", "unknown", false),
        ] {
            let version = format!("rustc {release}\nbinary: rustc\ncommit-date: {date}\nrelease: {release}\n");
            let (sysroot, cargo, rustc) = (PathBuf::new(), PathBuf::new(), PathBuf::new());
            let tools = Tools { sysroot, cargo, rustc, version, igor: Err(String::new()) };
            assert_eq!(tools.is_parallel(), is_parallel, "{release} {date}");
        }
    }

    #[test]
    fn folders_for_libraries_come_after_those_of_the_user() {
        let mut environment = Environment::new();
        add_folder(&mut environment, Path::new("/a"));
        assert_eq!(environment[LIBRARY_PATH], "/a");
        add_folder(&mut environment, Path::new("/b"));
        assert_eq!(environment[LIBRARY_PATH], "/a:/b");
    }
}
