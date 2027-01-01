//! What was true when a unit was built. As long as it still is, the results are used again.
//!
//! rustc says which files and variables it has read, and the digest of each file as it read it. So it does not matter when a
//! file was written, only what it says. Its time is used to look into as few files as possible. Packages that Cargo has
//! downloaded never change, as with Cargo.

use crate::report::Diagnostic;
use crate::tools::replace;
use frc_cargo::facts::digest;
use frc_cargo::json;
use frc_cargo::value::{Table, Value};
use std::collections::BTreeMap;
use std::io;
use std::path::{Path, PathBuf};
use std::time::{Duration, SystemTime};
use std::{fs, str};

/// The length of a file and when it was last changed, in nanoseconds.
pub type Stamp = (u64, u128);

/// A file that was read.
#[derive(Clone, Debug, PartialEq)]
pub struct Source {
    pub path: PathBuf,
    /// The SHA-256 of what it said.
    pub digest: String,
    /// Not there if somebody may have changed the file in the meantime.
    pub stamp: Option<Stamp>,
}

/// The files of a package, for a build script that does not say what it reads.
#[derive(Clone, Debug, PartialEq)]
pub struct Whole {
    pub folder: PathBuf,
    /// Cargo's folder for results, which does not count.
    pub target: PathBuf,
    /// How all of it looked. Empty if it cannot be trusted.
    pub look: String,
}

#[derive(Clone, Debug, Default, PartialEq)]
pub struct Record {
    /// A digest of the command and of everything that was built before, by [`Record::id`].
    pub inputs: String,
    /// Which results these are. What was built with them needs the same ones.
    pub id: String,
    pub sources: Vec<Source>,
    /// What these variables said, if they were there.
    pub variables: Vec<(String, Option<String>)>,
    /// For a build script: what it wants to be looked at, and how that looked.
    pub watched: Vec<(PathBuf, String)>,
    pub package: Option<Whole>,
    pub results: Vec<(PathBuf, Stamp)>,
    /// What a build script printed for Cargo.
    pub said: String,
    /// What the user has to see again.
    pub diagnostics: Vec<Diagnostic>,
}

pub fn stamp(path: &Path) -> Option<Stamp> {
    let data = fs::metadata(path).ok()?;
    Some((data.len(), since_1970(data.modified().ok()?)))
}

fn since_1970(time: SystemTime) -> u128 {
    time.duration_since(SystemTime::UNIX_EPOCH).unwrap_or_default().as_nanos()
}

/// The stamp of a file that was read after a moment. None if it was changed since then, as far as its time can tell.
fn stamp_before(path: &Path, start: SystemTime) -> Option<Stamp> {
    // The clock for files runs in steps. In some file systems these are whole seconds.
    let sure = |(_, time): &Stamp| {
        let step = if time.is_multiple_of(1_000_000_000) { Duration::from_secs(2) } else { Duration::from_millis(50) };
        time + step.as_nanos() < since_1970(start)
    };
    stamp(path).filter(sure)
}

impl Record {
    /// Whether everything is as it was. `variable` knows the variables that the program would get now.
    pub fn holds<'v>(&self, inputs: &str, variable: impl Fn(&str) -> Option<&'v String>) -> bool {
        self.inputs == inputs
            && self.variables.iter().all(|(name, value)| variable(name) == value.as_ref())
            && self.results.iter().all(|(path, before)| stamp(path) == Some(*before))
            && self.sources.iter().all(Source::holds)
            && self.watched.iter().all(|(path, before)| look(path).is_some_and(|now| now == *before))
            && self.package.as_ref().is_none_or(|package| look_around(&package.folder, &package.target) == package.look)
    }

    /// Reads a record. None if there is no complete one.
    pub fn read(file: &Path) -> Option<Record> {
        let text = fs::read_to_string(file).ok()?;
        let record = json::read(&text).ok()?;
        let list = |name: &str| record.at(&[name]).and_then(Value::list);
        let stamp = |length: &Value, time: &Value| -> Option<Stamp> {
            Some((length.text()?.parse().ok()?, time.text()?.parse().ok()?))
        };
        let text = |name: &str| record.at(&[name])?.text().map(str::to_owned);
        Some(Record {
            inputs: text("inputs")?,
            id: text("id")?,
            sources: list("sources")?
                .iter()
                .map(|source| {
                    let [path, digest, stamps @ ..] = source.list()? else { return None };
                    let stamp = if let [length, time] = stamps { Some(stamp(length, time)?) } else { None };
                    Some(Source { path: path.text()?.into(), digest: digest.text()?.to_owned(), stamp })
                })
                .collect::<Option<_>>()?,
            variables: list("variables")?
                .iter()
                .map(|variable| {
                    let [name, value @ ..] = &variable.texts()?[..] else { return None };
                    Some((name.clone(), value.first().cloned()))
                })
                .collect::<Option<_>>()?,
            watched: list("watched")?
                .iter()
                .map(|watched| {
                    let [path, look] = &watched.texts()?[..] else { return None };
                    Some((path.into(), look.clone()))
                })
                .collect::<Option<_>>()?,
            package: match &record.at(&["package"])?.texts()?[..] {
                [] => None,
                [folder, target, look] => {
                    Some(Whole { folder: folder.into(), target: target.into(), look: look.clone() })
                }
                _ => return None,
            },
            results: list("results")?
                .iter()
                .map(|result| {
                    let [path, length, time] = result.list()? else { return None };
                    Some((path.text()?.into(), stamp(length, time)?))
                })
                .collect::<Option<_>>()?,
            said: text("said")?,
            diagnostics: list("diagnostics")?
                .iter()
                .map(|diagnostic| {
                    let [level, text, fix @ ..] = &diagnostic.texts()?[..] else { return None };
                    Some(Diagnostic { level: level.clone(), text: text.clone(), can_fix: !fix.is_empty() })
                })
                .collect::<Option<_>>()?,
        })
    }

    pub fn write(&self, file: &Path) -> io::Result<()> {
        fn list<'a>(texts: impl IntoIterator<Item = String>) -> Value<'a> {
            Value::List(texts.into_iter().map(|text| Value::Text(text.into())).collect())
        }
        let path = |path: &Path| path.display().to_string();
        let sources = self.sources.iter().map(|source| {
            let stamp = source.stamp.iter().flat_map(|(length, time)| [length.to_string(), time.to_string()]);
            list([path(&source.path), source.digest.clone()].into_iter().chain(stamp))
        });
        let variables =
            self.variables.iter().map(|(name, value)| list([name.clone()].into_iter().chain(value.clone())));
        let watched = self.watched.iter().map(|(watched, look)| list([path(watched), look.clone()]));
        let package = self.package.iter();
        let package = package.flat_map(|whole| [path(&whole.folder), path(&whole.target), whole.look.clone()]);
        let results =
            self.results.iter().map(|(file, (length, time))| list([path(file), length.to_string(), time.to_string()]));
        let diagnostics = self.diagnostics.iter().map(|Diagnostic { level, text, can_fix }| {
            list([level.clone(), text.clone()].into_iter().chain(can_fix.then(|| "fix".to_owned())))
        });
        let table: Table = BTreeMap::from([
            ("inputs".into(), Value::Text(self.inputs.as_str().into())),
            ("id".into(), Value::Text(self.id.as_str().into())),
            ("sources".into(), Value::List(sources.collect())),
            ("variables".into(), Value::List(variables.collect())),
            ("watched".into(), Value::List(watched.collect())),
            ("package".into(), list(package)),
            ("results".into(), Value::List(results.collect())),
            ("said".into(), Value::Text(self.said.as_str().into())),
            ("diagnostics".into(), Value::List(diagnostics.collect())),
        ]);
        let mut text = String::new();
        json::write(&Value::Table(table), &mut text);
        replace(file, &text)
    }

    /// Takes over what rustc wrote down about its input: the variables, and the files if they can change. `start` is when it
    /// was started, and `folder` where.
    pub fn add_sources(&mut self, text: &str, folder: &Path, start: SystemTime, can_change: bool) -> io::Result<()> {
        let mut digests: BTreeMap<PathBuf, Option<String>> = BTreeMap::new();
        for line in text.lines() {
            if let Some(variable) = line.strip_prefix("# env-dep:") {
                let (name, value) =
                    variable.split_once('=').map_or((variable, None), |(name, value)| (name, Some(value)));
                self.variables.push((whole(name), value.map(whole)));
            } else if let Some(source) = line.strip_prefix("# checksum:sha256=") {
                // `# checksum:sha256=DIGEST file_len:LENGTH PATH`
                let mut parts = source.splitn(3, ' ');
                if let (Some(digest), Some(_), Some(path)) = (parts.next(), parts.next(), parts.next()) {
                    digests.insert(folder.join(path), Some(digest.to_owned()));
                }
            } else if let Some(path) = line.strip_suffix(':').filter(|path| !path.starts_with('#')) {
                // A rule that makes nothing. There is one for each file that was read.
                digests.entry(folder.join(path.replace("\\ ", " "))).or_default();
            }
        }
        for (path, known) in digests.into_iter().filter(|_| can_change) {
            let stamp = stamp_before(&path, start);
            // If rustc does not know the digest, the file is read again. Then it must not have changed.
            let digest = match known {
                Some(digest) => digest,
                None if stamp.is_some() => digest(&fs::read(&path)?),
                None => String::new(),
            };
            self.sources.push(Source { path, digest, stamp });
        }
        Ok(())
    }

    /// Notes how the files and folders look that a build script wants to be run again for. One that is not there, or that was
    /// changed while the script ran, never looks the same again, as with Cargo.
    pub fn watch(&mut self, paths: impl IntoIterator<Item = PathBuf>, start: SystemTime) {
        for path in paths {
            let mut is_sure = true;
            walk(&path, &mut |file, _| is_sure &= stamp_before(file, start).is_some());
            let look = look(&path).filter(|_| is_sure).unwrap_or_default();
            self.watched.push((path, look));
        }
    }

    /// Does the same for all files of a package. A link to nothing is no change there, as with Cargo, until something is at
    /// its end.
    pub fn watch_package(&mut self, folder: &Path, target: &Path, start: SystemTime) {
        let is_sure = |file: &PathBuf| stamp(file).is_none() || stamp_before(file, start).is_some();
        let is_sure = package_files(folder, target).iter().all(is_sure);
        let look = if is_sure { look_around(folder, target) } else { String::new() };
        self.package = Some(Whole { folder: folder.to_owned(), target: target.to_owned(), look });
    }
}

/// How all files of a package look.
fn look_around(folder: &Path, target: &Path) -> String {
    let files = package_files(folder, target);
    let lines = files.iter().map(|file| format!("{}\n{:?}\n", file.display(), stamp(file)));
    digest(lines.collect::<String>().as_bytes())
}

impl Source {
    fn holds(&self) -> bool {
        let now = stamp(&self.path);
        now.is_some() && (now == self.stamp || fs::read(&self.path).is_ok_and(|bytes| digest(&bytes) == self.digest))
    }
}

/// How a file or a folder with everything in it looks. None if nothing is there.
fn look(path: &Path) -> Option<String> {
    let mut all = String::new();
    walk(path, &mut |file, (length, time)| all.push_str(&format!("{}\n{length} {time}\n", file.display())));
    (!all.is_empty()).then(|| digest(all.as_bytes()))
}

/// Calls something for a file, or for each file and folder below a folder and itself, in the order of their names.
fn walk(path: &Path, each: &mut impl FnMut(&Path, Stamp)) {
    let Some(stamp) = stamp(path) else { return };
    let is_folder = path.is_dir();
    // The time of a folder changes if something in it gets a name. Its length says nothing.
    each(path, if is_folder { (0, stamp.1) } else { stamp });
    if is_folder {
        let mut inside: Vec<PathBuf> =
            fs::read_dir(path).into_iter().flatten().flatten().map(|entry| entry.path()).collect();
        inside.sort();
        // A link to a folder further up would never end.
        inside.iter().filter(|path| !(path.is_symlink() && path.is_dir())).for_each(|path| walk(path, each));
    }
}

/// The files of a package. What other programs keep in it does not count, and neither do packages inside it.
fn package_files(folder: &Path, target: &Path) -> Vec<PathBuf> {
    let mut found = Vec::new();
    for entry in fs::read_dir(folder).into_iter().flatten().flatten() {
        let (path, name) = (entry.path(), entry.file_name());
        let is_hidden = name.as_encoded_bytes().starts_with(b".");
        if is_hidden || path == target || name == "target" {
            continue;
        }
        if !path.is_dir() {
            found.push(path);
        } else if !path.is_symlink() && !path.join("Cargo.toml").exists() {
            found.extend(package_files(&path, target));
        }
    }
    found.sort();
    found
}

/// Takes the marks out of a variable that rustc wrote into a comment.
fn whole(text: &str) -> String {
    let mut whole = String::with_capacity(text.len());
    let mut letters = text.chars();
    while let Some(letter) = letters.next() {
        whole.push(match letter {
            '\\' => match letters.next() {
                Some('n') => '\n',
                Some('r') => '\r',
                Some(other) => other,
                None => '\\',
            },
            other => other,
        });
    }
    whole
}

/// A digest of all that is in a folder, if it is not much: of the names and of what the files say.
pub fn contents(folder: &Path, most: u64) -> Option<String> {
    let mut all = Vec::new();
    let mut left = most;
    let mut is_complete = true;
    walk(folder, &mut |path, (length, _)| {
        let inside = path.strip_prefix(folder).unwrap_or(path);
        all.extend_from_slice(format!("{}\n", inside.display()).as_bytes());
        if path.is_dir() || !is_complete {
            return;
        }
        match left.checked_sub(length).and_then(|now| Some((now, fs::read(path).ok()?))) {
            Some((now, bytes)) => {
                left = now;
                all.extend_from_slice(digest(&bytes).as_bytes());
            }
            None => is_complete = false,
        }
    });
    is_complete.then(|| digest(&all))
}
