//! What was true when a unit was built. As long as it still is, the results are used again.
//!
//! rustc says which files and variables it has read, and the digest of each file as it read it. So it does not matter when a
//! file was written, only what it says. Its time is used to look into as few files as possible. Packages that Cargo has
//! downloaded never change, as with Cargo.

use crate::report::Diagnostic;
use crate::tools::replace;
use frc_cargo::facts::digest;
use frc_cargo::json;
use frc_cargo::listing::leads_back;
use frc_cargo::value::{Table, Value};
use std::collections::BTreeMap;
use std::fs::{self, Metadata};
use std::io;
use std::iter;
use std::path::{Path, PathBuf};
use std::time::{Duration, SystemTime};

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

#[derive(Clone, Debug, Default, PartialEq)]
pub struct Record {
    /// A digest of the command and of everything that was built before, by [`Record::id`].
    pub inputs: String,
    /// Which results these are. What was built with them needs the same ones.
    pub id: String,
    pub sources: Vec<Source>,
    /// What these variables said, if they were there.
    pub variables: Vec<(String, Option<String>)>,
    /// For a build script: what it wants to be looked at, and how that looked, by [`look`].
    pub watched: Vec<(PathBuf, String)>,
    /// For a build script that does not say what it reads: how all files of its package looked, by [`look`]. For results of
    /// rustc in the store the same, by [`look_at`](crate::common::look_at).
    pub package: Option<String>,
    pub results: Vec<(PathBuf, Stamp)>,
    /// What a build script printed for Cargo.
    pub said: String,
    /// What the user has to see again.
    pub diagnostics: Vec<Diagnostic>,
}

pub fn stamp(path: &Path) -> Option<Stamp> {
    stamp_of(&fs::metadata(path).ok()?)
}

fn stamp_of(data: &Metadata) -> Option<Stamp> {
    Some((data.len(), since_1970(data.modified().ok()?)))
}

fn since_1970(time: SystemTime) -> u128 {
    time.duration_since(SystemTime::UNIX_EPOCH).unwrap_or_default().as_nanos()
}

/// Whether something that was read after a moment has not been changed since then, as far as its time can tell.
fn is_before((_, time): &Stamp, start: SystemTime) -> bool {
    // The clock for files runs in steps. In some file systems these are whole seconds.
    let step = if time.is_multiple_of(1_000_000_000) { Duration::from_secs(2) } else { Duration::from_millis(50) };
    time + step.as_nanos() < since_1970(start)
}

impl Record {
    /// Whether everything is as it was, except the files of the package, if there is a [`Record::package`]. `variable` knows
    /// the variables that the program would get now.
    pub fn holds<'v>(&self, inputs: &str, variable: impl Fn(&str) -> Option<&'v String>) -> bool {
        let is_same = |(path, before): &(PathBuf, String)| !before.is_empty() && look(&all_in(path), None) == *before;
        self.inputs == inputs
            && self.variables.iter().all(|(name, value)| variable(name) == value.as_ref())
            && self.is_complete()
            && self.sources.iter().all(Source::holds)
            && self.watched.iter().all(is_same)
    }

    /// Whether all results are there, and nobody has changed them.
    pub fn is_complete(&self) -> bool {
        self.results.iter().all(|(path, before)| stamp(path) == Some(*before))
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
                [look] => Some(look.clone()),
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
            ("package".into(), list(self.package.clone())),
            ("results".into(), Value::List(results.collect())),
            ("said".into(), Value::Text(self.said.as_str().into())),
            ("diagnostics".into(), Value::List(diagnostics.collect())),
        ]);
        let mut text = String::new();
        json::write(&Value::Table(table), &mut text);
        replace(file, &text)
    }

    /// Takes over what rustc wrote down about its input: the variables, and those files that can change. `start` is when it
    /// was started, and `folder` where.
    pub fn add_sources(
        &mut self,
        text: &str,
        folder: &Path,
        start: SystemTime,
        can_change: impl Fn(&Path) -> bool,
    ) -> io::Result<()> {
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
        for (path, known) in digests.into_iter().filter(|(path, _)| can_change(path)) {
            let stamp = stamp(&path).filter(|stamp| is_before(stamp, start));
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
        self.watched.extend(paths.into_iter().map(|path| {
            let look = look(&all_in(&path), Some(start));
            (path, look)
        }));
    }
}

impl Source {
    fn holds(&self) -> bool {
        let now = stamp(&self.path);
        now.is_some() && (now == self.stamp || fs::read(&self.path).is_ok_and(|bytes| digest(&bytes) == self.digest))
    }
}

/// A digest of the names of files and folders, their lengths and when they were changed. For a link this is both the link
/// and what is at its end. A link to nothing is no change until something is there.
///
/// Empty if nothing was given, or if something has changed since `start`. A program that started then may have read it
/// before or after that.
pub fn look(files: &[PathBuf], start: Option<SystemTime>) -> String {
    let mut all = String::new();
    for file in files {
        let own = fs::symlink_metadata(file).ok();
        let end = own.as_ref().filter(|own| own.is_symlink()).map(|_| fs::metadata(file).ok());
        for data in iter::once(own).chain(end) {
            // The time of a folder changes if something in it gets a name. Its length says nothing.
            let stamp = data.and_then(|data| Some((if data.is_dir() { 0 } else { data.len() }, stamp_of(&data)?.1)));
            if stamp.is_some_and(|stamp| start.is_some_and(|start| !is_before(&stamp, start))) {
                return String::new();
            }
            all.push_str(&format!("{}\n{stamp:?}\n", file.display()));
        }
    }
    if all.is_empty() { all } else { digest(all.as_bytes()) }
}

/// A file, or a folder and everything in it, in an order that is always the same. Nothing if it is not there.
fn all_in(path: &Path) -> Vec<PathBuf> {
    let mut found = Vec::new();
    if path.exists() {
        walk(path, 0, usize::MAX, &mut found);
    }
    found
}

/// Adds a file, or a folder and everything in it, also behind links, until there are as many as `most`. `depth` says how far
/// we are below the first folder.
fn walk(path: &Path, depth: usize, most: usize, found: &mut Vec<PathBuf>) {
    if found.len() == most {
        return;
    }
    found.push(path.to_owned());
    if path.is_dir() && !leads_back(path, depth) {
        let mut inside: Vec<PathBuf> =
            fs::read_dir(path).into_iter().flatten().flatten().map(|entry| entry.path()).collect();
        inside.sort();
        inside.iter().for_each(|path| walk(path, depth + 1, most, found));
    }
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

/// How many files and folders [`contents`] looks at.
const MANY: usize = 10_000;

/// The files in a folder with their stamps. If there are more files and folders than `most`, only the first ones.
pub fn stamps(folder: &Path, most: usize) -> Vec<(PathBuf, Stamp)> {
    let mut found = Vec::new();
    walk(folder, 0, most, &mut found);
    let files = found.into_iter().filter(|path| path.is_file());
    files.filter_map(|path| Some((path.clone(), stamp(&path)?))).collect()
}

/// What a file would say if a folder had another name, which has to be as long as its own.
fn renamed(mut bytes: Vec<u8>, from: &Path, to: &Path) -> Vec<u8> {
    let (from, to) = (from.as_os_str().as_encoded_bytes(), to.as_os_str().as_encoded_bytes());
    if from != to && from.len() == to.len() && !from.is_empty() {
        let mut next = 0;
        while let Some(found) = bytes[next..].windows(from.len()).position(|part| part == from) {
            next += found;
            bytes[next..next + to.len()].copy_from_slice(to);
            next += to.len();
        }
    }
    bytes
}

/// A digest of all that is in a folder, if it is not much: of the names and of what the files say. None if it is more than
/// `most` bytes, or if something cannot be read. Where the files name the folder, they count as if they said `name`.
pub fn contents(folder: &Path, name: &Path, most: u64) -> Option<String> {
    let mut found = Vec::new();
    // A link may lead to any folder of the machine.
    walk(folder, 0, MANY, &mut found);
    let mut all = Vec::new();
    let mut left = most;
    for path in found.iter().take_while(|_| found.len() < MANY) {
        let inside = path.strip_prefix(folder).unwrap_or(path);
        all.extend_from_slice(format!("{}\n", inside.display()).as_bytes());
        // A link to nothing has only a name.
        let Ok(data) = fs::metadata(path) else { continue };
        if !data.is_dir() {
            // Reading anything else than a file may wait for ever.
            left = left.checked_sub(data.len()).filter(|_| data.is_file())?;
            all.extend_from_slice(digest(&renamed(fs::read(path).ok()?, folder, name)).as_bytes());
        }
    }
    (found.len() < MANY).then(|| digest(&all))
}
