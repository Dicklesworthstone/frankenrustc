//! What we saw of the file system. As long as it is the same, Cargo would say the same again.
//!
//! That something is not there is a fact too: a new `src/bin/tool.rs`, or a new `.cargo/config.toml` in a folder further
//! up, changes a build in which no file that we read has changed.

use crate::toml;
use crate::value::Value;
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, HashMap};
use std::path::{Path, PathBuf};
use std::rc::Rc;
use std::time::SystemTime;

/// One thing that we asked about a path, and the answer.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Fact {
    /// The digest of a file. Nothing if there is no such file.
    Text(Option<[u8; 32]>),
    /// Whether there is anything at this path.
    There(bool),
    /// The folders in a folder, sorted.
    Folders(Vec<String>),
    /// What Cargo makes targets of in a folder: files `*.rs`, and folders with a `main.rs`. Sorted.
    Sources(Vec<String>),
    /// The length and the time of the last change, for files that are too large to read each time.
    Stamp(Option<(u64, u128)>),
}

/// The kinds of facts. There can be several about one path.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Question {
    Text,
    There,
    Folders,
    Sources,
    Stamp,
}

impl Fact {
    fn question(&self) -> Question {
        match self {
            Fact::Text(_) => Question::Text,
            Fact::There(_) => Question::There,
            Fact::Folders(_) => Question::Folders,
            Fact::Sources(_) => Question::Sources,
            Fact::Stamp(_) => Question::Stamp,
        }
    }

    /// Whether the answer is still the same.
    pub fn holds(&self, path: &Path) -> bool {
        ask(path, self.question()) == *self
    }
}

fn ask(path: &Path, question: Question) -> Fact {
    match question {
        Question::Text => Fact::Text(std::fs::read(path).ok().map(|bytes| digest(&bytes))),
        Question::There => Fact::There(path.exists()),
        Question::Folders => Fact::Folders(names(path, |entry| entry.is_dir())),
        Question::Sources => Fact::Sources(names(path, |entry| {
            if entry.is_dir() { entry.join("main.rs").exists() } else { entry.extension().is_some_and(|end| end == "rs") }
        })),
        Question::Stamp => Fact::Stamp(std::fs::metadata(path).ok().map(|data| {
            let time = data.modified().ok().and_then(|time| time.duration_since(SystemTime::UNIX_EPOCH).ok());
            (data.len(), time.unwrap_or_default().as_nanos())
        })),
    }
}

/// The names in a folder that pass a test. Hidden ones never do, as in Cargo.
fn names(folder: &Path, is_wanted: impl Fn(&Path) -> bool) -> Vec<String> {
    let entries = std::fs::read_dir(folder).into_iter().flatten().flatten();
    let names = entries.filter(|entry| is_wanted(&entry.path())).filter_map(|entry| entry.file_name().into_string().ok());
    let mut names: Vec<String> = names.filter(|name| !name.starts_with('.')).collect();
    names.sort();
    names
}

pub fn digest(bytes: &[u8]) -> [u8; 32] {
    Sha256::digest(bytes).into()
}

/// Reads files and remembers what it saw.
#[derive(Default)]
pub struct Files {
    seen: BTreeMap<(PathBuf, Question), Fact>,
    tables: HashMap<PathBuf, Option<Rc<Value<'static>>>>,
    /// Folders below which nothing ever changes: what Cargo has downloaded.
    constant: Vec<PathBuf>,
}

impl Files {
    pub fn new(constant: Vec<PathBuf>) -> Files {
        Files { constant, ..Files::default() }
    }

    fn ask(&mut self, path: &Path, question: Question) -> &Fact {
        self.seen.entry((path.to_owned(), question)).or_insert_with(|| ask(path, question))
    }

    pub fn is_there(&mut self, path: &Path) -> bool {
        *self.ask(path, Question::There) == Fact::There(true)
    }

    pub fn folders(&mut self, path: &Path) -> Vec<String> {
        let Fact::Folders(names) = self.ask(path, Question::Folders) else { unreachable!("the answer to another question") };
        names.clone()
    }

    pub fn sources(&mut self, path: &Path) -> Vec<String> {
        let Fact::Sources(names) = self.ask(path, Question::Sources) else { unreachable!("the answer to another question") };
        names.clone()
    }

    /// Remembers which version of a large file is there.
    pub fn stamp(&mut self, path: &Path) {
        self.ask(path, Question::Stamp);
    }

    /// Remembers what a file says that Cargo reads and we do not.
    pub fn text(&mut self, path: &Path) {
        self.ask(path, Question::Text);
    }

    /// Whether Cargo has downloaded this file. It checks what it downloads, and never changes it again.
    pub fn is_constant(&self, path: &Path) -> bool {
        self.constant.iter().any(|folder| path.starts_with(folder))
    }

    /// Reads a TOML file. Nothing if there is none.
    pub fn toml(&mut self, path: &Path) -> Result<Option<Rc<Value<'static>>>, String> {
        if let Some(table) = self.tables.get(path) {
            return Ok(table.clone());
        }
        let text = std::fs::read(path).ok();
        if self.is_constant(path) {
            // One question for the whole package is enough. If somebody removed it, Cargo has to download it again.
            self.is_there(path.parent().unwrap_or(path));
        } else {
            let fact = Fact::Text(text.as_deref().map(digest));
            self.seen.insert((path.to_owned(), Question::Text), fact);
        }
        let table = match text {
            None => None,
            Some(text) => {
                let text = String::from_utf8(text).map_err(|_| format!("{}: not UTF-8", path.display()))?;
                let table = toml::read(&text).map_err(|why| format!("{}: {why}", path.display()))?;
                Some(Rc::new(table.into_owned()))
            }
        };
        self.tables.insert(path.to_owned(), table.clone());
        Ok(table)
    }

    /// Everything that we saw.
    pub fn into_facts(self) -> Vec<(PathBuf, Fact)> {
        self.seen.into_iter().map(|((path, _), fact)| (path, fact)).collect()
    }
}
