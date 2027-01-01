//! What we saw of the file system. As long as it is the same, Cargo would say the same again.
//!
//! That something is not there is a fact too: a new `src/bin/tool.rs`, or a new `.cargo/config.toml` in a folder further
//! up, changes a build in which no file that we read has changed.

use crate::toml;
use crate::value::Value;
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, HashMap};
use std::fs::{self, DirEntry};
use std::os::unix::fs::MetadataExt as _;
use std::path::{Path, PathBuf};
use std::rc::Rc;
use std::time::{Duration, SystemTime};

/// What can be asked about a path.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Question {
    /// What a file says, as a digest.
    Text,
    /// Whether anything is there.
    There,
    /// Whether a file is there.
    File,
    /// Which folders are in a folder.
    Folders,
    /// What Cargo makes targets of in a folder: `NAME.rs` and `NAME/main.rs`.
    Sources,
    /// The length of a file and when it was last changed. For files that are too large to read them each time.
    Stamp,
}

const QUESTIONS: [Question; 6] =
    [Question::Text, Question::There, Question::File, Question::Folders, Question::Sources, Question::Stamp];

/// A question, and the answer that we got.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Fact {
    pub path: PathBuf,
    pub question: Question,
    /// Empty if there was nothing.
    pub answer: Vec<String>,
}

impl Fact {
    /// Whether the answer is still the same.
    pub fn holds(&self) -> bool {
        ask(&self.path, self.question) == self.answer
    }

    /// Whether nobody has changed what we looked at since a moment, as far as the times of the files can tell.
    pub fn is_older_than(&self, moment: SystemTime) -> bool {
        // If nothing is there, something may have been removed. Then the folder around it was changed.
        let Some(data) = self.path.ancestors().find_map(|path| fs::metadata(path).ok()) else { return false };
        // This is the time of the last change of anything, also of the name. Nobody can set it.
        let (Ok(seconds), Ok(part)) = (u64::try_from(data.ctime()), u32::try_from(data.ctime_nsec())) else {
            return false;
        };
        // The clock for files runs in steps, in some file systems of whole seconds.
        let step = if part == 0 { Duration::from_secs(2) } else { Duration::from_millis(50) };
        SystemTime::UNIX_EPOCH + Duration::new(seconds, part) + step < moment
    }

    pub fn write(&self) -> Value<'static> {
        let number = QUESTIONS.iter().position(|question| *question == self.question).unwrap_or_default();
        let answer = self.answer.iter().map(|part| Value::Text(part.clone().into()));
        let path = Value::Text(self.path.display().to_string().into());
        Value::List([path, Value::Word(number.to_string().into())].into_iter().chain(answer).collect())
    }

    pub fn read(value: &Value) -> Option<Fact> {
        let [path, question, answer @ ..] = value.list()? else { return None };
        Some(Fact {
            path: path.text()?.into(),
            question: *QUESTIONS.get(usize::try_from(question.number()?).ok()?)?,
            answer: answer.iter().map(|part| part.text().map(str::to_owned)).collect::<Option<_>>()?,
        })
    }
}

fn ask(path: &Path, question: Question) -> Vec<String> {
    let yes = |is: bool| if is { vec!["yes".to_owned()] } else { Vec::new() };
    match question {
        Question::Text => fs::read(path).map(|bytes| vec![digest(&bytes)]).unwrap_or_default(),
        Question::There => yes(path.exists()),
        Question::File => yes(path.is_file()),
        Question::Folders => names(path, |entry, name| entry.path().is_dir().then_some(name)),
        Question::Sources => names(path, |entry, name| {
            // Hidden names do not count, and a link to a folder is not a folder for Cargo.
            if name.starts_with('.') {
                None
            } else if entry.file_type().is_ok_and(|kind| kind.is_dir()) {
                entry.path().join("main.rs").exists().then(|| format!("{name}/main.rs"))
            } else {
                name.ends_with(".rs").then_some(name)
            }
        }),
        Question::Stamp => {
            let Ok(data) = fs::metadata(path) else { return Vec::new() };
            let time = data.modified().ok().and_then(|time| time.duration_since(SystemTime::UNIX_EPOCH).ok());
            vec![data.len().to_string(), time.unwrap_or_default().as_nanos().to_string()]
        }
    }
}

/// What a test makes of the names in a folder, sorted.
fn names(folder: &Path, wanted: impl Fn(&DirEntry, String) -> Option<String>) -> Vec<String> {
    let entries = fs::read_dir(folder).into_iter().flatten().flatten();
    let mut names: Vec<String> =
        entries.filter_map(|entry| wanted(&entry, entry.file_name().into_string().ok()?)).collect();
    names.sort();
    names
}

pub fn digest(bytes: &[u8]) -> String {
    Sha256::digest(bytes).iter().map(|byte| format!("{byte:02x}")).collect()
}

/// Reads files and remembers what it saw.
#[derive(Default)]
pub struct Files {
    seen: BTreeMap<(PathBuf, Question), Vec<String>>,
    tables: HashMap<PathBuf, Option<Rc<Value<'static>>>>,
    /// Folders in which nothing ever changes: what Cargo has downloaded.
    constant: Vec<PathBuf>,
}

impl Files {
    /// `home` is Cargo's own folder.
    pub fn new(home: &Path) -> Files {
        Files { constant: vec![home.join("registry/src"), home.join("git/checkouts")], ..Files::default() }
    }

    fn ask(&mut self, path: &Path, question: Question) -> &[String] {
        self.seen.entry((path.to_owned(), question)).or_insert_with(|| ask(path, question))
    }

    pub fn is_there(&mut self, path: &Path) -> bool {
        !self.ask_once(path, Question::There).is_empty()
    }

    pub fn is_file(&mut self, path: &Path) -> bool {
        !self.ask_once(path, Question::File).is_empty()
    }

    pub fn folders(&mut self, path: &Path) -> Vec<String> {
        self.ask_once(path, Question::Folders)
    }

    pub fn sources(&mut self, path: &Path) -> Vec<String> {
        self.ask_once(path, Question::Sources)
    }

    /// Remembers which version of a large file is there.
    pub fn stamp(&mut self, path: &Path) {
        self.ask(path, Question::Stamp);
    }

    /// Remembers what a file says that Cargo reads and we do not.
    pub fn text(&mut self, path: &Path) {
        self.ask(path, Question::Text);
    }

    /// The same as `ask`, but nothing is remembered about the inside of a package that Cargo has downloaded.
    fn ask_once(&mut self, path: &Path, question: Question) -> Vec<String> {
        if self.is_inside(path) { ask(path, question) } else { self.ask(path, question).to_vec() }
    }

    /// Whether a package is one that Cargo has downloaded.
    pub fn is_downloaded(&self, folder: &Path) -> bool {
        self.constant.iter().any(|constant| folder.starts_with(constant))
    }

    /// Whether a path is inside of something that Cargo has downloaded. The folder of a package itself is not: somebody can
    /// remove it, and then Cargo has to download it again. It is the second one below `registry/src`.
    fn is_inside(&self, path: &Path) -> bool {
        self.constant
            .iter()
            .filter_map(|folder| path.strip_prefix(folder).ok())
            .any(|rest| rest.components().count() > 2)
    }

    /// Reads a TOML file. Nothing if there is none.
    pub fn toml(&mut self, path: &Path) -> Result<Option<Rc<Value<'static>>>, String> {
        if let Some(table) = self.tables.get(path) {
            return Ok(table.clone());
        }
        let bytes = fs::read(path).ok();
        if !self.is_inside(path) {
            let answer = bytes.as_deref().map(digest).into_iter().collect();
            self.seen.insert((path.to_owned(), Question::Text), answer);
        }
        let table = match bytes {
            None => None,
            Some(bytes) => {
                let text = String::from_utf8(bytes).map_err(|_| format!("{}: not UTF-8", path.display()))?;
                let table = toml::read(&text).map_err(|why| format!("{}: {why}", path.display()))?;
                Some(Rc::new(table.into_owned()))
            }
        };
        self.tables.insert(path.to_owned(), table.clone());
        Ok(table)
    }

    /// Everything that we saw.
    pub fn into_facts(self) -> Vec<Fact> {
        self.seen.into_iter().map(|((path, question), answer)| Fact { path, question, answer }).collect()
    }
}
