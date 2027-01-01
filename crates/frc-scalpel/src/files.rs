//! The files of a crate, and which one `mod a;` means.
//!
//! After `rustc_expand/src/module.rs` at 6f5af70d5 (MIT or Apache-2.0).

mod ahead;

use std::collections::{HashMap, HashSet};
use std::io;
use std::path::{Path, PathBuf};
use std::sync::{Arc, OnceLock};

use self::ahead::Ready;
use crate::lex::Edition;
use crate::parse::{self, Stop, Tree};
use crate::text::Text;
use crate::token::{self, Fault, MADE, Tokens};

/// A file that was read as a module of the crate. One that is two modules is here twice.
pub struct File {
    pub path: PathBuf,
    pub text: Arc<Text>,
    /// The position of its first byte among those of all texts. Its tokens count from there as well.
    pub base: u32,
    pub tokens: Tokens,
    pub tree: Tree,
    /// The number of its first node, see [`Files::nodes`].
    pub first_node: u32,
    /// Its place in [`Files::list`].
    pub number: u32,
    /// Where its lines start, once somebody has asked.
    lines: OnceLock<Vec<u32>>,
}

impl File {
    /// The number of the line that a byte stands in, and of its character there. Both start at 1.
    pub fn line_and_column(&self, at: u32) -> (u32, u32) {
        let text = self.text.as_str();
        let lines = self.lines.get_or_init(|| {
            let ends = text.bytes().zip(1..).filter(|&(byte, _)| byte == b'\n').map(|(_, next)| next);
            std::iter::once(0).chain(ends).collect()
        });
        let line = lines.partition_point(|&start| start <= at);
        let before = &text[lines[line - 1] as usize..at as usize];
        (line as u32, before.chars().count() as u32 + 1)
    }
}

/// Why a module has no file that can be used.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Trouble {
    /// None of the two is there.
    Missing(PathBuf, PathBuf),
    /// Both are there.
    Two(PathBuf, PathBuf),
    /// The file is a module of itself.
    Circle(PathBuf),
    /// `mod a;` in a block, and there is no `#[path]`.
    InBlock,
    Unreadable(PathBuf, io::ErrorKind),
    Lexer(PathBuf, Fault),
    Parser(PathBuf, Stop),
    /// The crate has more nodes than there are numbers.
    TooLarge,
}

/// The most nodes that a crate can have. Other numbers are for what does not stand in files.
pub const MOST_NODES: u32 = 1 << 30;

/// Where files come from.
pub trait Source: Send + Sync {
    fn exists(&self, path: &Path) -> bool;
    fn read(&self, path: &Path) -> io::Result<Vec<u8>>;
}

/// The file system.
pub struct Disk;

impl Source for Disk {
    fn exists(&self, path: &Path) -> bool {
        path.exists()
    }

    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        std::fs::read(path)
    }
}

/// Files that are only here, for tests.
#[cfg(test)]
pub(crate) struct Memory(pub HashMap<PathBuf, String>);

#[cfg(test)]
impl Source for Memory {
    fn exists(&self, path: &Path) -> bool {
        self.0.contains_key(path)
    }

    fn read(&self, path: &Path) -> io::Result<Vec<u8>> {
        self.0.get(path).map(|text| text.clone().into_bytes()).ok_or(io::ErrorKind::NotFound.into())
    }
}

pub struct Files {
    pub list: Vec<Arc<File>>,
    /// The texts of all files, and others that tokens come from.
    pub texts: Arc<Vec<token::Source>>,
    /// The modules `mod a;` that have been read, by the number of the node.
    known: HashMap<u32, (u32, Arc<Directory>)>,
    /// How many nodes there are so far. Each node of each file has a number of its own.
    pub nodes: u32,
    edition: Edition,
    source: Box<dyn Source>,
    /// What was read before anybody asked for it, see [`Files::read_ahead`].
    ahead: HashMap<PathBuf, Ready>,
    /// The files that were found then by the name of their module. There is none in the other place for such a file.
    lone: HashSet<PathBuf>,
}

/// Who a walk asks for the files of modules.
pub trait Modules {
    /// The file of the module that this node is, and where its own modules are.
    fn module(
        &mut self,
        node: u32,
        name: &str,
        attribute: Option<&str>,
        outside: &Directory,
    ) -> Result<(Arc<File>, Arc<Directory>), Trouble>;
}

impl Modules for Files {
    fn module(
        &mut self,
        node: u32,
        name: &str,
        attribute: Option<&str>,
        outside: &Directory,
    ) -> Result<(Arc<File>, Arc<Directory>), Trouble> {
        if let Some((file, inside)) = self.known.get(&node) {
            return Ok((self.list[*file as usize].clone(), inside.clone()));
        }
        let is_there = |path: &Path, other: &Path| {
            let is_lone = self.lone.contains(path);
            is_lone || !self.lone.contains(other) && self.source.exists(path)
        };
        let inside = Arc::new(outside.module(name, attribute, is_there)?);
        let file = self.open(inside.file())?;
        self.known.insert(node, (file.number, inside.clone()));
        Ok((file, inside))
    }
}

impl Files {
    pub fn new(edition: Edition, source: Box<dyn Source>) -> Files {
        let (list, known) = (Vec::new(), HashMap::new());
        Files {
            list,
            texts: Arc::default(),
            known,
            nodes: 0,
            edition,
            source,
            ahead: HashMap::new(),
            lone: HashSet::new(),
        }
    }

    pub fn edition(&self) -> Edition {
        self.edition
    }

    /// Reads a file as a whole.
    pub fn open(&mut self, path: &Path) -> Result<Arc<File>, Trouble> {
        let ready = match self.ahead.remove(path) {
            Some(ready) => ready,
            None => Ready::module(&*self.source, path, self.edition)?,
        };
        self.add(path, ready)
    }

    /// Reads a file that is one expression.
    pub fn open_expression(&mut self, path: &Path) -> Result<Arc<File>, Trouble> {
        self.add(path, Ready::read(&*self.source, path, self.edition, parse::expression)?)
    }

    pub fn exists(&self, path: &Path) -> bool {
        self.source.exists(path)
    }

    /// The file with this byte, by the positions of all texts, and where it is there. `None` if it is in no file.
    pub fn at(&self, position: u32) -> Option<(&File, u32)> {
        let after = self.list.partition_point(|file| file.base <= position);
        let file: &File = &self.list[after.checked_sub(1)?];
        Some((file, position - file.base)).filter(|&(_, at)| at as usize <= file.text.len())
    }

    /// What a file says that is no program. `None` if it cannot be read, or is not UTF-8.
    pub fn text(&self, path: &Path) -> Option<String> {
        String::from_utf8(self.source.read(path).ok()?).ok()
    }

    /// Gives a file its numbers.
    fn add(&mut self, path: &Path, Ready { text, mut tokens, tree }: Ready) -> Result<Arc<File>, Trouble> {
        let first_node = self.add_nodes(tree.nodes.len()).ok_or(Trouble::TooLarge)?;
        let text = Arc::new(text);
        let base = self.add_text(text.clone()).ok_or(Trouble::TooLarge)?;
        if base > 0 {
            tokens.starts.iter_mut().for_each(|start| *start += base);
        }
        let number = self.list.len() as u32;
        let lines = OnceLock::new();
        self.list.push(Arc::new(File { path: path.into(), text, base, tokens, tree, first_node, number, lines }));
        Ok(self.list[number as usize].clone())
    }

    /// Adds a text that tokens come from. Returns the position of its first byte, or `None` if there are too many.
    pub fn add_text(&mut self, text: Arc<Text>) -> Option<u32> {
        // The end of a text is no byte of it, but a position.
        let base = self.texts.last().map_or(0, |(base, last)| base + last.len() as u32 + 1);
        base.checked_add(u32::try_from(text.len()).ok()?).filter(|&end| end < MADE)?;
        Arc::make_mut(&mut self.texts).push((base, text));
        Some(base)
    }

    /// Gives numbers to the nodes of a tree. Returns the first one, or `None` if there are too many.
    pub fn add_nodes(&mut self, count: usize) -> Option<u32> {
        let first = self.nodes;
        self.nodes = first.checked_add(u32::try_from(count).ok()?).filter(|&after| after <= MOST_NODES)?;
        Some(first)
    }

    /// The same once it is known, or `None` if nobody asked for it.
    pub(crate) fn known_module(&self, node: u32) -> Option<&File> {
        self.known.get(&node).map(|&(file, _)| &*self.list[file as usize])
    }
}

/// Where the files of the modules in a module are.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Directory {
    path: PathBuf,
    home: Home,
    /// The files around this module, from outside to inside.
    files: Vec<PathBuf>,
}

#[derive(Clone, PartialEq, Eq, Debug)]
enum Home {
    /// `a/mod.rs` and files with `#[path]`, whose modules are their neighbours.
    Whole,
    /// `a.rs`, whose modules are in `a/`.
    Named(Box<str>),
    /// A block, where `mod a;` cannot stand.
    Block,
}

impl Directory {
    pub fn of_root(file: &Path) -> Directory {
        Directory { path: parent(file), home: Home::Whole, files: vec![file.into()] }
    }

    /// Next to this file, which `include!` puts here.
    pub fn beside(&self, file: &Path) -> Directory {
        Directory { path: parent(file), home: Home::Whole, files: self.files.clone() }
    }

    /// Inside of a block.
    pub fn in_block(&self) -> Directory {
        Directory { home: Home::Block, ..self.clone() }
    }

    /// Inside of `mod name { … }`. `attribute` is what `#[path = "…"]` says, which means a directory here.
    pub fn inline(&self, name: &str, attribute: Option<&str>) -> Directory {
        let files = self.files.clone();
        if let Some(attribute) = attribute {
            return Directory { path: self.path.join(attribute), home: Home::Whole, files };
        }
        let mut path = self.path.clone();
        let home = match &self.home {
            Home::Named(outer) => {
                path.push(&**outer);
                Home::Whole
            }
            home => home.clone(),
        };
        path.push(name);
        Directory { path, home, files }
    }

    /// The file that this is in.
    fn file(&self) -> &Path {
        self.files.last().expect("the root is a file")
    }

    /// Inside of `mod name;`. The last one of `files` is its own. `is_there` says whether there is a file, and gets to know
    /// the other place too where it could be.
    fn module(
        &self,
        name: &str,
        attribute: Option<&str>,
        is_there: impl Fn(&Path, &Path) -> bool,
    ) -> Result<Directory, Trouble> {
        let (file, home) = if let Some(attribute) = attribute {
            (self.path.join(attribute), Home::Whole)
        } else {
            let inside = match &self.home {
                Home::Named(outer) => self.path.join(&**outer),
                Home::Whole => self.path.clone(),
                Home::Block => return Err(Trouble::InBlock),
            };
            let (short, long) = (inside.join(format!("{name}.rs")), inside.join(name).join("mod.rs"));
            match (is_there(&short, &long), is_there(&long, &short)) {
                (true, false) => (short, Home::Named(name.into())),
                (false, true) => (long, Home::Whole),
                (false, false) => return Err(Trouble::Missing(short, long)),
                (true, true) => return Err(Trouble::Two(short, long)),
            }
        };
        if self.files.contains(&file) {
            return Err(Trouble::Circle(file));
        }
        let mut files = self.files.clone();
        files.push(file.clone());
        Ok(Directory { path: parent(&file), home, files })
    }
}

fn parent(file: &Path) -> PathBuf {
    file.parent().unwrap_or(file).to_owned()
}
