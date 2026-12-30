//! The files of a crate, and which one `mod a;` means.
//!
//! After `rustc_expand/src/module.rs` at 6f5af70d5 (MIT or Apache-2.0).

use std::collections::HashMap;
use std::io;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use crate::lex::{Edition, lex};
use crate::parse::{self, Stop, Tree};
use crate::text::Text;
use crate::token::{Fault, Tokens};

/// A file that was read as a module of the crate. One that is two modules is here twice.
pub struct File {
    pub path: PathBuf,
    pub text: Text,
    pub tokens: Tokens,
    pub tree: Tree,
    /// The number of its first node, see [`Files::nodes`].
    pub first_node: u32,
    /// Its place in [`Files::list`].
    pub number: u32,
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
pub trait Source {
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

pub struct Files {
    pub list: Vec<Arc<File>>,
    /// The modules `mod a;` that have been read, by the number of the node.
    known: HashMap<u32, (u32, Arc<Directory>)>,
    /// How many nodes there are so far. Each node of each file has a number of its own.
    pub nodes: u32,
    edition: Edition,
    source: Box<dyn Source>,
}

impl Files {
    pub fn new(edition: Edition, source: Box<dyn Source>) -> Files {
        Files { list: Vec::new(), known: HashMap::new(), nodes: 0, edition, source }
    }

    pub fn edition(&self) -> Edition {
        self.edition
    }

    /// Reads a file as a whole.
    pub fn open(&mut self, path: &Path) -> Result<Arc<File>, Trouble> {
        let bytes = self.source.read(path).map_err(|why| Trouble::Unreadable(path.into(), why.kind()))?;
        let text = Text::new(bytes).map_err(|_| Trouble::Unreadable(path.into(), io::ErrorKind::InvalidData))?;
        let tokens = lex(&text, self.edition);
        if let Some(&fault) = tokens.faults.first() {
            return Err(Trouble::Lexer(path.into(), fault));
        }
        let tree = parse::file(&text, &tokens, self.edition, true).map_err(|why| Trouble::Parser(path.into(), why))?;
        let first_node = self.nodes;
        let after = first_node.checked_add(tree.nodes.len() as u32).filter(|&after| after <= MOST_NODES);
        self.nodes = after.ok_or(Trouble::TooLarge)?;
        let number = self.list.len() as u32;
        self.list.push(Arc::new(File { path: path.into(), text, tokens, tree, first_node, number }));
        Ok(self.list[number as usize].clone())
    }

    /// The file of the module that this node is, and where its own modules are.
    pub fn module(
        &mut self,
        node: u32,
        name: &str,
        attribute: Option<&str>,
        outside: &Directory,
    ) -> Result<(Arc<File>, Arc<Directory>), Trouble> {
        if let Some((file, inside)) = self.known.get(&node) {
            return Ok((self.list[*file as usize].clone(), inside.clone()));
        }
        let inside = Arc::new(outside.module(name, attribute, &*self.source)?);
        let path = inside.files.last().expect("the module has a file");
        let file = self.open(path)?;
        self.known.insert(node, (file.number, inside.clone()));
        Ok((file, inside))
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

    /// Inside of `mod name;`. The last one of `files` is its own.
    fn module(&self, name: &str, attribute: Option<&str>, source: &dyn Source) -> Result<Directory, Trouble> {
        let (file, home) = if let Some(attribute) = attribute {
            (self.path.join(attribute), Home::Whole)
        } else {
            let inside = match &self.home {
                Home::Named(outer) => self.path.join(&**outer),
                Home::Whole => self.path.clone(),
                Home::Block => return Err(Trouble::InBlock),
            };
            let (short, long) = (inside.join(format!("{name}.rs")), inside.join(name).join("mod.rs"));
            match (source.exists(&short), source.exists(&long)) {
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
