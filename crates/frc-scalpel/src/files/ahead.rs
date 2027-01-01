//! Files that several workers read before anybody asks for them (plan §9.1).
//!
//! The files of a crate get their numbers in the order of its modules, so they are asked for one after the other. But nobody
//! needs the numbers to read, lex and parse a file. What is done here is a guess from the trees: each `mod a;` whose
//! conditions hold will be asked for. A wrong guess costs time and changes nothing. Files that only macros or unusual
//! attributes lead to are read later, and so are all that something is wrong with.

use std::collections::hash_map::Entry;
use std::io;
use std::path::Path;

use super::{Directory, Files, Source, Trouble};
use crate::config::Config;
use crate::crew::{Crew, each};
use crate::lex::{Edition, lex};
use crate::literal;
use crate::macros::bare;
use crate::parse::{self, Parsed, Tree, meta};
use crate::text::Text;
use crate::token::{Texts, Tokens, View};
use crate::tree::{LOADED, Node, NodeKind, children};

/// What a file is before it has any numbers.
pub(super) struct Ready {
    pub text: Text,
    pub tokens: Tokens,
    pub tree: Tree,
}

impl Ready {
    pub fn read(
        source: &dyn Source,
        path: &Path,
        edition: Edition,
        parse: impl FnOnce(&Text, &Tokens, Edition) -> Parsed<Tree>,
    ) -> Result<Ready, Trouble> {
        let bytes = source.read(path).map_err(|why| Trouble::Unreadable(path.into(), why.kind()))?;
        let text = Text::new(bytes).map_err(|_| Trouble::Unreadable(path.into(), io::ErrorKind::InvalidData))?;
        let tokens = lex(&text, edition);
        if let Some(&fault) = tokens.faults.first() {
            return Err(Trouble::Lexer(path.into(), fault));
        }
        let tree = parse(&text, &tokens, edition).map_err(|why| Trouble::Parser(path.into(), why))?;
        Ok(Ready { text, tokens, tree })
    }

    /// The same for a file that is a module.
    pub fn module(source: &dyn Source, path: &Path, edition: Edition) -> Result<Ready, Trouble> {
        Ready::read(source, path, edition, |text, tokens, edition| parse::file(text, tokens, edition, true))
    }
}

/// Finds the modules in a file.
struct Guess<'g> {
    source: &'g dyn Source,
    config: &'g Config,
    edition: Edition,
    tokens: View<'g>,
    nodes: &'g [Node],
    /// Each with whether it was found by its name.
    found: Vec<(Directory, bool)>,
}

/// Something will not be there.
struct Gone;

impl Guess<'_> {
    /// Goes through the file or a module in it.
    fn modules(&mut self, node: usize, inside: &Directory) {
        for item in children(self.nodes, node).filter(|&item| self.nodes[item].kind == NodeKind::Mod) {
            let Ok(path) = self.path_of(item) else { continue };
            let name = bare(self.tokens.text(self.nodes[item].token));
            if self.nodes[item].has(LOADED) {
                self.modules(item, &inside.inline(name, path.as_deref()));
            } else {
                let found = inside.module(name, path.as_deref(), |path, _| self.source.exists(path));
                self.found.extend(found.map(|found| (found, path.is_none())));
            }
        }
    }

    /// What the attributes of a module or of the file say about its path.
    fn path_of(&self, node: usize) -> Result<Option<String>, Gone> {
        let mut path = None;
        for attribute in children(self.nodes, node).filter(|&child| self.nodes[child].kind == NodeKind::Attr) {
            self.attribute(self.nodes, attribute, &mut path)?;
        }
        Ok(path)
    }

    fn attribute(&self, nodes: &[Node], node: usize, found: &mut Option<String>) -> Result<(), Gone> {
        let mut parts = children(nodes, node).map(|part| nodes[part]);
        let (Some(name), Some(rest)) = (parts.next(), parts.next()) else { return Ok(()) };
        if name.size != 1 {
            return Ok(());
        }
        match (self.tokens.text(name.token), rest.kind) {
            ("cfg", NodeKind::Group) => {
                let said = meta::cfg(self.tokens, self.edition, rest.token, self.config);
                if said.is_ok_and(|said| said.found) { Ok(()) } else { Err(Gone) }
            }
            ("cfg_attr", NodeKind::Group) => {
                let made = meta::cfg_attr(self.tokens, self.edition, rest.token, self.config, 0);
                let nodes = made.map_err(|_| Gone)?.found.nodes;
                let mut next = 0;
                while next < nodes.len() {
                    self.attribute(&nodes, next, found)?;
                    next += nodes[next].size as usize;
                }
                Ok(())
            }
            ("path", NodeKind::Literal) if found.is_none() => {
                *found = literal::string(self.tokens, rest.token).map(Into::into);
                Ok(())
            }
            _ => Ok(()),
        }
    }
}

impl Files {
    /// Reads the files that `root` and its modules will probably ask for.
    pub fn read_ahead(&mut self, root: &Path, config: &Config, crew: &dyn Crew) {
        let mut round = vec![(Directory::of_root(root), false)];
        while !round.is_empty() {
            let (source, edition) = (&*self.source, self.edition);
            let read = each(crew, round.len(), |at| {
                let (inside, _) = &round[at];
                let ready = Ready::module(source, inside.file(), edition).ok()?;
                let tokens = ready.tokens.view_in(Texts::One(0, &ready.text));
                let nodes = &ready.tree.nodes;
                let mut guess = Guess { source, config, edition, tokens, nodes, found: Vec::new() };
                if guess.path_of(0).is_ok() {
                    guess.modules(0, inside);
                }
                let found = guess.found;
                Some((ready, found))
            });
            let mut next = Vec::new();
            for ((inside, is_lone), read) in round.iter().zip(read) {
                if let Some((ready, found)) = read
                    && let Entry::Vacant(place) = self.ahead.entry(inside.file().into())
                {
                    if *is_lone {
                        self.lone.insert(inside.file().into());
                    }
                    place.insert(ready);
                    next.extend(found);
                }
            }
            round = next;
        }
    }
}

#[cfg(test)]
mod tests {
    use std::collections::HashMap;

    use super::super::{Memory, Modules};
    use super::*;
    use crate::crew::Alone;

    #[test]
    fn a_guess_follows_the_modules_that_are_there() {
        let text =
            "#![cfg_attr(no, cfg(no))] mod a; #[cfg(no)] mod b; #[path = \"x/y.rs\"] mod c; mod missing; mod bad;
            #[cfg_attr(yes, path = \"z.rs\", cfg(yes))] mod r#d; #[cfg_attr(yes, cfg(no))] mod gone;
            mod inline { mod e; #[path = \"q\"] mod deeper { mod f; } } fn f() { mod g; } m! { mod h; } mod again;";
        let files = [
            ("lib.rs", text),
            ("a.rs", "mod inner; #[path = \"lib.rs\"] mod circle;"),
            ("a/inner/mod.rs", "#![cfg(no)] mod never;"),
            ("a/inner/never.rs", ""),
            ("b.rs", ""),
            ("x/y.rs", "mod beside;"),
            ("x/beside.rs", "#[path = \"y.rs\"] mod circle;"),
            ("z.rs", ""),
            ("gone.rs", ""),
            ("inline/e.rs", ""),
            ("inline/q/f.rs", ""),
            ("g.rs", ""),
            ("h.rs", ""),
            ("bad.rs", "fn"),
            ("again.rs", "#[path = \"z.rs\"] mod z;"),
        ];
        let memory = files.iter().map(|&(path, text)| (path.into(), text.to_owned())).collect();
        let mut all = Files::new(Edition::E2021, Box::new(Memory(memory)));
        let mut config = Config::new([1, 90, 0]);
        config.set("yes", None);
        all.read_ahead(Path::new("lib.rs"), &config, &Alone);
        let mut found: Vec<_> = all.ahead.keys().map(|path| path.to_str().expect("it is a text")).collect();
        found.sort_unstable();
        let expected = ["a.rs", "a/inner/mod.rs", "again.rs", "inline/e.rs", "inline/q/f.rs", "lib.rs", "x/beside.rs"];
        assert_eq!(found, [&expected[..], &["x/y.rs", "z.rs"]].concat());
        // Each is used once.
        let first = all.open(Path::new("z.rs")).expect("it is read");
        assert!(!all.ahead.contains_key(Path::new("z.rs")));
        let second = all.open(Path::new("z.rs")).expect("it is read again");
        assert_eq!([first.number, second.number], [0, 1]);
        // Nobody asks again where a file is that was read ahead.
        all.source = Box::new(Memory(HashMap::new()));
        let root = Directory::of_root(Path::new("lib.rs"));
        assert!(all.module(0, "a", None, &root).is_ok());
        assert!(matches!(all.module(1, "missing", None, &root), Err(Trouble::Missing(..))));
    }
}
