//! The walk over a tree that makes a [`Piece`].
//!
//! `cfg` and `cfg_attr` are decided on the way, files of modules are read when `mod a;` comes, and a thing with an attribute
//! that may be a macro becomes a call as a whole. All comes in the order in which rustc's resolver sees it, so a `where`
//! stands before the parameters of a function.
//!
//! After `InvocationCollector` in `rustc_expand/src/expand.rs`, `rustc_expand/src/config.rs`, `rustc_ast/src/visit.rs`,
//! `rustc_resolve/src/def_collector.rs` and `rustc_resolve/src/build_reduced_graph.rs` at 6f5af70d5 (MIT or Apache-2.0).

use std::collections::{HashMap, HashSet};
use std::ops::Range;
use std::path::PathBuf;
use std::sync::Arc;

use super::{Call, Called, Defined, Fate, Grown, Hint, Piece, Seen, Spot, Step};
use crate::config::Config;
use crate::files::{Directory, File, MOST_NODES, Modules, Trouble};
use crate::hygiene::{Context, Transparency};
use crate::lex::Edition;
use crate::literal;
use crate::macros::bare;
use crate::names::{self, Def, DefKind, Ident, Name, Space, TreeKind, Uses, Words};
use crate::parse::meta::{self, Said};
use crate::parse::{Gate, Parsed, Stop, Tree, Why};
use crate::token::{Kind, Texts, View, Word};
use crate::tree::{
    AUTO, DEFAULT, GLOB, GLOBAL, INNER, LOADED, MACRO_STATEMENT, NAMED, NEGATIVE, NESTED, Node, NodeKind, OF_TRAIT,
    SEGMENTS, SEMI, TRY, TUPLE, TURBOFISH, TYPED, UNSAFE, children,
};

/// What is the same for the whole crate.
pub struct Rules {
    pub config: Config,
    /// Whether the crate is built with its tests.
    pub is_test: bool,
    /// Whether each test runs in a process of its own, because a panic ends it (`-Zpanic-abort-tests`).
    pub aborts_tests: bool,
    /// The attributes of the compiler.
    pub attributes: HashSet<Name>,
    /// The macros that the compiler expands by itself, for the crates that declare them.
    pub builtins: HashMap<Name, Uses>,
    /// The crate's own edition.
    pub edition: Edition,
    pub crate_name: String,
    /// What the start of a path is replaced with where a program says it (`--remap-path-prefix`). The last one that fits
    /// counts.
    pub remaps: Vec<(PathBuf, PathBuf)>,
}

/// Something that rustc would complain about. The token says where.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Wrong {
    /// A `cfg` that says nothing, or that stands where nothing can be taken away.
    Cfg(u32),
    /// An attribute whose brackets make no sense.
    Attribute(u32),
    File(Trouble),
}

/// A text with its tree.
#[derive(Clone, Copy)]
pub struct Input<'t> {
    pub tokens: View<'t>,
    pub nodes: &'t [Node],
    /// The caller's number for this text. Together with the number of a token it says which attribute is meant.
    pub number: u32,
    /// The number of its first node, so that each node of the crate has a number of its own.
    pub first_node: u32,
}

/// See the head of this module.
pub struct Walk<'w> {
    rules: &'w Rules,
    words: &'w mut Words,
    files: &'w mut dyn Modules,
    /// The attributes that are known to be marks for others, by the numbers of their text and of the first token of their
    /// path.
    marks: &'w HashSet<(u32, u32)>,
    directory: Arc<Directory>,
    is_in_block: bool,
    in_attribute: bool,
    piece: Piece,
}

/// An attribute that is still there after `cfg_attr`.
struct Attr {
    /// Its path, if that is one name.
    name: Option<Ident>,
    /// The first token of the path.
    token: u32,
    path: Range<u32>,
    is_inner: bool,
    /// Whether it is one of the compiler, or a mark for others.
    is_known: bool,
    value: Value,
}

enum Value {
    Nothing,
    Group(u32),
    /// Behind `=`: a node of this tree or, if there is none, of the text itself.
    Expr(Option<Arc<Tree>>, usize),
}

/// An attribute of something that a derive reads.
pub struct Says {
    /// Empty if it is no single name.
    pub name: String,
    /// What is in the brackets.
    pub tokens: Range<u32>,
    /// Its arguments, from this bracket on.
    pub group: Option<u32>,
    /// Whether it says nothing but its name.
    pub is_word: bool,
}

/// What an attribute says behind its name.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Told {
    Nothing,
    /// `= "…"`.
    Text(String),
    /// `(…)`, from this token on.
    Group(u32),
    Other,
}

/// How a node is read that can be one of several things.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Role {
    Type,
    Pattern,
    Expr,
    MaybeExpr,
    Receiver,
}

impl Role {
    fn spot(self) -> Spot {
        match self {
            Role::Type => Spot::Type,
            Role::Pattern => Spot::Pattern,
            Role::Expr => Spot::Expr,
            Role::MaybeExpr => Spot::MaybeExpr,
            Role::Receiver => Spot::Receiver,
        }
    }
}

type Walked<T = ()> = Parsed<T>;

/// The number of the first node of a tree that belongs to no text. Two others are taken by what the compiler adds.
const ASIDE: u32 = MOST_NODES + 2;

impl<'w> Walk<'w> {
    pub fn new(
        rules: &'w Rules,
        words: &'w mut Words,
        files: &'w mut dyn Modules,
        marks: &'w HashSet<(u32, u32)>,
        directory: Arc<Directory>,
    ) -> Walk<'w> {
        Walk { rules, words, files, marks, directory, is_in_block: false, in_attribute: false, piece: Piece::default() }
    }

    /// Says where a call stood whose result comes next.
    pub fn at(mut self, call: &Call, in_attribute: bool) -> Walk<'w> {
        self.directory = call.directory.clone();
        self.is_in_block = call.is_in_block;
        self.in_attribute = in_attribute;
        self
    }

    pub fn finish(mut self) -> Piece {
        self.piece.fates.sort_unstable_by_key(|&(node, _)| node);
        self.piece.hints.sort_by_key(|&(node, _)| node);
        self.piece
    }

    /// The crate, from its first file on. The compiler puts its library in front, and `added` says who wrote that: with
    /// the names of the compiler, and with those of the crate.
    pub fn krate(&mut self, file: &File, added: [Context; 2]) -> Walked {
        let on = &file.input();
        let mut attributes = Vec::new();
        let mut is_there = true;
        for node in on.attributes_of_file() {
            if !self.attribute(on, None, node, &mut attributes, true)? {
                // What stands before it stays, and so does what the compiler adds.
                is_there = false;
                break;
            }
        }
        if self.called(on, 0, &attributes, Spot::Crate)? {
            return Ok(());
        }
        if self.rules.is_test {
            // They say what the harness is like.
            for name in ["test_runner", "reexport_test_harness_main"] {
                let name = self.words.add(name);
                if let Some(attribute) = attributes.iter().find(|attribute| attribute.is(name)) {
                    return Err(Stop { why: Why::Unknown, token: attribute.token });
                }
            }
        }
        self.library(&attributes, added);
        if is_there {
            self.grow(on, 1..on.nodes.len());
            self.items(on, 0, Spot::Items)?;
        }
        self.own_attributes(on, &attributes)
    }

    /// `extern crate std;` and the import of its prelude.
    ///
    /// After `rustc_builtin_macros/src/standard_library_imports.rs` at 6f5af70d5 (MIT or Apache-2.0).
    fn library(&mut self, attributes: &[Attr], [own, of_crate]: [Context; 2]) {
        let mut has = |name| {
            let name = self.words.add(name);
            attributes.iter().any(|attribute| attribute.is(name))
        };
        if has("no_core") {
            return;
        }
        let library = if has("no_std") { "core" } else { "std" };
        let (prelude, is_old) = match self.rules.edition {
            Edition::E2015 => ("rust_2015", true),
            Edition::E2018 => ("rust_2018", false),
            Edition::E2021 => ("rust_2021", false),
            Edition::E2024 => ("rust_2024", false),
        };
        let name = self.words.add(library);
        let context = if is_old { of_crate } else { own };
        self.step(Step::ExternCrate {
            original: None,
            name: Ident { name, context },
            vis: Seen::Inherited,
            macros: None,
            number: MOST_NODES,
        });
        let path = [name, self.words.add("prelude"), self.words.add(prelude)];
        let path = is_old.then_some(Name::ROOT).into_iter().chain(path);
        let path = path.map(|name| Ident { name, context: own }).collect();
        self.piece.uses.push(names::Tree { path, kind: TreeKind::Glob(own), context: own, number: MOST_NODES + 1 });
        self.step(Step::UsePrelude(self.piece.uses.len() as u32 - 1));
    }

    /// Writes down that these nodes are in the piece.
    fn grow(&mut self, on: &Input, nodes: Range<usize>) {
        self.piece.grown.push(Grown::Nodes { text: on.number, nodes });
    }

    /// What a macro made.
    pub fn made(&mut self, on: &Input, spot: Spot) -> Walked {
        self.grow(on, 0..on.nodes.len());
        let mut next = 0;
        while next < on.nodes.len() {
            self.thing(on, next, spot)?;
            next += on.nodes[next].size as usize;
        }
        Ok(())
    }

    /// What a derive made for something in a block. That can only be items.
    pub fn items_in_block(&mut self, on: &Input) -> Walked {
        self.grow(on, 0..on.nodes.len());
        let mut next = 0;
        while next < on.nodes.len() {
            self.item(on, next, Spot::Statements)?;
            next += on.nodes[next].size as usize;
        }
        Ok(())
    }

    /// Goes on with this piece.
    pub fn after(mut self, piece: Piece) -> Self {
        self.piece = piece;
        self
    }

    /// The items of a file that is no module of its own.
    pub fn included(&mut self, on: &Input) -> Walked {
        if let Some(first) = children(on.nodes, 0).next()
            && on.nodes[first].has(INNER)
        {
            // Nothing is there that it could belong to.
            return Err(Stop { why: Why::Token, token: on.nodes[first].token });
        }
        self.grow(on, 1..on.nodes.len());
        self.items(on, 0, Spot::Items)
    }

    /// One thing. For the crate itself, there is [`Walk::krate`].
    pub fn one(&mut self, on: &Input, node: usize, spot: Spot) -> Walked {
        self.grow(on, node..node + on.nodes[node].size as usize);
        self.thing(on, node, spot)
    }

    fn thing(&mut self, on: &Input, node: usize, spot: Spot) -> Walked {
        match spot {
            Spot::Crate | Spot::Items => self.item(on, node, Spot::Items),
            Spot::TraitItems | Spot::ImplItems | Spot::ForeignItems => self.member(on, node, spot),
            Spot::Statements => self.statement(on, node),
            Spot::Expr => self.node(on, node, Role::Expr),
            Spot::MaybeExpr => self.node(on, node, Role::MaybeExpr),
            Spot::Receiver => self.node(on, node, Role::Receiver),
            Spot::Type => self.node(on, node, Role::Type),
            Spot::Pattern => self.node(on, node, Role::Pattern),
            Spot::Field => self.field(on, node),
            Spot::Variant => self.variant(on, node),
            Spot::Arm | Spot::FieldValue | Spot::FieldPattern | Spot::GenericParam | Spot::Param | Spot::Predicate => {
                self.node(on, node, Role::Type)
            }
        }
    }

    // Names.

    fn ident(&mut self, on: &Input, token: u32) -> Walked<Ident> {
        let word = on.tokens.list[token as usize].word();
        if word == Word::Unicode {
            // Two spellings of it can be the same name.
            return Err(Stop { why: Why::Unknown, token });
        }
        let name = match word {
            Word::DollarCrate => Name::DOLLAR_CRATE,
            _ => self.words.add(bare(on.tokens.text(token))),
        };
        Ok(Ident { name, context: on.context(token) })
    }

    /// The names of a path, as a range of [`Piece::idents`].
    fn path(&mut self, on: &Input, path: usize) -> Walked<Range<u32>> {
        let first = self.piece.idents.len() as u32;
        let node = on.nodes[path];
        if node.has(GLOBAL) {
            self.piece.idents.push(Ident { name: Name::ROOT, context: on.context(node.token - 1) });
        }
        if node.has(SEGMENTS) {
            for segment in children(on.nodes, path).filter(|&child| on.kind(child) == NodeKind::Segment) {
                let name = self.ident(on, on.nodes[segment].token)?;
                self.piece.idents.push(name);
            }
        } else {
            for at in 0..u32::from(node.count) {
                let name = self.ident(on, node.token + 2 * at)?;
                self.piece.idents.push(name);
            }
        }
        Ok(first..self.piece.idents.len() as u32)
    }

    fn def(on: &Input, kind: DefKind, node: usize) -> Def {
        Def { kind, number: on.first_node + node as u32 }
    }

    fn step(&mut self, step: Step) {
        self.piece.steps.push(step);
    }

    fn wrong(&mut self, wrong: Wrong) {
        self.piece.wrong.push(wrong);
    }

    // Attributes.

    /// Adds an attribute, or those that it stands for. Returns whether what it belongs to is still there. `can_go` says
    /// whether it can be taken away.
    fn attribute(
        &mut self,
        on: &Input,
        tree: Option<&Arc<Tree>>,
        node: usize,
        list: &mut Vec<Attr>,
        can_go: bool,
    ) -> Walked<bool> {
        let nodes = tree.map_or(on.nodes, |tree| &tree.nodes);
        let mut parts = children(nodes, node);
        let path = parts.next().expect("an attribute has a path");
        let rest = parts.next();
        let Node { token, count, flags, size, .. } = nodes[path];
        let name = if count == 1 && flags == 0 && size == 1 { Some(self.ident(on, token)?) } else { None };
        let group = rest.filter(|&rest| nodes[rest].kind == NodeKind::Group).map(|group| nodes[group].token);
        match name.map(|name| name.name) {
            Some(Name::CFG) => {
                // rustc keeps what has a wrong condition.
                let Some(group) = group.filter(|_| can_go) else {
                    self.wrong(Wrong::Cfg(token));
                    return Ok(true);
                };
                let said = meta::cfg(on.tokens, self.rules.edition, group, &self.rules.config);
                return Ok(self.said(on, said, token, nodes[node].flags)?.unwrap_or(true));
            }
            Some(Name::CFG_ATTR) => {
                let Some(group) = group else {
                    self.wrong(Wrong::Cfg(token));
                    return Ok(true);
                };
                let flags = nodes[node].flags;
                let said = meta::cfg_attr(on.tokens, self.rules.edition, group, &self.rules.config, flags & INNER);
                let Some(made) = self.said(on, said, token, flags)? else { return Ok(true) };
                let made = Arc::new(made);
                let mut next = 0;
                while next < made.nodes.len() {
                    if !self.attribute(on, Some(&made), next, list, can_go)? {
                        return Ok(false);
                    }
                    next += made.nodes[next].size as usize;
                }
                return Ok(true);
            }
            // What the crate is has to be known before the first condition.
            Some(Name::CRATE_NAME | Name::CRATE_TYPE) if tree.is_some() => self.wrong(Wrong::Attribute(token)),
            _ => {}
        }
        let is_known = name.is_some_and(|name| self.rules.attributes.contains(&name.name))
            || self.marks.contains(&(on.number, token));
        let path = if is_known { 0..0 } else { self.path(&Input { nodes, ..*on }, path)? };
        let value = match (group, rest) {
            (Some(group), _) => Value::Group(group),
            (None, Some(value)) => Value::Expr(tree.cloned(), value),
            (None, None) => Value::Nothing,
        };
        let is_inner = nodes[node].has(INNER);
        list.push(Attr { name, token, path, is_inner, is_known, value });
        Ok(true)
    }

    /// Takes something that rustc reports as an error, but goes on after, for nothing.
    fn checked<T>(&mut self, result: Parsed<T>) -> Walked<Option<T>> {
        match result {
            Ok(result) => Ok(Some(result)),
            Err(Stop { why: Why::Token, token }) => {
                self.wrong(Wrong::Attribute(token));
                Ok(None)
            }
            Err(stop) => Err(stop),
        }
    }

    /// What a condition says, behind an attribute with these flags.
    fn said<T>(&mut self, on: &Input, said: Parsed<Said<T>>, token: u32, flags: u16) -> Walked<Option<T>> {
        let said = self.checked(said)?;
        if flags & UNSAFE != 0 || said.as_ref().is_none_or(|said| said.is_wrong) {
            self.wrong(Wrong::Cfg(token));
        }
        Ok(said.map(|said| {
            self.piece.gates.extend(said.gates.into_iter().map(|(gate, token)| (gate, on.context(token))));
            said.found
        }))
    }

    /// Writes down what became of a node.
    fn note(&mut self, on: &Input, node: usize, fate: Fate) {
        self.piece.fates.push((on.first_node + node as u32, fate));
    }

    /// The attributes of a node, or `None` if it is not there or became a call.
    fn settled(&mut self, on: &Input, node: usize, spot: Spot) -> Walked<Option<Vec<Attr>>> {
        let mut list = Vec::new();
        if on.nodes[node].size == 1 {
            return Ok(Some(list));
        }
        let can_go = !matches!(spot, Spot::Expr | Spot::Receiver);
        let is_function = on.kind(node) == NodeKind::Fn;
        for child in children(on.nodes, node) {
            match on.kind(child) {
                NodeKind::Attr => {
                    if !self.attribute(on, None, child, &mut list, can_go)? {
                        self.note(on, node, Fate::Gone);
                        return Ok(None);
                    }
                }
                // What stands at the start of its body belongs to the function.
                NodeKind::Block if is_function => {
                    for inner in children(on.nodes, child).filter(|&inner| on.kind(inner) == NodeKind::Attr) {
                        if !self.attribute(on, None, inner, &mut list, can_go)? {
                            self.note(on, node, Fate::Gone);
                            return Ok(None);
                        }
                    }
                }
                _ => {}
            }
        }
        Ok(if self.called(on, node, &list, spot)? { None } else { Some(list) })
    }

    /// Whether the attributes let a node stay. This writes nothing down.
    fn stays(&mut self, on: &Input, node: usize) -> Walked<bool> {
        let (calls, gates, wrong) = (self.piece.calls.len(), self.piece.gates.len(), self.piece.wrong.len());
        let mut stays = true;
        let mut list = Vec::new();
        for child in children(on.nodes, node).filter(|&child| on.kind(child) == NodeKind::Attr) {
            if !self.attribute(on, None, child, &mut list, true)? {
                stays = false;
                break;
            }
        }
        debug_assert_eq!(calls, self.piece.calls.len());
        self.piece.gates.truncate(gates);
        self.piece.wrong.truncate(wrong);
        Ok(stays)
    }

    /// Whether attributes let something stay that can have no others than conditions. They stand one behind the other.
    pub fn conditions(&mut self, on: &Input, attributes: Range<usize>) -> Walked<bool> {
        let mut list = Vec::new();
        let mut next = attributes.start;
        while next < attributes.end {
            if on.kind(next) == NodeKind::Attr && !self.attribute(on, None, next, &mut list, true)? {
                return Ok(false);
            }
            if on.kind(next) != NodeKind::Attr || !list.is_empty() {
                return Err(Stop { why: Why::Unknown, token: on.nodes[next].token });
            }
            next += on.nodes[next].size as usize;
        }
        Ok(true)
    }

    /// Makes a call of a node if one of its attributes may be a macro.
    fn called(&mut self, on: &Input, node: usize, attributes: &[Attr], spot: Spot) -> Walked<bool> {
        let Some(first) = attributes.iter().position(|attribute| !attribute.is_known) else { return Ok(false) };
        let paths = self.piece.paths.len() as u32;
        for derive in &attributes[first + 1..] {
            let (Some(Ident { name: Name::DERIVE, .. }), &Value::Group(group)) = (derive.name, &derive.value) else {
                continue;
            };
            // If something is wrong with it, it is reported when its turn comes.
            if let Ok(paths) = meta::paths(on.tokens, self.rules.edition, group) {
                self.paths(on, paths)?;
            }
        }
        let Attr { token, is_inner, ref path, .. } = attributes[first];
        let derives = paths..self.piece.paths.len() as u32;
        let what = Called::Attribute { text: on.number, token, node, is_inner, derives };
        self.call(on, [node, token as usize], what, path.clone(), [on.tokens.writer(token); 2], spot);
        Ok(true)
    }

    /// The attributes of a node once all conditions are decided, or `None` if they take it away.
    pub fn attributes_of(&mut self, on: &Input, node: usize) -> Walked<Option<Vec<Says>>> {
        let mut list = Vec::new();
        for child in children(on.nodes, node).filter(|&child| on.kind(child) == NodeKind::Attr) {
            if !self.attribute(on, None, child, &mut list, true)? {
                return Ok(None);
            }
        }
        let says = |one: Attr| {
            let group = if let Value::Group(group) = one.value { Some(group) } else { None };
            let end = group.map_or(one.token, |group| on.tokens.partner(group)) + 1;
            let name = one.name.map_or_else(String::new, |name| self.words.text(name.name).to_owned());
            Says { name, tokens: one.token..end, group, is_word: matches!(one.value, Value::Nothing) }
        };
        Ok(Some(list.into_iter().map(says).collect()))
    }

    /// What an attribute of a node says, once all conditions are decided. `None` if there is none.
    pub fn said_by(&mut self, on: &Input, node: usize, name: &str) -> Walked<Option<Told>> {
        let name = self.words.add(name);
        let mut list = Vec::new();
        for child in children(on.nodes, node).filter(|&child| on.kind(child) == NodeKind::Attr) {
            self.attribute(on, None, child, &mut list, true)?;
        }
        let found = list.iter().find(|attribute| attribute.is(name));
        Ok(found.map(|attribute| match (&attribute.value, self.text_of(on, &list, name)) {
            (Value::Nothing, _) => Told::Nothing,
            (_, Some(text)) => Told::Text(text),
            (&Value::Group(group), _) => Told::Group(group),
            _ => Told::Other,
        }))
    }

    /// The paths in the brackets of `#[derive(…)]`, as [`Piece::paths`]. Returns whether there is nothing else.
    pub fn derives(&mut self, on: &Input, group: u32) -> Walked<bool> {
        let paths = meta::paths(on.tokens, self.rules.edition, group)?;
        let is_right = !paths.is_wrong;
        self.paths(on, paths)?;
        Ok(is_right)
    }

    fn paths(&mut self, on: &Input, Said { found: (tree, found), .. }: Said<(Tree, Vec<usize>)>) -> Walked {
        let on = Input { nodes: &tree.nodes, ..*on };
        for path in found {
            self.piece.writers.push(on.writers_of_path(path));
            let path = self.path(&on, path)?;
            self.piece.paths.push(path);
        }
        Ok(())
    }

    /// Who wrote something from one of these tokens to the other.
    fn writer_of(&mut self, on: &Input, first: u32, last: u32) -> Context {
        self.either(on, [on.tokens.writer(first), on.tokens.writer(last)])
    }

    fn either(&mut self, on: &Input, ends: [Context; 2]) -> Context {
        if ends[0] != ends[1] {
            self.piece.mixed.push((on.number, ends));
        }
        both(ends)
    }

    /// Writes down which unstable syntax a node is that is really there.
    fn late_gate(&mut self, on: &Input, node: usize) {
        let has = |flag| on.nodes[node].has(flag);
        let gate = match on.kind(node) {
            NodeKind::Trait if has(AUTO) => Gate::AutoTraits,
            NodeKind::TraitAlias => Gate::TraitAlias,
            NodeKind::MacroDef => Gate::DeclMacro,
            NodeKind::Impl if has(NEGATIVE) => Gate::NegativeImpls,
            NodeKind::Fn if has(DEFAULT) => Gate::MinSpecialization,
            NodeKind::Impl | NodeKind::Const | NodeKind::TypeAlias if has(DEFAULT) => Gate::Specialization,
            NodeKind::Block if has(TRY) => Gate::TryBlocks,
            _ => return,
        };
        self.piece.gates.push((gate, on.tokens.writer(on.nodes[node].token)));
    }

    /// Writes a call down, which takes the place of a node.
    fn call(
        &mut self,
        on: &Input,
        [node, first]: [usize; 2],
        what: Called,
        path: Range<u32>,
        writers: [Context; 2],
        spot: Spot,
    ) {
        let number = self.piece.calls.len() as u32;
        self.note(on, node, Fate::Call(number));
        self.piece.calls.push(Call {
            what,
            spot,
            path,
            writers,
            first: first as u32,
            input: on.number,
            directory: self.directory.clone(),
            is_in_block: self.is_in_block,
        });
        self.step(match spot {
            Spot::Items | Spot::Statements => Step::ItemCall(number),
            _ if self.in_attribute => Step::AttributeCall(number),
            Spot::Crate | Spot::TraitItems | Spot::ForeignItems | Spot::Variant => Step::Call(number, true),
            _ => Step::Call(number, false),
        });
    }

    /// Writes down which attributes of the compiler are there, and goes into their values.
    fn attributes(&mut self, on: &Input, list: &[Attr]) -> Walked {
        for attribute in list {
            if let Some(name) = attribute.name
                && self.rules.attributes.contains(&name.name)
            {
                self.step(Step::Attribute(name));
            }
            match &attribute.value {
                Value::Nothing | Value::Group(_) => {}
                Value::Expr(None, value) => self.node(on, *value, Role::Expr)?,
                Value::Expr(Some(tree), value) => {
                    // It is no part of the text, so its nodes have numbers that no others have.
                    let on = &Input { nodes: &tree.nodes, first_node: ASIDE, ..*on };
                    self.node(on, *value, Role::Expr)?;
                }
            }
        }
        Ok(())
    }

    /// Writes down what the attributes of an item say to later stages.
    fn hints(&mut self, on: &Input, node: usize, list: &[Attr]) -> Walked {
        let number = on.first_node + node as u32;
        for attribute in list {
            match attribute.name.map(|name| name.name) {
                Some(Name::REPR | Name::ONE_OF) => {
                    let Value::Group(group) = attribute.value else { continue };
                    let said = self.checked(meta::hints(on.tokens, self.rules.edition, group))?.unwrap_or_default();
                    for (word, literal) in said {
                        let word = bare(on.tokens.text(word)).into();
                        let is_repr = attribute.name.is_some_and(|name| name.name == Name::REPR);
                        let literal = literal.map(|literal| on.tokens.text(literal).into());
                        let hint = if is_repr { Hint::Repr(word, literal) } else { Hint::OneOf(word) };
                        self.piece.hints.push((number, hint));
                    }
                }
                Some(Name::UNSTABLE_BODY) => self.piece.hints.push((number, Hint::UnstableBody)),
                Some(Name::TARGET_FEATURE) => self.piece.hints.push((number, Hint::TargetFeature)),
                Some(Name::THREAD_LOCAL) => self.piece.hints.push((number, Hint::ThreadLocal)),
                _ => {}
            }
        }
        Ok(())
    }

    /// The same for those of a module or of the crate.
    fn own_attributes(&mut self, on: &Input, list: &[Attr]) -> Walked {
        let before = std::mem::replace(&mut self.in_attribute, true);
        let result = self.attributes(on, list);
        self.in_attribute = before;
        result
    }

    /// What `#[name = "…"]` says.
    fn text_of(&self, on: &Input, list: &[Attr], name: Name) -> Option<String> {
        let attribute = list.iter().find(|attribute| attribute.is(name))?;
        let Value::Expr(tree, value) = &attribute.value else { return None };
        let nodes = tree.as_ref().map_or(on.nodes, |tree| &tree.nodes);
        let value = nodes[*value];
        if value.kind != NodeKind::Literal { None } else { literal::string(on.tokens, value.token).map(Into::into) }
    }

    // Items.

    fn items(&mut self, on: &Input, node: usize, spot: Spot) -> Walked {
        for item in children(on.nodes, node) {
            if on.kind(item).is_item() || on.kind(item) == NodeKind::MacroCall {
                if spot == Spot::Items { self.item(on, item, spot)? } else { self.member(on, item, spot)? }
            }
        }
        Ok(())
    }

    fn visibility(&mut self, on: &Input, node: usize) -> Walked<Seen> {
        let mut found = children(on.nodes, node).filter(|&child| on.kind(child) == NodeKind::Visibility);
        let Some(visibility) = found.next() else { return Ok(Seen::Inherited) };
        Ok(match children(on.nodes, visibility).next() {
            Some(path) => Seen::In(self.path(on, path)?),
            None => Seen::Public,
        })
    }

    fn declare(&mut self, on: &Input, node: usize, space: Space, kind: DefKind, vis: Seen) -> Walked {
        let name = self.ident(on, on.nodes[node].token)?;
        self.step(Step::Declare { name, space, def: Walk::def(on, kind, node), vis });
        Ok(())
    }

    /// `a!(…)`.
    fn bang(&mut self, on: &Input, node: usize, spot: Spot) -> Walked {
        let mut path = None;
        let mut group = None;
        for child in children(on.nodes, node) {
            match on.kind(child) {
                NodeKind::Path => path = Some(child),
                NodeKind::Group => group = Some(on.nodes[child].token),
                _ => {}
            }
        }
        let path = path.expect("a call has a path");
        let first = (on.nodes[path].token - u32::from(on.nodes[path].has(GLOBAL))) as usize;
        let (writers, path) = (on.writers_of_path(path), self.path(on, path)?);
        self.call(on, [node, first], Called::Bang { group: group.expect("a call has brackets") }, path, writers, spot);
        Ok(())
    }

    /// An item of a module or block. `spot` says which.
    fn item(&mut self, on: &Input, node: usize, spot: Spot) -> Walked {
        let Some(attributes) = self.settled(on, node, spot)? else { return Ok(()) };
        self.item_with(on, node, spot, attributes)
    }

    fn item_with(&mut self, on: &Input, node: usize, spot: Spot, attributes: Vec<Attr>) -> Walked {
        let has = |name| attributes.iter().any(|attribute| attribute.is(name));
        let kind = on.kind(node);
        if kind == NodeKind::MacroCall {
            return self.bang(on, node, spot);
        }
        self.late_gate(on, node);
        self.hints(on, node, &attributes)?;
        let in_attribute = std::mem::take(&mut self.in_attribute);
        match kind {
            NodeKind::Use => {
                let vis = self.visibility(on, node)?;
                let tree = children(on.nodes, node).find(|&child| on.kind(child) == NodeKind::UseTree);
                let tree = self.use_tree(on, tree.expect("an import has a tree"), Some(node))?;
                let number = self.piece.uses.len() as u32;
                self.piece.uses.push(tree);
                self.step(if has(Name::PRELUDE_IMPORT) { Step::UsePrelude(number) } else { Step::Use(number, vis) });
                self.attributes(on, &attributes)?;
            }
            NodeKind::ExternCrate => {
                let vis = self.visibility(on, node)?;
                let found = self.ident(on, on.nodes[node].token)?;
                let rename = children(on.nodes, node).find(|&child| on.kind(child) == NodeKind::Rename);
                let (original, name) = match rename {
                    Some(rename) => (Some(found.name), self.ident(on, on.nodes[rename].token)?),
                    None => (None, found),
                };
                let macros = self.macro_use(on, &attributes)?;
                let number = on.first_node + node as u32;
                self.step(Step::ExternCrate { original, name, vis, macros, number });
                self.attributes(on, &attributes)?;
            }
            NodeKind::Mod => self.module(on, node, spot, attributes)?,
            NodeKind::Enum | NodeKind::Trait => {
                let kind = if kind == NodeKind::Enum { DefKind::Enum } else { DefKind::Trait };
                self.open_module(on, node, kind, false)?;
                self.attributes(on, &attributes)?;
                self.signature(on, node)?;
                for child in children(on.nodes, node) {
                    match on.kind(child) {
                        NodeKind::Variant => self.variant(on, child)?,
                        child_kind if child_kind.is_item() || child_kind == NodeKind::MacroCall => {
                            self.member(on, child, Spot::TraitItems)?;
                        }
                        _ => {}
                    }
                }
                self.step(Step::Close);
            }
            NodeKind::Struct => {
                let is_open = has(Name::NON_EXHAUSTIVE);
                self.structure(on, node, DefKind::Struct, is_open)?;
                self.attributes(on, &attributes)?;
                self.signature(on, node)?;
                self.fields(on, node)?;
            }
            NodeKind::Union => {
                let vis = self.visibility(on, node)?;
                self.declare(on, node, Space::Types, DefKind::Union, vis)?;
                self.attributes(on, &attributes)?;
                self.signature(on, node)?;
                self.fields(on, node)?;
            }
            NodeKind::MacroRules | NodeKind::MacroDef => self.macro_def(on, node, &attributes)?,
            NodeKind::Impl => {
                let vis = self.visibility(on, node)?;
                self.step(Step::Visibility(vis));
                self.attributes(on, &attributes)?;
                self.signature(on, node)?;
                let header = 1 + usize::from(on.nodes[node].has(OF_TRAIT));
                for member in on.parts(node).skip(header) {
                    self.member(on, member, Spot::ImplItems)?;
                }
            }
            NodeKind::ForeignMod => {
                let vis = self.visibility(on, node)?;
                self.step(Step::Visibility(vis));
                self.attributes(on, &attributes)?;
                self.items(on, node, Spot::ForeignItems)?;
            }
            _ => {
                let vis = self.visibility(on, node)?;
                let declared = match kind {
                    NodeKind::Const => Some((Space::Values, DefKind::Constant)),
                    NodeKind::Static => Some((Space::Values, DefKind::Static)),
                    NodeKind::Fn => Some((Space::Values, DefKind::Function)),
                    NodeKind::TypeAlias => Some((Space::Types, DefKind::Alias)),
                    NodeKind::TraitAlias => Some((Space::Types, DefKind::TraitAlias)),
                    _ => None,
                };
                match declared {
                    Some((space, def)) => self.declare(on, node, space, def, vis.clone())?,
                    None => self.step(Step::Visibility(vis.clone())),
                }
                if kind == NodeKind::Fn
                    && let Some((name, uses)) = self.as_macro(on, node, &attributes)?
                {
                    let def = Walk::def(on, DefKind::Macro(uses), node);
                    self.step(Step::ProceduralMacro { name, def, vis });
                }
                self.attributes(on, &attributes)?;
                self.signature(on, node)?;
            }
        }
        self.in_attribute = in_attribute;
        Ok(())
    }

    /// Everything that belongs to an item but its attributes and its own items, fields and variants.
    fn signature(&mut self, on: &Input, node: usize) -> Walked {
        let kind = on.kind(node);
        let def = match kind {
            NodeKind::TypeAlias => Some(DefKind::Alias),
            NodeKind::Struct => Some(DefKind::Struct),
            NodeKind::Union => Some(DefKind::Union),
            NodeKind::Enum => Some(DefKind::Enum),
            NodeKind::Trait => Some(DefKind::Trait),
            _ => None,
        };
        // The parameters come first, and what `where` says about them.
        for wanted in [NodeKind::Generics, NodeKind::Where] {
            for child in children(on.nodes, node).filter(|&child| on.kind(child) == wanted) {
                let before = self.piece.fates.len();
                self.node(on, child, Role::Type)?;
                let Some(def) = def else { continue };
                let gone = &self.piece.fates[before..];
                let is_lifetime = |&param: &usize| {
                    on.kind(param) == NodeKind::LifetimeParam
                        && !gone.contains(&(on.first_node + param as u32, Fate::Gone))
                };
                let lifetimes = children(on.nodes, child).filter(is_lifetime).count();
                if lifetimes > 0 {
                    self.piece.lifetimes.push((Walk::def(on, def, node), lifetimes as u32));
                }
            }
        }
        let parts = on.parts(node);
        if kind == NodeKind::Field {
            // Its value comes before its type.
            let parts: Vec<usize> = parts.collect();
            for &value in &parts[1..] {
                self.node(on, value, Role::Expr)?;
            }
            return self.node(on, parts[0], Role::Type);
        }
        for (at, part) in parts.enumerate() {
            match kind {
                NodeKind::Fn | NodeKind::ConstItem if on.kind(part) == NodeKind::Block => self.block(on, part)?,
                // What follows are the items.
                NodeKind::Trait if on.kind(part) != NodeKind::Bounds => break,
                NodeKind::Impl if at > usize::from(on.nodes[node].has(OF_TRAIT)) => break,
                NodeKind::Const | NodeKind::Static if at > 0 => self.node(on, part, Role::Expr)?,
                _ => self.node(on, part, Role::Type)?,
            }
        }
        Ok(())
    }

    /// Starts a module, enum or trait.
    fn open_module(&mut self, on: &Input, node: usize, kind: DefKind, no_prelude: bool) -> Walked {
        let vis = self.visibility(on, node)?;
        let name = on.nodes[node].token;
        // The first token of the item counts, unless a person wrote it.
        let visibility = children(on.nodes, node).find(|&child| on.kind(child) == NodeKind::Visibility);
        let first = visibility.map_or(name - 1, |visibility| on.nodes[visibility].token);
        let context = self.writer_of(on, first, name - 1);
        let name = self.ident(on, name)?;
        self.step(Step::OpenModule { name, def: Walk::def(on, kind, node), vis, context, no_prelude });
        Ok(())
    }

    fn module(&mut self, on: &Input, node: usize, spot: Spot, mut attributes: Vec<Attr>) -> Walked {
        let attribute = self.text_of(on, &attributes, Name::PATH);
        if attribute.is_none()
            && let Some(wrong) = attributes.iter().find(|attribute| attribute.is(Name::PATH))
        {
            self.wrong(Wrong::Attribute(wrong.token));
        }
        let name = self.ident(on, on.nodes[node].token)?.name;
        let name = self.words.text(name).to_owned();
        let outside = if self.is_in_block { Arc::new(self.directory.in_block()) } else { self.directory.clone() };
        let number = on.first_node + node as u32;
        let (file, inside) = if on.nodes[node].has(LOADED) {
            (None, Arc::new(outside.inline(&name, attribute.as_deref())))
        } else {
            match self.files.module(number, &name, attribute.as_deref(), &outside) {
                Ok((file, inside)) => (Some(file), inside),
                Err(trouble) => {
                    self.wrong(Wrong::File(trouble));
                    (None, outside)
                }
            }
        };
        let inner = file.as_deref().map(File::input);
        // The attributes at the start of the file belong to the module as well.
        let outer = attributes.len();
        if let Some(inner) = &inner {
            for child in inner.attributes_of_file() {
                if !self.attribute(inner, None, child, &mut attributes, true)? {
                    self.note(on, node, Fate::Gone);
                    return Ok(());
                }
            }
            if self.called(inner, node, &attributes, spot)? {
                // The attribute stands in the file, but the module does not.
                self.piece.calls.last_mut().expect("it was just made").input = on.number;
                self.piece.fates.last_mut().expect("it was just made").0 = number;
                return Ok(());
            }
        }
        let has = |name| attributes.iter().any(|attribute| attribute.is(name));
        self.open_module(on, node, DefKind::Module, has(Name::NO_IMPLICIT_PRELUDE))?;
        let outside = std::mem::replace(&mut self.directory, inside);
        let is_in_block = std::mem::take(&mut self.is_in_block);
        match &inner {
            Some(inner) => self.items(inner, 0, Spot::Items)?,
            None => self.items(on, node, Spot::Items)?,
        }
        self.directory = outside;
        self.is_in_block = is_in_block;
        self.own_attributes(on, &attributes[..outer])?;
        if let Some(inner) = &inner {
            self.own_attributes(inner, &attributes[outer..])?;
        }
        let keeps = has(Name::MACRO_USE) || has(Name::MACRO_ESCAPE);
        if keeps {
            self.note(on, node, Fate::Open);
        }
        self.step(if keeps { Step::CloseAndKeep } else { Step::Close });
        Ok(())
    }

    fn use_tree(&mut self, on: &Input, node: usize, item: Option<usize>) -> Walked<names::Tree> {
        let number = on.first_node + item.unwrap_or(node) as u32;
        let Node { token, flags, .. } = on.nodes[node];
        let mut parts = children(on.nodes, node).peekable();
        let path = parts.next_if(|&part| on.kind(part) == NodeKind::Path);
        let mut idents = Vec::new();
        // Where the path starts and ends, and where the whole tree ends.
        let (mut first, mut last) = (token, token);
        if let Some(path) = path {
            let names = self.path(on, path)?;
            idents.extend_from_slice(self.piece.list(&names));
            self.piece.idents.truncate(names.start as usize);
            first = on.nodes[path].token - u32::from(on.nodes[path].has(GLOBAL));
            last = on.last_of_path(path);
        } else if flags & GLOBAL != 0 {
            idents.push(Ident { name: Name::ROOT, context: on.context(token) });
        }
        let start = self.writer_of(on, first, last);
        // Where the star or the bracket stands, if there is one.
        let is_sign = |&at: &u32| matches!(on.tokens.list[at as usize].kind, Kind::Star | Kind::OpenBrace);
        let sign = || (last..).find(is_sign).expect("the tree says that it is there");
        let (kind, end) = if flags & GLOB != 0 {
            let context = on.context(sign());
            (TreeKind::Glob(context), context)
        } else if flags & NESTED != 0 {
            let trees = parts.map(|part| self.use_tree(on, part, None)).collect::<Walked<Vec<_>>>()?;
            let open = sign();
            (TreeKind::Nested(trees), self.writer_of(on, open, on.tokens.partner(open)))
        } else {
            let rename = parts.next().map(|rename| self.ident(on, on.nodes[rename].token)).transpose()?;
            (TreeKind::Simple(rename), rename.map_or(start, |rename| rename.context))
        };
        let context = self.either(on, [start, end]);
        Ok(names::Tree { path: idents, kind, context, number })
    }

    /// What `#[macro_use]` says. After `MacroUseParser` in `rustc_attr_parsing/src/attributes/macro_attrs.rs`.
    fn macro_use(&mut self, on: &Input, attributes: &[Attr]) -> Walked<Option<Option<Range<u32>>>> {
        let first = self.piece.idents.len() as u32;
        let (mut is_there, mut is_all) = (false, false);
        for attribute in attributes.iter().filter(|attribute| attribute.is(Name::MACRO_USE)) {
            is_there = true;
            match attribute.value {
                Value::Nothing => is_all = true,
                Value::Group(group) => {
                    let said = self.checked(meta::names(on.tokens, self.rules.edition, group))?.unwrap_or_default();
                    if said.is_wrong {
                        self.wrong(Wrong::Attribute(group));
                    }
                    for name in said.found {
                        let name = self.ident(on, name)?;
                        self.piece.idents.push(name);
                    }
                }
                Value::Expr(..) => self.wrong(Wrong::Attribute(attribute.token)),
            }
        }
        let names = first..self.piece.idents.len() as u32;
        Ok(is_there.then_some(if is_all { None } else { Some(names) }))
    }

    /// The macro that a function of a macro crate stands for.
    fn as_macro(&mut self, on: &Input, node: usize, attributes: &[Attr]) -> Walked<Option<(Ident, Uses)>> {
        let has = |name| attributes.iter().any(|attribute| attribute.is(name));
        if has(Name::PROC_MACRO) {
            return Ok(Some((self.ident(on, on.nodes[node].token)?, Uses::CALL)));
        }
        if has(Name::PROC_MACRO_ATTRIBUTE) {
            return Ok(Some((self.ident(on, on.nodes[node].token)?, Uses::ATTRIBUTE)));
        }
        let Some(derive) = attributes.iter().find(|attribute| attribute.is(Name::PROC_MACRO_DERIVE)) else {
            return Ok(None);
        };
        let Value::Group(group) = derive.value else { return Ok(None) };
        let (edition, tokens) = (self.rules.edition, on.tokens);
        let Some(name) = self.checked(meta::first(tokens, edition, group))?.flatten() else { return Ok(None) };
        Ok(Some((self.ident(on, name)?, Uses::DERIVE)))
    }

    fn macro_def(&mut self, on: &Input, node: usize, attributes: &[Attr]) -> Walked {
        let has = |name| attributes.iter().any(|attribute| attribute.is(name));
        let name = self.ident(on, on.nodes[node].token)?;
        let mut uses = None;
        if let Some(builtin) = attributes.iter().find(|attribute| attribute.is(Name::RUSTC_BUILTIN_MACRO)) {
            // The compiler's own crates have macros that the compiler expands. What their rules say means nothing.
            let known = match builtin.value {
                Value::Group(group) => self.checked(meta::first(on.tokens, self.rules.edition, group))?.flatten(),
                _ => None,
            };
            let known = known.map(|token| self.ident(on, token)).transpose()?.unwrap_or(name);
            uses = self.rules.builtins.get(&known.name).copied();
        }
        let mut groups = children(on.nodes, node).filter(|&child| on.kind(child) == NodeKind::Group);
        let first = groups.next().map(|group| on.nodes[group].token);
        // `macro a(…) { … }` has one rule and no brackets around it.
        let body = if groups.next().is_some() { None } else { first };
        let uses = uses.unwrap_or_else(|| body.map_or(Uses::CALL, |body| self.uses(on, body)));
        let def = Walk::def(on, DefKind::Macro(uses), node);
        self.define(on, node, name, def, attributes)?;
        if on.kind(node) == NodeKind::MacroRules {
            // What the attributes say is looked up before the macro is there.
            self.attributes(on, attributes)?;
            self.step(Step::MacroRules { name, def, is_exported: has(Name::MACRO_EXPORT) });
        } else {
            let vis = self.visibility(on, node)?;
            self.step(Step::MacroItem { name, def, vis });
            self.attributes(on, attributes)?;
        }
        Ok(())
    }

    /// Writes down where the rules of a macro are, and what its attributes say of it.
    fn define(&mut self, on: &Input, node: usize, name: Ident, def: Def, attributes: &[Attr]) -> Walked {
        let is_macro_rules = on.kind(node) == NodeKind::MacroRules;
        let mut groups = children(on.nodes, node).filter(|&child| on.kind(child) == NodeKind::Group);
        let first = groups.next().map(|group| on.nodes[group].token).expect("a macro has brackets");
        let tokens = match groups.next().map(|group| on.nodes[group].token) {
            Some(last) => first..on.tokens.partner(last) + 1,
            None => first + 1..on.tokens.partner(first),
        };
        let words = |name: Name| {
            let groups = attributes.iter().filter(move |attribute| attribute.is(name)).filter_map(|attribute| {
                let Value::Group(group) = attribute.value else { return None };
                Some(group + 1..on.tokens.partner(group))
            });
            groups.flatten().filter(|&at| on.tokens.list[at as usize].kind == Kind::Ident)
        };
        let is_local_inside = words(Name::MACRO_EXPORT).any(|at| on.tokens.text(at) == "local_inner_macros");
        let allows = words(Name::ALLOW_INTERNAL_UNSTABLE).map(|at| self.ident(on, at).map(|ident| ident.name));
        let allows = allows.collect::<Walked<_>>()?;
        let transparency = match self.text_of(on, attributes, Name::RUSTC_MACRO_TRANSPARENCY).as_deref() {
            Some("transparent") => Transparency::Transparent,
            Some("semiopaque") => Transparency::SemiOpaque,
            Some("opaque") => Transparency::Opaque,
            _ if is_macro_rules => Transparency::SemiOpaque,
            _ => Transparency::Opaque,
        };
        let builtin = match attributes.iter().find(|attribute| attribute.is(Name::RUSTC_BUILTIN_MACRO)) {
            Some(Attr { value: Value::Group(group), .. }) => {
                // `#[rustc_builtin_macro(Default, attributes(default))]`
                let (first, end) = (self.ident(on, group + 1)?.name, on.tokens.partner(*group));
                let is_name = |&at: &u32| on.tokens.list[at as usize].kind == Kind::Ident;
                let helpers = (group + 5..end).filter(is_name).map(|at| self.ident(on, at).map(|ident| ident.name));
                Some((first, helpers.collect::<Walked<_>>()?))
            }
            Some(_) => Some((name.name, Vec::new())),
            None => None,
        };
        let mark = on.tokens.marks.get(on.nodes[node].token as usize);
        self.piece.macros.push(Defined {
            def,
            text: on.number,
            tokens,
            is_macro_rules,
            edition: mark.map_or(self.rules.edition, |mark| mark.edition()),
            transparency,
            is_local_inside,
            allows,
            builtin,
        });
        Ok(())
    }

    /// How a macro can be called, from the start of its rules: `(…) => …`, `attr (…) (…) => …` or `derive () (…) => …`.
    fn uses(&self, on: &Input, body: u32) -> Uses {
        let end = on.tokens.partner(body);
        let mut uses = Uses(0);
        let mut at = body + 1;
        let mut at_rule = true;
        while at < end {
            let token = on.tokens.list[at as usize];
            let next = if token.kind.is_open() { on.tokens.partner(at) + 1 } else { at + 1 };
            let how = if !at_rule {
                at_rule = matches!(token.kind, Kind::Semi | Kind::Comma);
                None
            } else if token.kind.is_open() {
                Some(Uses::CALL)
            } else if token.kind == Kind::Ident {
                match on.tokens.text(at) {
                    "attr" => Some(Uses::ATTRIBUTE),
                    "derive" => Some(Uses::DERIVE),
                    _ => None,
                }
            } else {
                None
            };
            if let Some(how) = how {
                uses = uses.and(how);
                at_rule = false;
            }
            at = next;
        }
        if uses == Uses(0) { Uses::CALL } else { uses }
    }

    /// A struct or a variant.
    fn structure(&mut self, on: &Input, node: usize, kind: DefKind, is_non_exhaustive: bool) -> Walked {
        let vis = self.visibility(on, node)?;
        let name = self.ident(on, on.nodes[node].token)?;
        let is_tuple = on.nodes[node].has(TUPLE);
        let constructor = if on.nodes[node].has(NAMED) {
            None
        } else {
            let first = self.piece.fields.len() as u32;
            // What is in a variant can be seen wherever the variant can.
            if is_tuple && kind == DefKind::Struct {
                for field in children(on.nodes, node).filter(|&child| on.kind(child) == NodeKind::Field) {
                    if self.stays(on, field)? {
                        let vis = self.visibility(on, field)?;
                        self.piece.fields.push(vis);
                    }
                }
            }
            let kind = if is_tuple { DefKind::TupleConstructor } else { DefKind::UnitConstructor };
            Some((Walk::def(on, kind, node), first..self.piece.fields.len() as u32))
        };
        self.step(Step::Structure { name, def: Walk::def(on, kind, node), vis, is_non_exhaustive, constructor });
        Ok(())
    }

    fn fields(&mut self, on: &Input, node: usize) -> Walked {
        for field in children(on.nodes, node).filter(|&child| on.kind(child) == NodeKind::Field) {
            self.field(on, field)?;
        }
        Ok(())
    }

    fn field(&mut self, on: &Input, node: usize) -> Walked {
        let Some(attributes) = self.settled(on, node, Spot::Field)? else { return Ok(()) };
        let vis = self.visibility(on, node)?;
        self.step(Step::Visibility(vis));
        self.attributes(on, &attributes)?;
        self.signature(on, node)
    }

    fn variant(&mut self, on: &Input, node: usize) -> Walked {
        let Some(attributes) = self.settled(on, node, Spot::Variant)? else { return Ok(()) };
        let is_open = attributes.iter().any(|attribute| attribute.is(Name::NON_EXHAUSTIVE));
        self.structure(on, node, DefKind::Variant, is_open)?;
        self.attributes(on, &attributes)?;
        self.fields(on, node)?;
        for child in children(on.nodes, node) {
            let is_value = !matches!(
                on.kind(child),
                NodeKind::Attr | NodeKind::Doc | NodeKind::Visibility | NodeKind::Restriction | NodeKind::Field
            );
            if is_value {
                self.node(on, child, Role::Expr)?;
            }
        }
        Ok(())
    }

    /// An item of a trait, of an `impl` or of `extern "C" { … }`.
    fn member(&mut self, on: &Input, node: usize, spot: Spot) -> Walked {
        let Some(attributes) = self.settled(on, node, spot)? else { return Ok(()) };
        if on.kind(node) == NodeKind::MacroCall {
            return self.bang(on, node, spot);
        }
        self.late_gate(on, node);
        self.hints(on, node, &attributes)?;
        let vis = self.visibility(on, node)?;
        let is_foreign = spot == Spot::ForeignItems;
        let (space, kind) = match on.kind(node) {
            NodeKind::Fn if is_foreign => (Space::Values, DefKind::Function),
            NodeKind::Fn => (Space::Values, DefKind::MemberFunction),
            NodeKind::Static => (Space::Values, DefKind::Static),
            NodeKind::Const => (Space::Values, DefKind::MemberConstant),
            NodeKind::TypeAlias if is_foreign => (Space::Types, DefKind::ForeignType),
            NodeKind::TypeAlias => (Space::Types, DefKind::MemberType),
            _ => return Err(Stop { why: Why::Unknown, token: on.nodes[node].token }),
        };
        if spot == Spot::ImplItems {
            self.step(Step::Visibility(vis));
        } else {
            self.declare(on, node, space, kind, vis)?;
        }
        self.attributes(on, &attributes)?;
        self.signature(on, node)
    }

    // Blocks.

    /// The body of a block, whose own attributes are done.
    fn block(&mut self, on: &Input, node: usize) -> Walked {
        self.late_gate(on, node);
        let mut has_items = false;
        for child in children(on.nodes, node) {
            has_items = has_items || self.is_like_item(on, child)?;
        }
        let is_in_block = std::mem::replace(&mut self.is_in_block, true);
        if has_items {
            let open = on.nodes[node].token;
            // Before the bracket there can be a word.
            let open = if on.tokens.list[open as usize].kind == Kind::OpenBrace { open } else { on.brace_after(open) };
            let context = self.writer_of(on, open, on.tokens.partner(open));
            self.step(Step::OpenBlock(context, on.first_node + node as u32));
        }
        for child in children(on.nodes, node) {
            self.statement(on, child)?;
        }
        if has_items {
            self.step(Step::Close);
        }
        self.is_in_block = is_in_block;
        Ok(())
    }

    /// Whether a statement makes a module of its block: an item, or a call that can make some.
    fn is_like_item(&mut self, on: &Input, node: usize) -> Walked<bool> {
        let Node { kind, size, .. } = on.nodes[node];
        let is_like_item = kind.is_item() || kind == NodeKind::MacroCall && on.nodes[node].is_macro_statement();
        let is_statement = is_like_item || kind == NodeKind::LetStatement || on.nodes[node].has(SEMI);
        if size == 1 || !is_statement || on.kind(node + 1) != NodeKind::Attr && on.kind(node + 1) != NodeKind::Doc {
            return Ok(is_like_item);
        }
        let mut list = Vec::new();
        for child in children(on.nodes, node).filter(|&child| on.kind(child) == NodeKind::Attr) {
            let (gates, wrong) = (self.piece.gates.len(), self.piece.wrong.len());
            let stays = self.attribute(on, None, child, &mut list, true)?;
            self.piece.gates.truncate(gates);
            self.piece.wrong.truncate(wrong);
            if !stays {
                return Ok(false);
            }
        }
        Ok(is_like_item || list.iter().any(|attribute| !attribute.is_known))
    }

    fn statement(&mut self, on: &Input, node: usize) -> Walked {
        let Node { kind, .. } = on.nodes[node];
        match kind {
            NodeKind::Attr | NodeKind::Doc | NodeKind::Label | NodeKind::Empty => Ok(()),
            NodeKind::MacroCall if !on.nodes[node].is_macro_statement() => self.node(on, node, Role::MaybeExpr),
            _ if kind.is_item() || kind == NodeKind::MacroCall => self.item(on, node, Spot::Statements),
            NodeKind::LetStatement => {
                let Some(attributes) = self.settled(on, node, Spot::Statements)? else { return Ok(()) };
                let has_type = on.nodes[node].has(TYPED);
                let parts =
                    children(on.nodes, node).filter(|&child| !matches!(on.kind(child), NodeKind::Attr | NodeKind::Doc));
                for (at, part) in parts.enumerate() {
                    let role = match at {
                        0 => Role::Pattern,
                        1 if has_type => Role::Type,
                        _ => Role::Expr,
                    };
                    self.node(on, part, role)?;
                }
                self.attributes(on, &attributes)
            }
            _ if on.nodes[node].has(SEMI) && self.has_attributes(on, node) => {
                // Before a `;`, an attribute belongs to the statement.
                let Some(attributes) = self.settled(on, node, Spot::Statements)? else { return Ok(()) };
                self.attributes(on, &attributes)?;
                self.inside(on, node)
            }
            _ => self.node(on, node, Role::MaybeExpr),
        }
    }

    fn has_attributes(&self, on: &Input, node: usize) -> bool {
        on.nodes[node].size > 1
            && (matches!(on.kind(node + 1), NodeKind::Attr | NodeKind::Doc)
                || matches!(on.kind(node), NodeKind::Block | NodeKind::Match)
                    && children(on.nodes, node).any(|child| on.kind(child) == NodeKind::Attr))
    }

    // Everything else.

    /// A type, a pattern, an expression, or a part of one.
    fn node(&mut self, on: &Input, node: usize, role: Role) -> Walked {
        let kind = on.kind(node);
        let spot = match kind {
            NodeKind::Arm => Spot::Arm,
            NodeKind::FieldValue => Spot::FieldValue,
            NodeKind::FieldPat => Spot::FieldPattern,
            NodeKind::LifetimeParam | NodeKind::TypeParam | NodeKind::ConstParam => Spot::GenericParam,
            NodeKind::Param | NodeKind::SelfParam => Spot::Param,
            NodeKind::WhereLifetime | NodeKind::WhereType => Spot::Predicate,
            _ => role.spot(),
        };
        if self.has_attributes(on, node) {
            let Some(attributes) = self.settled(on, node, spot)? else { return Ok(()) };
            if kind == NodeKind::MacroCall {
                return self.bang(on, node, spot);
            }
            if kind == NodeKind::FieldPat {
                self.inside(on, node)?;
                return self.attributes(on, &attributes);
            }
            self.attributes(on, &attributes)?;
        } else if kind == NodeKind::MacroCall {
            return self.bang(on, node, spot);
        }
        self.inside(on, node)
    }

    /// The parts of a node, without its attributes.
    fn inside(&mut self, on: &Input, node: usize) -> Walked {
        let kind = on.kind(node);
        if kind == NodeKind::Block {
            return self.block(on, node);
        }
        let parts = || {
            children(on.nodes, node).filter(|&child| {
                !matches!(on.kind(child), NodeKind::Attr | NodeKind::Doc | NodeKind::Label | NodeKind::Group)
            })
        };
        if matches!(kind, NodeKind::Param) {
            // The type comes first.
            let all: Vec<usize> = parts().collect();
            let has_pattern = on.nodes[node].has(NAMED);
            for &part in all.iter().skip(usize::from(has_pattern)) {
                self.node(on, part, Role::Type)?;
            }
            return if has_pattern { self.node(on, all[0], Role::Pattern) } else { Ok(()) };
        }
        if kind == NodeKind::MethodCall && on.nodes[node].has(TURBOFISH) {
            // What stands in `::<…>` comes before the receiver.
            self.node(on, parts().nth(1).expect("the flag says that it is there"), Role::Type)?;
        }
        for (at, part) in parts().enumerate() {
            let role = match kind {
                NodeKind::MethodCall if on.kind(part) == NodeKind::Args => continue,
                NodeKind::ArrayType if at == 1 => Role::Expr,
                NodeKind::ConstArg | NodeKind::RangePat | NodeKind::Neg => Role::Expr,
                NodeKind::ConstParam if at == 1 => Role::Expr,
                NodeKind::IdentPat
                | NodeKind::RefPat
                | NodeKind::ParenPat
                | NodeKind::TuplePat
                | NodeKind::SlicePat
                | NodeKind::OrPat
                | NodeKind::StructPat
                | NodeKind::FieldPat
                | NodeKind::TupleStructPat => Role::Pattern,
                NodeKind::GuardPat | NodeKind::Arm | NodeKind::Let | NodeKind::For if at == 0 => Role::Pattern,
                NodeKind::Cast if at == 1 => Role::Type,
                NodeKind::Internal => match (bare(on.tokens.text(on.nodes[node].token)), at) {
                    ("offset_of" | "field_of" | "pattern_type", 0) => Role::Type,
                    ("offset_of" | "field_of", _) => continue,
                    ("deref" | "pattern_type", _) => Role::Pattern,
                    (_, 0) => Role::Expr,
                    _ => Role::Type,
                },
                NodeKind::Tuple | NodeKind::Array => Role::MaybeExpr,
                NodeKind::Call if at > 0 => Role::MaybeExpr,
                NodeKind::MethodCall => {
                    if at == 0 {
                        Role::Receiver
                    } else {
                        Role::MaybeExpr
                    }
                }
                kind if kind as u8 >= NodeKind::Literal as u8 => Role::Expr,
                _ => Role::Type,
            };
            self.node(on, part, role)?;
        }
        Ok(())
    }
}

impl Attr {
    fn is(&self, name: Name) -> bool {
        self.name.is_some_and(|own| own.name == name)
    }
}

impl File {
    pub fn input(&self) -> Input<'_> {
        Input {
            tokens: self.tokens.view_in(Texts::One(self.base, &self.text)),
            nodes: &self.tree.nodes,
            number: self.number,
            first_node: self.first_node,
        }
    }
}

impl Input<'_> {
    /// The attributes at the start of a file.
    fn attributes_of_file(&self) -> impl Iterator<Item = usize> {
        children(self.nodes, 0)
            .take_while(|&child| matches!(self.kind(child), NodeKind::Attr | NodeKind::Doc))
            .filter(|&child| self.kind(child) == NodeKind::Attr)
    }

    #[inline]
    pub(crate) fn kind(&self, node: usize) -> NodeKind {
        self.nodes[node].kind
    }

    /// The parts of an item without those that each kind of item can have, and without fields and variants.
    fn parts(&self, node: usize) -> impl Iterator<Item = usize> {
        use NodeKind::{Abi, Attr, Doc, Field, Generics, Restriction, Variant, Visibility, Where};
        children(self.nodes, node).filter(|&child| {
            let kind = self.kind(child);
            !matches!(kind, Attr | Doc | Visibility | Restriction | Abi | Generics | Where | Field | Variant)
        })
    }

    pub(crate) fn context(&self, token: u32) -> Context {
        self.tokens.marks.get(token as usize).map_or(Context::ROOT, |mark| mark.context())
    }

    fn writers_of_path(&self, path: usize) -> [Context; 2] {
        let node = self.nodes[path];
        [node.token - u32::from(node.has(GLOBAL)), self.last_of_path(path)].map(|token| self.tokens.writer(token))
    }

    /// The last name of a path without arguments.
    fn last_of_path(&self, path: usize) -> u32 {
        let node = self.nodes[path];
        if node.has(SEGMENTS) {
            children(self.nodes, path).last().map_or(node.token, |last| self.nodes[last].token)
        } else {
            node.token + 2 * (u32::from(node.count) - 1)
        }
    }

    /// The first `{` from a token on.
    fn brace_after(&self, token: u32) -> u32 {
        (token..).find(|&at| self.tokens.list[at as usize].kind == Kind::OpenBrace).expect("a block has brackets")
    }
}

impl Node {
    /// Whether this macro call makes statements, and not the value of a block.
    fn is_macro_statement(&self) -> bool {
        self.has(MACRO_STATEMENT) || self.has(SEMI)
    }
}

/// Who wrote something with these ends. A person is the last guess.
///
/// After `Span::to` in `rustc_span/src/lib.rs` at 6f5af70d5 (MIT or Apache-2.0). It has a table of what stands for a `$x`,
/// and may prefer who wrote that. When this is possible, [`Piece::mixed`] says so.
pub(crate) fn both([first, last]: [Context; 2]) -> Context {
    if first == Context::ROOT { last } else { first }
}

#[cfg(test)]
mod tests {
    use std::path::Path;

    use super::*;
    use crate::files::{Files, Memory};

    const ATTRIBUTES: &str = "allow cfg cfg_attr crate_name crate_type doc inline macro_export macro_use no_core no_std \
                              non_exhaustive path proc_macro proc_macro_derive prelude_import";

    /// What a crate declares, in a few words. `yes` holds, and nothing else does. `marks` are the attributes that are known
    /// to be marks for others, by the tokens of the first file.
    fn steps(edition: Edition, files: &[(&str, &str)], marks: &[u32]) -> Vec<String> {
        let mut words = Words::default();
        let mut config = Config::new([1, 90, 0]);
        config.set("yes", None);
        let attributes = ATTRIBUTES.split(' ').map(|name| words.add(name)).collect();
        let rules = Rules {
            config,
            is_test: false,
            aborts_tests: false,
            attributes,
            builtins: HashMap::new(),
            edition,
            crate_name: String::new(),
            remaps: Vec::new(),
        };
        let made = files.iter().map(|(path, text)| (path.into(), text.to_string())).collect();
        let mut all = Files::new(edition, Box::new(Memory(made)));
        let root = Path::new(files[0].0);
        let file = all.open(root).expect("the first file is right");
        let marks = marks.iter().map(|&token| (0, token)).collect();
        let directory = Arc::new(Directory::of_root(root));
        let mut walk = Walk::new(&rules, &mut words, &mut all, &marks, directory);
        walk.krate(&file, [Context(1), Context(2)]).expect("nothing is unknown");
        let piece = walk.finish();
        show(&piece, &words)
    }

    fn show(piece: &Piece, words: &Words) -> Vec<String> {
        let path = |path: &[Ident]| path.iter().map(|part| words.text(part.name)).collect::<Vec<_>>().join("::");
        let call = |call: u32| {
            let Call { what, spot, path: name, .. } = &piece.calls[call as usize];
            let name = path(piece.list(name));
            match what {
                Called::Bang { .. } => format!("{name}! {spot:?}"),
                Called::Derive { .. } => format!("derive {name}"),
                Called::Attribute { derives, .. } => {
                    let derives = &piece.paths[derives.start as usize..derives.end as usize];
                    let derives: Vec<_> = derives.iter().map(|derive| path(piece.list(derive))).collect();
                    format!("#[{name}] {spot:?} {}", derives.join(" ")).trim_end().to_owned()
                }
            }
        };
        let vis = |vis: &Seen| match vis {
            Seen::Public => "pub ".to_owned(),
            Seen::Inherited => String::new(),
            Seen::In(within) => format!("pub({}) ", path(piece.list(within))),
        };
        let steps = piece.steps.iter().map(|step| match step {
            Step::ItemCall(number) | Step::Call(number, _) => call(*number),
            Step::AttributeCall(number) => format!("in attribute {}", call(*number)),
            Step::Visibility(seen) => format!("{}…", vis(seen)),
            Step::Declare { name, def, vis: seen, .. } => {
                format!("{}{:?} {}", vis(seen), def.kind, words.text(name.name))
            }
            Step::Structure { name, def, vis: seen, constructor, .. } => {
                let fields = constructor.as_ref().map(|(_, fields)| {
                    let fields = &piece.fields[fields.start as usize..fields.end as usize];
                    format!(" ({})", fields.iter().map(|field| format!("{}…", vis(field))).collect::<String>())
                });
                format!("{}{:?} {}{}", vis(seen), def.kind, words.text(name.name), fields.unwrap_or_default())
            }
            Step::OpenModule { name, vis: seen, .. } => format!("{}{} {{", vis(seen), words.text(name.name)),
            Step::OpenBlock(..) => "{".to_owned(),
            Step::Close => "}".to_owned(),
            Step::CloseAndKeep => "} keep".to_owned(),
            Step::Use(tree, seen) => format!("{}use {}", vis(seen), path(&piece.uses[*tree as usize].path)),
            Step::UsePrelude(tree) => format!("prelude {}", path(&piece.uses[*tree as usize].path)),
            Step::ExternCrate { name, .. } => format!("extern crate {}", words.text(name.name)),
            Step::MacroRules { name, is_exported, .. } => {
                format!("macro_rules {}{}", words.text(name.name), if *is_exported { " exported" } else { "" })
            }
            Step::MacroItem { name, .. } => format!("macro {}", words.text(name.name)),
            Step::ProceduralMacro { name, .. } => format!("procedural macro {}", words.text(name.name)),
            Step::Attribute(name) => format!("#{}", words.text(name.name)),
        });
        let wrong = piece.wrong.iter().map(|wrong| match wrong {
            Wrong::File(trouble) => format!("wrong {trouble:?}"),
            wrong => format!("wrong {wrong:?}").split('(').next().expect("there is a first part").to_owned(),
        });
        steps.chain(wrong).collect()
    }

    /// The same without the standard library.
    fn of(text: &str) -> Vec<String> {
        let text = format!("#![no_core]\n{text}");
        let mut steps = steps(Edition::E2021, &[("a.rs", &text)], &[]);
        assert_eq!(steps.remove(steps.iter().position(|step| step == "#no_core").unwrap()), "#no_core");
        steps
    }

    #[test]
    fn attributes_come_in_the_order_of_rustc() {
        for (text, expected) in [
            // What is a macro takes the whole item, with the derives behind it.
            ("#[a] struct S;", &["#[a] Items"][..]),
            ("#[inline] #[a] #[inline] fn f() {}", &["#[a] Items"]),
            ("#[derive(A, b::B)] #[c] struct S;", &["#[derive] Items"]),
            ("#[c] #[derive(A, b::B)] #[inline] #[derive(C)] struct S;", &["#[c] Items A b::B C"]),
            ("#[c] #[derive(A, 1)] struct S;", &["#[c] Items A"]),
            // `cfg` comes before all others, wherever it stands.
            ("#[a] #[cfg(no)] struct S;", &[]),
            ("#[a] #[cfg(yes)] struct S;", &["#[a] Items"]),
            ("#[cfg(yes)] #[inline] fn f() {}", &["Function f", "#inline"]),
            // What `cfg_attr` adds stands in its place.
            ("#[cfg_attr(yes, a(1), derive(B))] #[derive(C)] struct S;", &["#[a] Items B C"]),
            ("#[cfg_attr(no, a)] #[b] struct S;", &["#[b] Items"]),
            ("#[cfg_attr(yes, cfg_attr(yes, inline), a)] fn f() {}", &["#[a] Items"]),
            ("#[cfg_attr(yes, cfg(no))] #[a] struct S;", &[]),
            // Attributes inside of the item come last.
            ("fn f() { #![a] }", &["#[a] Items"]),
            ("#[a] fn f() { #![cfg(no)] }", &[]),
            ("mod m { #![a::b] }", &["#[a::b] Items"]),
            // A wrong condition is an error, and the item stays, unless a part that is right decides otherwise.
            ("#[cfg] struct S;", &["Struct S ()", "wrong Cfg"]),
            ("#[cfg(any(a::b, no))] struct S;", &["wrong Cfg"]),
            ("#[unsafe(cfg(no))] struct S;", &["wrong Cfg"]),
            ("#[unsafe(cfg_attr(yes, a))] struct S;", &["#[a] Items", "wrong Cfg"]),
            ("#[cfg_attr[yes, a]] struct S;", &["#[a] Items", "wrong Cfg"]),
            (
                "#![cfg_attr(yes, crate_type = \"lib\")] #![crate_name = \"a\"]",
                &["#crate_type", "#crate_name", "wrong Attribute"],
            ),
            ("#[path = a!()] mod m {}", &["m {", "#path", "in attribute a! Expr", "}", "wrong Attribute"]),
        ] {
            assert_eq!(of(text), expected, "{text}");
        }
    }

    #[test]
    fn marks_for_other_macros_stay() {
        let text = "#![no_core] #[a] #[b] struct S { #[a] x: u8 }";
        // By their tokens: `a` of the struct is 7, `b` is 11, and `a` of the field is 18.
        let expected = |marks: &[u32]| steps(Edition::E2021, &[("a.rs", text)], marks);
        assert_eq!(expected(&[]), ["#[a] Items", "#no_core"]);
        assert_eq!(expected(&[7]), ["#[b] Items", "#no_core"]);
        assert_eq!(expected(&[7, 11]), ["Struct S", "#[a] Field", "#no_core"]);
        assert_eq!(expected(&[7, 11, 18]), ["Struct S", "…", "#no_core"]);
    }

    #[test]
    fn parts_come_in_the_order_of_rustc() {
        for (text, expected) in [
            (
                "pub(crate) fn f<T: A<b!()>>(x: c!(), d!(): e!()) -> f!() where g!(): X { h!() }",
                &[
                    "pub(crate) Function f",
                    "b! Type",
                    "g! Type",
                    "c! Type",
                    "e! Type",
                    "d! Pattern",
                    "f! Type",
                    "h! MaybeExpr",
                ][..],
            ),
            (
                "pub struct S(pub u8, #[cfg(no)] u8, pub(self) a!());",
                &["pub Struct S (pub …pub(self) …)", "pub …", "pub(self) …", "a! Type"],
            ),
            ("enum E { A, #[a] B, C(u8) = 1 }", &["E {", "Variant A ()", "#[a] Variant", "Variant C ()", "…", "}"]),
            (
                "trait T { fn f(); a!(); } impl T for a!() { b!(); fn g() {} }",
                &["T {", "MemberFunction f", "a! TraitItems", "}", "…", "a! Type", "b! ImplItems", "…"],
            ),
            (
                "fn f() { let x: a!() = b!(); c!(); d!(d!()).e::<f!()>(g!()); #[h] i(2) }",
                &[
                    "Function f",
                    "{",
                    "a! Type",
                    "b! Expr",
                    "c! Statements",
                    "f! Type",
                    "d! Receiver",
                    "g! MaybeExpr",
                    "#[h] MaybeExpr",
                    "}",
                ],
            ),
            (
                "fn f() { a!() } fn g() { struct S; } fn h() { #[cfg(no)] struct S; }",
                &["Function f", "a! MaybeExpr", "Function g", "{", "Struct S ()", "}", "Function h"],
            ),
            (
                "#[macro_export] macro_rules! a { () => {} } #[macro_use] mod m { #[doc = b!()] mod n {} }",
                &[
                    "#macro_export",
                    "macro_rules a exported",
                    "m {",
                    "n {",
                    "#doc",
                    "in attribute b! Expr",
                    "}",
                    "#macro_use",
                    "} keep",
                ],
            ),
        ] {
            assert_eq!(of(text), expected, "{text}");
        }
    }

    #[test]
    fn modules_are_found_where_rustc_looks() {
        let files = [
            ("src/lib.rs", "#![no_core] mod a; mod b { mod c; #[path = \"x.rs\"] mod d; } #[cfg(no)] mod gone;"),
            ("src/a.rs", "#![cfg_attr(yes, macro_use)] mod e; #[path = \"y.rs\"] mod f;"),
            ("src/a/e/mod.rs", "mod g;"),
            ("src/a/e/g.rs", "pub struct G;"),
            ("src/y.rs", "struct F; mod h;"),
            ("src/h.rs", "#![cfg(no)]"),
            ("src/b/c.rs", "struct C;"),
            ("src/b/x.rs", "struct D; mod missing;"),
        ];
        let expected = [
            "a {",
            "e {",
            "g {",
            "pub Struct G ()",
            "}",
            "}",
            "f {",
            "Struct F ()",
            "#path",
            "}",
            "#macro_use",
            "} keep",
            "b {",
            "c {",
            "Struct C ()",
            "}",
            "d {",
            "Struct D ()",
            "missing {",
            "}",
            "#path",
            "}",
            "}",
            "#no_core",
            "wrong Missing(\"src/b/missing.rs\", \"src/b/missing/mod.rs\")",
        ];
        assert_eq!(steps(Edition::E2021, &files, &[]), expected);
        let files = [("a.rs", "#![no_core] fn f() { mod b; #[path = \"c.rs\"] mod c; }"), ("c.rs", "mod a;")];
        let expected =
            ["Function f", "{", "b {", "}", "c {", "a {", "}", "#path", "}", "}", "#no_core", "wrong InBlock"];
        let mut found = steps(Edition::E2021, &files, &[]);
        assert_eq!(found.pop().unwrap(), "wrong Circle(\"a.rs\")");
        assert_eq!(found, expected);
    }

    #[test]
    fn the_library_depends_on_edition_and_attributes() {
        for (edition, text, expected) in [
            (Edition::E2015, "", &["extern crate std", "prelude {{root}}::std::prelude::rust_2015"][..]),
            (Edition::E2018, "", &["extern crate std", "prelude std::prelude::rust_2018"]),
            (
                Edition::E2024,
                "#![cfg_attr(yes, no_std)]",
                &["extern crate core", "prelude core::prelude::rust_2024", "#no_std"],
            ),
            // Nothing is left of the crate, but what the compiler adds.
            (
                Edition::E2021,
                "#![no_std] #![cfg(no)] #![no_core] struct S;",
                &["extern crate core", "prelude core::prelude::rust_2021", "#no_std"],
            ),
        ] {
            assert_eq!(steps(edition, &[("a.rs", text)], &[]), expected, "{text}");
        }
    }
}
