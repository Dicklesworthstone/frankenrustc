//! An expanded crate as one tree: without what a condition took away, and with what each call made in its place.
//!
//! This is what later stages read (plan §11.10). Every node has a number in the crate, and [`Expanded`] knows what the names
//! and lifetimes at these numbers mean. Nothing is copied: a place is a node in its text, together with the piece that
//! says what became of it.

use super::bodies::{Item, Meanings};
use super::{Crate, MADE, Made, NOWHERE, Others, Part, Tokens};
use crate::files::Files;
use crate::hygiene::{Expansion, Hygiene};
use crate::lex::Edition;
use crate::literal;
use crate::macros::{Output, bare};
use crate::names::{Def, DefKind, Lifetime, Name, Resolved, Words};
use crate::piece::{Fate, Grown, Hint, Input};
use crate::token::{Texts, View};
use crate::tree::{ASYNC, CONST, GEN, GLOBAL, NodeKind, OF_TRAIT, SEGMENTS, SEMI, TRY, children};

/// What is left of a [`Crate`] once all its names are known.
pub struct Expanded {
    files: Files,
    output: Output,
    made: Vec<Made>,
    parts: Vec<Part>,
    by_call: Vec<u32>,
    hygiene: Hygiene,
    words: Words,
    pub meanings: Meanings,
    /// For each node, where [`Meanings::paths`] says what it means, and where its first lifetime is.
    paths: ByNode,
    lifetimes: ByNode,
}

/// Places in a list by the number of a node, and [`NOWHERE`] for the others.
#[derive(Default)]
struct ByNode(Vec<u32>);

impl ByNode {
    /// With `is_first`, the first place counts if there are several, and else the last one.
    fn new(nodes: impl Iterator<Item = u32> + Clone, is_first: bool) -> ByNode {
        let mut places = vec![NOWHERE; nodes.clone().max().map_or(0, |last| last as usize + 1)];
        for (node, at) in nodes.zip(0..) {
            let place = &mut places[node as usize];
            if !is_first || *place == NOWHERE {
                *place = at;
            }
        }
        ByNode(places)
    }

    fn get(&self, node: u32) -> Option<usize> {
        self.0.get(node as usize).filter(|&&at| at != NOWHERE).map(|&at| at as usize)
    }
}

impl<W: Others> Crate<'_, W> {
    /// Keeps what later stages need. `meanings` are those of [`Crate::bodies`].
    pub fn finish(self, meanings: Meanings) -> (Expanded, W) {
        let Crate { mut names, files, output, made, parts, .. } = self;
        let all = Expanded {
            by_call: by_call(&parts),
            paths: ByNode::new(meanings.paths.iter().map(|&(node, _)| node), false),
            lifetimes: ByNode::new(meanings.lifetimes.iter().map(|&(node, _)| node), true),
            hygiene: names.contexts.hygiene,
            words: std::mem::take(names.world.words()),
            files,
            output,
            made,
            parts,
            meanings,
        };
        (all, names.world)
    }
}

impl Expanded {
    pub fn whole(&self) -> Whole<'_> {
        Whole { files: &self.files, output: &self.output, made: &self.made, parts: &self.parts, by_call: &self.by_call }
    }

    /// What a name, a path or a parameter means. For `self`, that is its type.
    pub fn meaning(&self, node: u32) -> Option<Resolved> {
        self.paths.get(node).map(|at| self.meanings.paths[at].1)
    }

    /// The name of `u8` or another type of the language.
    pub fn primitive(&self, def: Def) -> Option<&str> {
        (def.kind == DefKind::Primitive).then(|| self.words.text(Name(def.number)))
    }

    /// What the lifetimes at a node stand for. Only a path can leave out more than one.
    pub fn lifetimes(&self, node: u32) -> impl Iterator<Item = Lifetime> + '_ {
        let first = self.lifetimes.get(node).unwrap_or(self.meanings.lifetimes.len());
        self.meanings.lifetimes[first..].iter().take_while(move |&&(at, _)| at == node).map(|&(_, lifetime)| lifetime)
    }

    /// The edition of who wrote a node.
    pub fn edition(&self, at: &At<'_>) -> Edition {
        self.hygiene.edition(at.on.context(at.on.nodes[at.node].token))
    }

    /// What attributes of the compiler say about an item.
    pub fn hints<'a>(&self, at: &At<'a>) -> impl Iterator<Item = &'a Hint> + use<'a> {
        let (hints, node) = (&at.part.piece.hints, at.number());
        let first = hints.partition_point(|&(other, _)| other < node);
        hints[first..].iter().take_while(move |&&(other, _)| other == node).map(|(_, hint)| hint)
    }
}

/// The part that each call made.
pub(super) fn by_call(parts: &[Part]) -> Vec<u32> {
    let calls = parts.iter().map(|part| part.expansion.0 as usize + 1).max().unwrap_or(0);
    let mut by_call = vec![u32::MAX; calls];
    for (part, at) in parts.iter().zip(0..) {
        by_call[part.expansion.0 as usize] = at;
    }
    by_call
}

/// The texts and pieces of a crate.
#[derive(Clone, Copy)]
pub struct Whole<'a> {
    pub(super) files: &'a Files,
    pub(super) output: &'a Output,
    pub(super) made: &'a [Made],
    pub(super) parts: &'a [Part],
    pub(super) by_call: &'a [u32],
}

/// A node, and the part that says what became of it and of what is in it.
#[derive(Clone, Copy)]
pub struct At<'a> {
    pub(super) on: Input<'a>,
    pub(super) node: usize,
    pub(super) part: &'a Part,
}

impl<'a> At<'a> {
    pub fn kind(&self) -> NodeKind {
        self.on.kind(self.node)
    }

    pub fn has(&self, flag: u16) -> bool {
        self.on.nodes[self.node].has(flag)
    }

    /// Its number in the crate.
    pub fn number(&self) -> u32 {
        number(&self.on, self.node)
    }

    /// The token that says most about it, without an `r#` before a name.
    pub fn text(&self) -> &'a str {
        bare(self.on.tokens.text(self.token().1))
    }

    /// What a string says.
    pub fn string(&self) -> Option<String> {
        literal::string(self.on.tokens, self.token().1).map(Into::into)
    }

    /// Whether it is a path of one name and nothing else.
    pub fn is_name(&self) -> bool {
        is_name(&self.on, self.node)
    }

    pub fn token(&self) -> (View<'a>, u32) {
        (self.on.tokens, self.on.nodes[self.node].token)
    }

    /// How many names a path has, with those of the trait in `<a as b>::c`.
    pub fn names(&self) -> u32 {
        let count = |path| count(&self.on, path) as u32;
        if self.kind() == NodeKind::QPath {
            parts(&self.on, self.node).skip(1).map(count).sum()
        } else {
            count(self.node)
        }
    }

    /// A name of a path, by its place from the end, and its arguments.
    pub fn name(&self, place: u32) -> Option<(&'a str, Option<At<'a>>)> {
        let (token, arguments) = name_of(&self.on, self.node, place as usize)?;
        Some((bare(self.on.tokens.text(token)), arguments.map(|node| At { node, ..*self })))
    }
}

impl<'a> Whole<'a> {
    pub(super) fn input(&self, text: u32) -> Input<'a> {
        if text & MADE == 0 {
            return self.files.list[text as usize].input();
        }
        let Made { tokens, tree, first_node, .. } = &self.made[(text & !MADE) as usize];
        let tokens = match tokens {
            Tokens::File(file) => self.files.list[*file as usize].input().tokens,
            Tokens::Made(range) => self.output.view(range.clone(), Texts::All(&self.files.texts)),
        };
        Input { tokens, nodes: &tree.nodes, number: text, first_node: *first_node }
    }

    /// What a call of a part made. There is nothing for the derives of the compiler, whose impls are not written yet.
    pub(super) fn made_by(&self, part: &Part, call: u32) -> Option<&'a Part> {
        let made = *self.by_call.get((part.first_call + call) as usize)?;
        self.parts.get(made as usize)
    }

    /// Where an item stands.
    pub fn item(&self, item: &Item) -> At<'a> {
        At { on: self.input(item.text), node: item.node as usize, part: &self.parts[item.part as usize] }
    }

    /// Goes to a node if it is there, and else to what stands in its place.
    pub fn settle(&self, at: At<'a>, inside: &mut dyn FnMut(At<'a>)) {
        let fate = if may_differ(&at.on, at.node) { at.part.piece.fate(at.number()) } else { None };
        match fate {
            None | Some(Fate::Open) => inside(at),
            Some(Fate::Gone) => {}
            Some(Fate::Call(call)) => self.settle_call(at.part, call, inside),
        }
    }

    fn settle_call(&self, part: &Part, call: u32, inside: &mut dyn FnMut(At<'a>)) {
        let Some(part) = self.made_by(part, call) else { return };
        for grown in &part.piece.grown {
            match *grown {
                Grown::Nodes { text, ref nodes } => {
                    let on = self.input(text);
                    let mut node = nodes.start;
                    while node < nodes.end {
                        self.settle(At { on, node, part }, inside);
                        node += on.nodes[node].size as usize;
                    }
                }
                Grown::Call(call) => self.settle_call(part, call, inside),
                _ => {}
            }
        }
    }

    /// Goes to all that stands in a node, but not to attributes, documentation, labels and who can see it.
    pub fn each(&self, at: &At<'a>, inside: &mut dyn FnMut(At<'a>)) {
        let counts = |&part: &usize| !matches!(at.on.kind(part), NodeKind::Visibility | NodeKind::Restriction);
        for node in parts(&at.on, at.node).filter(counts) {
            self.settle(At { node, ..*at }, inside);
        }
    }

    /// The first thing that is written in a node, which can be a call.
    pub fn first(&self, at: &At<'a>) -> Option<At<'a>> {
        self.written(at).next()
    }

    /// All that is written in a node, also calls and what a condition took away.
    pub fn written(&self, at: &At<'a>) -> impl Iterator<Item = At<'a>> + use<'a> {
        let at = *at;
        parts(&at.on, at.node).map(move |node| At { node, ..at })
    }

    /// The same as [`Whole::each`] as a list.
    pub fn list(&self, at: &At<'a>) -> Vec<At<'a>> {
        let mut found = Vec::new();
        self.each(at, &mut |at| found.push(at));
        found
    }

    /// Adds what stands in the place of a node to the list, and whether a `;` ends it.
    pub(super) fn add_all(&self, at: At<'a>, found: &mut Vec<(At<'a>, bool)>) {
        let has_end = at.has(SEMI);
        let fate = if may_differ(&at.on, at.node) { at.part.piece.fate(at.number()) } else { None };
        match fate {
            None | Some(Fate::Open) => found.push((at, has_end)),
            Some(Fate::Gone) => {}
            Some(Fate::Call(call)) => {
                let before = found.len();
                let part = self.made_by(at.part, call);
                for grown in part.iter().flat_map(|part| &part.piece.grown) {
                    let (Some(part), Grown::Nodes { text, nodes }) = (part, grown) else { continue };
                    let on = self.input(*text);
                    let mut next = nodes.start;
                    while next < nodes.end {
                        self.add_all(At { on, node: next, part }, found);
                        next += on.nodes[next].size as usize;
                    }
                }
                if has_end {
                    // It ends the last of these. If there is none, or it has an end, this is a statement of its own.
                    match found[before..].last_mut() {
                        Some((_, has_end @ false)) => *has_end = true,
                        _ => found.push((at, true)),
                    }
                }
            }
        }
    }

    /// The one node that stands in the place of others, and whether there is a `;` behind it.
    pub(super) fn one(&self, nodes: impl Iterator<Item = At<'a>>) -> Option<(At<'a>, bool)> {
        let mut found = Vec::new();
        nodes.for_each(|at| self.add_all(at, &mut found));
        if let [one] = found[..] { Some(one) } else { None }
    }

    /// The name that a value is, perhaps in a block. `None` if it is more than that.
    pub fn only_name(&self, at: At<'a>) -> Option<At<'a>> {
        let (at, _) = self.one([at].into_iter())?;
        let is_block = at.kind() == NodeKind::Block
            && !at.has(CONST | ASYNC | GEN | TRY)
            && children(at.on.nodes, at.node).all(|child| at.on.kind(child) != NodeKind::Label);
        let (name, has_end) =
            if is_block { self.one(parts(&at.on, at.node).map(|node| At { node, ..at }))? } else { (at, false) };
        (!has_end && is_name(&name.on, name.node)).then_some(name)
    }
}

/// Whether a path is one name and nothing else.
pub(super) fn is_name(on: &Input, node: usize) -> bool {
    let path = on.nodes[node];
    path.kind == NodeKind::Path
        && path.count == 1
        && !path.has(GLOBAL | SEGMENTS)
        && (path.size == 1 || parts(on, node).next().is_none())
}

/// Whether the piece may know more about a node than what is written: it is a call, or has attributes. These can also stand
/// at the start of its content, or of its file.
pub(super) fn may_differ(on: &Input, node: usize) -> bool {
    let kind = on.kind(node);
    kind == NodeKind::MacroCall
        || kind == NodeKind::Mod
        || on.nodes[node].size > 1
            && (matches!(on.kind(node + 1), NodeKind::Attr | NodeKind::Doc)
                || matches!(kind, NodeKind::Fn | NodeKind::Block | NodeKind::Match)
                || matches!(kind, NodeKind::Impl | NodeKind::Trait | NodeKind::ForeignMod))
}

pub(super) fn number(on: &Input, node: usize) -> u32 {
    on.first_node + node as u32
}

/// The parts of a node without its attributes and its label.
pub(super) fn parts<'t>(on: &Input<'t>, node: usize) -> impl Iterator<Item = usize> + use<'t> {
    let nodes = on.nodes;
    children(nodes, node)
        .filter(|&child| !matches!(nodes[child].kind, NodeKind::Attr | NodeKind::Doc | NodeKind::Label))
}

fn count(on: &Input, path: usize) -> usize {
    if on.nodes[path].has(SEGMENTS) {
        children(on.nodes, path).filter(|&child| on.kind(child) == NodeKind::Segment).count()
    } else {
        on.nodes[path].count as usize
    }
}

/// The token and the arguments of a name in a path, which is given by its place from the end.
pub(super) fn name_of(on: &Input, node: usize, place: usize) -> Option<(u32, Option<usize>)> {
    let (path, place) = if on.kind(node) == NodeKind::QPath {
        // In `<a as b>::c`, `b` stands before `c`.
        let paths: Vec<usize> = parts(on, node).skip(1).collect();
        let last = *paths.last()?;
        match place.checked_sub(count(on, last)) {
            Some(place) if on.nodes[node].has(OF_TRAIT) => (paths[0], place),
            Some(_) => return None,
            None => (last, place),
        }
    } else {
        (node, place)
    };
    let at = count(on, path).checked_sub(place + 1)?;
    if on.nodes[path].has(SEGMENTS) {
        let segment = children(on.nodes, path).filter(|&child| on.kind(child) == NodeKind::Segment).nth(at)?;
        Some((on.nodes[segment].token, parts(on, segment).next()))
    } else {
        // Only the last name can have arguments then.
        let arguments = if place == 0 { parts(on, path).next() } else { None };
        Some((on.nodes[path].token + 2 * at as u32, arguments))
    }
}

/// The crate starts in these parts, which nobody called. The harness of a test build comes last.
pub(super) fn roots(parts: &[Part]) -> impl Iterator<Item = &Part> {
    parts.iter().filter(|part| part.expansion == Expansion::ROOT)
}
