//! What many calls made, read by several workers at once (plan §9.4).
//!
//! To look calls up and to apply their rules is a small part of the work, and both need tables that grow with every call. So
//! one thread does that, in the order of the calls. Then workers parse what came out, each text gets its numbers in order,
//! and workers walk over the trees. At the end, the pieces are taken in, again in order. The rounds and the parts of the
//! work do not depend on the workers, so nothing that gets a number does either.

use std::collections::HashSet;
use std::ops::Range;
use std::sync::Arc;

use super::{Crate, Expansion, Held, Left, MADE, Made, Others, Tokens, input};
use crate::crew::{Crew, each, gather};
use crate::files::{Directory, File, Files, Modules, Trouble};
use crate::macros::Output;
use crate::names::{Name, Words};
use crate::parse::{self, Parsed, Slot, Tree};
use crate::piece::{Call, Input, Piece, Rules, Spot, Walk};
use crate::token::{Kind, Texts, Word};
use crate::tree::{NodeKind, SEMI};

/// What a call made, before anybody has read it.
pub(super) struct Raw {
    pub by: Expansion,
    pub call: Call,
    /// Where it is in [`Crate::output`].
    pub tokens: Range<usize>,
    pub slot: Slot,
    pub writer: Writer,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Writer {
    Macro,
    /// The compiler itself may use everything that is unstable.
    Compiler,
    /// `#[derive(Hash)]`. rustc makes its statements without a `;`, which nobody can write.
    Hash,
}

/// Attributes of the compiler that may let a `macro_rules!` out of what they stand at, or that stand for others.
const LOUD: [&str; 2] = ["macro_use", "cfg_attr"];

/// So many tokens are worth a part of their own. That is about a tenth of a millisecond.
const ENOUGH: usize = if cfg!(test) { 8 } else { 2048 };

/// For a walk that several do at once. Files are opened by one thread alone, and then it does the walk again.
#[derive(Default)]
pub(super) struct Closed {
    was_asked: bool,
}

impl Modules for Closed {
    fn module(
        &mut self,
        _: u32,
        _: &str,
        _: Option<&str>,
        _: &Directory,
    ) -> Result<(Arc<File>, Arc<Directory>), Trouble> {
        self.was_asked = true;
        Err(Trouble::InBlock)
    }
}

/// All that walks need and that does not change while they run.
#[derive(Clone, Copy)]
pub(super) struct Ground<'g> {
    pub rules: &'g Rules,
    pub made: &'g [Made],
    pub output: &'g Output,
    pub files: &'g Files,
    pub marks: &'g HashSet<(u32, u32)>,
}

impl Ground<'_> {
    pub fn hold(&self, text: u32) -> Held {
        let file = match text & MADE {
            0 => Some(text),
            _ => match self.made[(text & !MADE) as usize].tokens {
                Tokens::File(file) => Some(file),
                Tokens::Made(_) => None,
            },
        };
        Held { file: file.map(|file| self.files.list[file as usize].clone()), texts: self.files.texts.clone() }
    }

    /// Walks over a part of a text that takes the place of `site`. Returns nothing if that needs a file, whatever else there
    /// was.
    pub fn walk(
        &self,
        words: &mut Words,
        text: u32,
        site: &Call,
        in_attribute: bool,
        walk: impl FnOnce(&mut Walk, &Input) -> Parsed<()>,
    ) -> Parsed<Option<Piece>> {
        let held = self.hold(text);
        let on = input(self.made, self.output, &held, text);
        let mut files = Closed::default();
        let walker = Walk::new(self.rules, words, &mut files, self.marks, site.directory.clone());
        let mut walker = walker.at(site, in_attribute);
        let walked = walk(&mut walker, &on);
        let piece = walker.finish();
        if files.was_asked { Ok(None) } else { walked.map(|()| Some(piece)) }
    }
}

/// Cuts a list into parts with enough in each.
pub(super) fn cut(sizes: impl ExactSizeIterator<Item = usize>) -> Vec<Range<usize>> {
    let (count, mut parts, mut start, mut sum) = (sizes.len(), Vec::new(), 0, 0);
    for (size, next) in sizes.zip(1..) {
        sum += size;
        if sum >= ENOUGH || next == count {
            parts.push(start..next);
            (start, sum) = (next, 0);
        }
    }
    parts
}

pub(super) fn read_made(walk: &mut Walk, on: &Input, slot: Slot, spot: Spot) -> Parsed {
    match (slot, spot) {
        (Slot::Items, Spot::Statements) => walk.items_in_block(on),
        _ => walk.made(on, spot),
    }
}

impl<W: Others> Crate<'_, W> {
    /// Whether no `macro_rules!` can come out of this text for what stands behind the call. It is enough to look at what is in
    /// no brackets. A call could make one there, and so could a module with an attribute. That can also be the first thing in
    /// the module, or in its file.
    pub(super) fn is_quiet(&mut self, raw: &Raw) -> bool {
        if !matches!(raw.slot, Slot::Items | Slot::Statements) {
            return true;
        }
        let Crate { names, output, files, rules, .. } = self;
        let on = output.view(raw.tokens.clone(), Texts::All(&files.texts));
        let kind = |at: u32| on.list.get(at as usize).map_or(Kind::Eof, |token| token.kind);
        let mut at = 0;
        while let Some(token) = on.list.get(at as usize) {
            match token.kind {
                Kind::Bang => return false,
                Kind::Pound => {
                    let bracket = at + 1 + u32::from(kind(at + 1) == Kind::Bang);
                    let name = bracket + 1;
                    let is_path = [bracket, name].map(kind) == [Kind::OpenBracket, Kind::Ident];
                    if !is_path || kind(name + 1) == Kind::PathSep || LOUD.contains(&on.text(name)) {
                        return false;
                    }
                    if !rules.attributes.contains(&names.world.words().add(on.text(name))) {
                        return false;
                    }
                    at = on.partner(bracket);
                }
                Kind::Ident if token.is(Word::Mod) && kind(at + 2) != Kind::OpenBrace => return false,
                // What stands for a `$x` is in brackets that nobody sees.
                open if token.is_open() && open != Kind::OpenGroup => {
                    let mut first = at + 1;
                    while matches!(kind(first), Kind::InnerLineDoc | Kind::InnerBlockDoc) {
                        first += 1;
                    }
                    if [first, first + 1].map(kind) == [Kind::Pound, Kind::Bang] {
                        return false;
                    }
                    at = on.partner(at);
                }
                _ => {}
            }
            at += 1;
        }
        true
    }

    pub(super) fn ground(&self) -> Ground<'_> {
        Ground { rules: self.rules, made: &self.made, output: &self.output, files: &self.files, marks: &self.marks }
    }

    /// Parses what some calls made, and walks over it. The pieces are in the order of the calls. `heard` gets the number of
    /// each text.
    pub(super) fn read_raw(
        &mut self,
        all: &[Raw],
        crew: &dyn Crew,
        mut heard: impl FnMut(&mut Self, u32),
    ) -> Result<Vec<Piece>, Left> {
        let parts = cut(all.iter().map(|raw| raw.tokens.len()));
        let (output, texts) = (&self.output, &self.files.texts);
        let trees: Vec<Vec<Parsed<Tree>>> = each(crew, parts.len(), |at| {
            let parse = |raw: &Raw| parse::made(output.view(raw.tokens.clone(), Texts::All(texts)), raw.slot);
            all[parts[at].clone()].iter().map(parse).collect()
        });
        let mut numbers = Vec::with_capacity(all.len());
        for (raw, tree) in all.iter().zip(trees.into_iter().flatten()) {
            self.last = raw.by;
            let mut tree = tree?;
            match raw.writer {
                Writer::Macro => self.allow_all(&tree, &raw.tokens)?,
                Writer::Compiler => {}
                Writer::Hash => {
                    let calls = tree.nodes.iter_mut().filter(|node| node.kind == NodeKind::Call);
                    calls.for_each(|node| node.flags &= !SEMI);
                }
            }
            let text = self.add(Tokens::Made(raw.tokens.clone()), tree, raw.by, self.file_of(raw.call.input))?;
            heard(self, text);
            numbers.push((text, self.names.is_in_attribute(raw.by)));
        }

        self.names.world.words().share();
        let shared = self.names.world.words().clone();
        let ground = self.ground();
        let (walked, workers) = gather(crew, parts.len(), |next| {
            let mut words = shared.clone();
            let mut done = Vec::new();
            while let Some(at) = next() {
                let part = parts[at].clone();
                let walk = |(raw, &(text, in_attribute)): (&Raw, &(u32, bool))| {
                    let walk = |walk: &mut Walk, on: &Input| read_made(walk, on, raw.slot, raw.call.spot);
                    ground.walk(&mut words, text, &raw.call, in_attribute, walk)
                };
                done.push((at, all[part.clone()].iter().zip(&numbers[part]).map(walk).collect::<Vec<_>>()));
            }
            (done, words)
        });
        drop(shared);
        let mut pieces = Vec::with_capacity(all.len());
        let walked = walked.into_iter().flat_map(|(worker, part)| part.into_iter().map(move |piece| (worker, piece)));
        for ((raw, &(text, in_attribute)), (worker, piece)) in all.iter().zip(&numbers).zip(walked) {
            self.last = raw.by;
            pieces.push(match piece? {
                Some(mut piece) => {
                    let (theirs, ours) = (&workers[worker], self.names.world.words());
                    if theirs.has_own() {
                        piece.rename(&mut |name: Name| match theirs.is_shared(name) {
                            true => name,
                            false => ours.add(theirs.text(name)),
                        });
                    }
                    piece
                }
                None => {
                    self.walk(text, &raw.call, in_attribute, |walk, on| read_made(walk, on, raw.slot, raw.call.spot))?
                }
            });
        }
        Ok(pieces)
    }
}
