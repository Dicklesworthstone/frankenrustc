//! The walk over signatures and bodies, in parts that several workers can do at once (plan §9.4).
//!
//! When the crate is expanded, all its names are final. From then on, an item of a module depends on nothing but the module
//! that it stands in, and for the sake of some errors on the last `macro_rules!` before it. So a short walk over the modules
//! lists all items, and then any worker can do any of them. Each has its own copy of the names, because lookups remember
//! what they have seen of other crates.
//!
//! One thread alone does the same parts in the same way. Where a part counts something by itself, such as the items, the
//! numbers are adapted when the parts are put together.

use std::collections::HashMap;
use std::ops::Range;

use super::bodies::{Bodies, Features, Item, Meanings};
use super::whole::{At, Settled, Whole, by_call, roots};
use super::{Crate, Left, Others, Shared};
use crate::crew::{Crew, Next, gather};
use crate::names::{Complaints, Def, DefKind, Lifetime, ModuleId, Name, Names};
use crate::parse::Stop;
use crate::piece::Fate;
use crate::tree::{LOADED, NodeKind, children};

/// An item of a module, or what else a call there made.
pub(super) struct Unit<'a> {
    pub what: Settled<'a>,
    pub module: ModuleId,
    /// The number of the last `macro_rules!` that counts there.
    pub last_macro: Option<u32>,
}

/// What was found in some units. All numbers of items, lists and hidden lifetimes start at 0.
#[derive(Default)]
pub(super) struct Chunk {
    pub found: Meanings,
    pub complaints: Complaints,
    /// A name that Scalpel cannot compare with others.
    pub unknown: Option<Stop>,
}

/// What a worker has done: chunks with their numbers, and the lists of traits for all of them.
pub(super) struct Done {
    pub chunks: Vec<(usize, Chunk)>,
    pub lists: Vec<Vec<Def>>,
}

/// So many nodes are worth a part of their own. That is about a tenth of a millisecond.
const ENOUGH: u32 = if cfg!(test) { 16 } else { 2048 };

/// Lists the units.
struct Spine<'a, 'n, W> {
    whole: Whole<'a>,
    names: &'n Names<W>,
    module: ModuleId,
    last_macro: Option<u32>,
    units: Vec<Unit<'a>>,
}

impl<'a, W: Others> Spine<'a, '_, W> {
    fn item(&mut self, what: Settled<'a>) {
        let unit = Unit { what, module: self.module, last_macro: self.last_macro };
        let Settled::Node(at) = what else { return self.units.push(unit) };
        if matches!(at.kind(), NodeKind::Attr | NodeKind::Doc) {
            return;
        }
        self.units.push(unit);
        match at.kind() {
            NodeKind::MacroRules => self.last_macro = Some(at.number()),
            NodeKind::Mod => self.module(at),
            _ => {}
        }
    }

    fn module(&mut self, at: At<'a>) {
        let number = at.number();
        let module = self.names.known_module(Def { kind: DefKind::Module, number });
        let outside = std::mem::replace(&mut self.module, module.expect("the crate is expanded"));
        let before = self.last_macro;
        let (on, node) = if at.has(LOADED) {
            (at.on, at.node)
        } else {
            (self.whole.files.known_module(number).expect("the crate is expanded").input(), 0)
        };
        for node in children(on.nodes, node) {
            if on.kind(node).is_item() || on.kind(node) == NodeKind::MacroCall {
                let whole = self.whole;
                whole.settle_all(At { on, node, part: at.part }, &mut |what| self.item(what));
            }
        }
        self.module = outside;
        if at.part.piece.fate(number) != Some(Fate::Open) {
            self.last_macro = before;
        }
    }
}

/// All that the walk needs to know before it starts.
struct Task<'a> {
    whole: Whole<'a>,
    features: Features,
    /// See [`Bodies`].
    counts: HashMap<Def, u32>,
    units: Vec<Unit<'a>>,
    /// The units of each part.
    chunks: Vec<Range<usize>>,
}

impl<'a> Task<'a> {
    fn new<W: Others>(whole: Whole<'a>, names: &mut Names<W>) -> Task<'a> {
        let features = Features::of(&mut names.world);
        let mut counts = HashMap::new();
        for &(def, count) in whole.parts.iter().flat_map(|part| &part.piece.lifetimes) {
            counts.insert(def, count);
            if def.kind == DefKind::Trait {
                counts.extend(names.types_in(def).map(|inner| (inner, count)));
            }
        }
        let mut spine = Spine { whole, names, module: ModuleId::ROOT, last_macro: None, units: Vec::new() };
        for part in roots(whole.parts) {
            whole.settle_part(part, &mut |what| spine.item(what));
        }
        let units = spine.units;
        let (mut chunks, mut start, mut size) = (Vec::new(), 0, 0);
        for (unit, next) in units.iter().zip(1..) {
            size += match unit.what {
                Settled::Node(at) if at.kind() != NodeKind::Mod => at.on.nodes[at.node].size,
                _ => 1,
            };
            if size >= ENOUGH || next == units.len() {
                chunks.push(start..next);
                (start, size) = (next, 0);
            }
        }
        Task { whole, features, counts, units, chunks }
    }

    /// Does the parts that `next` hands out.
    fn work<W: Others>(&self, names: &mut Names<W>, first: usize, next: &mut Next<'_>) -> Done {
        let mut bodies = Bodies::new(names, self.whole, &self.whole.parts[0], self.features, &self.counts);
        let numbers = std::iter::once(first).chain(std::iter::from_fn(next));
        let chunks = numbers.map(|at| (at, bodies.units(&self.units[self.chunks[at].clone()]))).collect();
        bodies.done(chunks)
    }
}

/// Puts the parts together.
struct Join {
    all: Meanings,
    complaints: Complaints,
    unknown: Option<Stop>,
    /// The place of each list.
    numbers: HashMap<Vec<Def>, u32>,
}

impl Join {
    fn new(before: Complaints) -> Join {
        let mut all = Meanings::default();
        // The first list is always empty.
        all.lists.push(Vec::new());
        Join { all, complaints: before, unknown: None, numbers: HashMap::from([(Vec::new(), 0)]) }
    }

    /// `name` says which number a word of the worker has in the crate, and `known` the new numbers of its lists as far as they
    /// were needed.
    fn add(&mut self, chunk: Chunk, lists: &[Vec<Def>], known: &mut [Option<u32>], mut name: impl FnMut(Name) -> Name) {
        let Chunk { found, complaints: (faults, lints), unknown } = chunk;
        self.unknown = self.unknown.take().or(unknown);
        let (items, hidden) = (self.all.items.len() as u32, self.all.hidden.len() as u32);
        let all = &mut self.all;
        all.paths.extend(found.paths);
        all.jumps.extend(found.jumps);
        all.lifetimes.extend(found.lifetimes.into_iter().map(|(node, lifetime)| match lifetime {
            Lifetime::Hidden(number) => (node, Lifetime::Hidden(hidden + number)),
            _ => (node, lifetime),
        }));
        all.hidden.extend(found.hidden);
        for (node, list) in found.traits {
            let list = *known[list as usize].get_or_insert_with(|| {
                let list = &lists[list as usize];
                *self.numbers.entry(list.clone()).or_insert_with(|| {
                    all.lists.push(list.clone());
                    all.lists.len() as u32 - 1
                })
            });
            all.traits.push((node, list));
        }
        let moved = |item: Item| Item { parent: item.parent.map(|parent| items + parent), ..item };
        all.items.extend(found.items.into_iter().map(moved));
        all.unnamed.extend(found.unnamed.into_iter().map(moved));
        all.later.extend(found.later.into_iter().map(moved));
        let mut renamed = |mut fault: crate::names::Fault| {
            fault.name = name(fault.name);
            fault
        };
        all.faults.extend(found.faults.into_iter().map(&mut renamed));
        self.complaints.0.extend(faults.into_iter().map(renamed));
        self.complaints.1.extend(lints.into_iter().map(|(lint, word)| (lint, name(word))));
    }

    fn end<W>(self, names: &mut Names<W>) -> Result<Meanings, Left> {
        (names.faults, names.lints) = self.complaints;
        self.unknown.map_or(Ok(self.all), |stop| Err(Left::Syntax(stop)))
    }
}

impl<W: Others> Crate<'_, W> {
    /// Finds out what all names in signatures and bodies mean. [`Names::finish`] comes before.
    pub fn bodies(&mut self) -> Result<Meanings, Left> {
        let Crate { names, files, output, made, parts, .. } = self;
        let whole = Whole { files, output, made, parts, by_call: &by_call(parts) };
        let task = Task::new(whole, names);
        let mut join = Join::new(names.complaints());
        let mut numbers = 0..task.chunks.len();
        let Some(first) = numbers.next() else { return join.end(names) };
        let Done { chunks, lists } = task.work(names, first, &mut || numbers.next());
        let mut known = vec![None; lists.len()];
        for (_, chunk) in chunks {
            join.add(chunk, &lists, &mut known, |name| name);
        }
        join.end(names)
    }
}

impl<W: Shared> Crate<'_, W> {
    /// The same with several workers.
    pub fn bodies_with(&mut self, crew: &dyn Crew) -> Result<Meanings, Left> {
        let Crate { names, files, output, made, parts, .. } = self;
        let whole = Whole { files, output, made, parts, by_call: &by_call(parts) };
        let task = Task::new(whole, names);
        let mut join = Join::new(names.complaints());
        names.world.words().share();
        let shared = &*names;
        let (chunks, workers) = gather(crew, task.chunks.len(), |next| {
            // Who comes too late needs no copy.
            let Some(first) = next() else { return (Vec::new(), None) };
            let mut own = shared.fork(shared.world.own());
            let Done { chunks, lists } = task.work(&mut own, first, next);
            (chunks, Some((lists, own.world.words().clone())))
        });
        let known = |own: &Option<(Vec<_>, _)>| vec![None; own.as_ref().map_or(0, |own| own.0.len())];
        let mut known: Vec<_> = workers.iter().map(known).collect();
        let words = names.world.words();
        for (worker, chunk) in chunks {
            let (lists, theirs) = workers[worker].as_ref().expect("it has done something");
            join.add(chunk, lists, &mut known[worker], |name| match theirs.is_shared(name) {
                true => name,
                false => words.add(theirs.text(name)),
            });
        }
        join.end(names)
    }
}
