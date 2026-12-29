//! Terms: types, regions and constants as trees whose equal parts are stored once, so that a comparison is `==`.
//!
//! There are three layers (plan §7.3). The [`Base`] is finished and only read. The session's layer grows while all workers
//! use it. Terms with inference variables stay in a layer of the one [`Interner`] that made them, and end with the body
//! that it works on. The layer is part of the handle, so nothing is looked up twice.

use crate::store::{Block, Store};
use crate::table::Table;
use std::fmt;
use std::num::NonZero;
use std::sync::Arc;
use std::sync::atomic::Ordering;

/// The handle of a term. Two terms of a session are equal if and only if their handles are.
///
/// Which number a term gets depends on the schedule. So handles have no order, and no output may depend on them.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct Term(NonZero<u32>);

/// Who owns a term. The top two bits of its handle.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Layer {
    /// The finished part, such as the terms of the standard library.
    Base,
    /// Everything else that means the same in every body.
    Session,
    /// Terms with inference variables. Their handles are void after [`Interner::next_body`].
    Body,
}

const INDEX_BITS: u32 = 30;

impl Term {
    fn new(layer: Layer, index: u32) -> Term {
        assert!(index < (1 << INDEX_BITS) - 1, "more than 2^30 terms");
        Term(NonZero::new((layer as u32) << INDEX_BITS | (index + 1)).expect("the index plus one is not zero"))
    }

    pub fn layer(self) -> Layer {
        match self.0.get() >> INDEX_BITS {
            0 => Layer::Base,
            1 => Layer::Session,
            _ => Layer::Body,
        }
    }

    /// The number of the term in its layer, for tables beside it.
    pub fn index(self) -> u32 {
        (self.0.get() & ((1 << INDEX_BITS) - 1)) - 1
    }
}

impl fmt::Debug for Term {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:?}:{}", self.layer(), self.index())
    }
}

/// Facts about a term, stored with it. The first four hold for a term as soon as they hold for one of its arguments.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Flags(u8);

impl Flags {
    pub const NONE: Flags = Flags(0);
    /// Mentions a generic parameter.
    pub const PARAM: Flags = Flags(1);
    /// Mentions a region that is not erased.
    pub const REGION: Flags = Flags(1 << 1);
    /// Mentions an inference variable. Such a term never leaves its body.
    pub const INFER: Flags = Flags(1 << 2);
    /// Contains an error that has been reported.
    pub const ERROR: Flags = Flags(1 << 3);
    /// Binds regions or types: bound variables of depth 0 in its arguments belong to it.
    pub const BINDS: Flags = Flags(1 << 4);
    /// Is `Sized` whatever its arguments are.
    pub const SIZED: Flags = Flags(1 << 5);
    /// Has a destructor of its own.
    pub const DROP: Flags = Flags(1 << 6);
    /// Set here and nowhere else: the arguments are in the list store.
    const LISTED: Flags = Flags(1 << 7);

    const SPREADING: Flags = Flags(0xf);

    pub const fn with(self, more: Flags) -> Flags {
        Flags(self.0 | more.0)
    }

    pub const fn has_any(self, of: Flags) -> bool {
        self.0 & of.0 != 0
    }
}

/// A term without its arguments.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Head {
    /// What it is. The numbers belong to the caller.
    pub kind: u8,
    /// What else tells it apart: the number of a definition or parameter, a width.
    pub data: u32,
    /// What holds for it whatever its arguments are.
    pub own: Flags,
    /// How many binders around it a bound variable needs. Zero for everything that has arguments.
    pub depth: u8,
}

// The first word of a term, from the lowest bit: kind (8 bits), own flags (8), spreading flags of the whole term (4),
// depth of the whole term (8), nothing (4), data (32). The second word has up to two arguments, or place and length of
// their list, which holds two arguments per word.
const OWN_AT: u32 = 8;
const ALL_AT: u32 = 16;
const DEPTH_AT: u32 = 20;
const DATA_AT: u32 = 32;
/// What follows from the arguments, and so is not known before a lookup.
const DERIVED: u64 = 0xfff << ALL_AT;

fn pair(two: &[Term]) -> u64 {
    let word = |at: usize| two.get(at).map_or(0, |term| u64::from(term.0.get()));
    word(0) | word(1) << 32
}

fn pairs(args: &[Term]) -> impl ExactSizeIterator<Item = u64> + '_ {
    args.chunks(2).map(pair)
}

fn mix(a: u64, b: u64) -> u64 {
    let product = u128::from(a ^ 0x9e37_79b9_7f4a_7c15) * u128::from(b ^ 0xd6e8_feb8_6659_fd93);
    product as u64 ^ (product >> 64) as u64
}

/// A term that is looked for.
#[derive(Clone, Copy)]
struct Wanted<'a> {
    /// The first word, without what is derived if there are arguments.
    head: u64,
    args: &'a [Term],
    hash: u64,
}

impl<'a> Wanted<'a> {
    fn new(head: Head, args: &'a [Term]) -> Self {
        assert!(!head.own.has_any(Flags::LISTED), "this flag is not the caller's");
        let own = if args.len() > 2 { head.own.with(Flags::LISTED) } else { head.own };
        let mut word = u64::from(head.kind) | u64::from(own.0) << OWN_AT | u64::from(head.data) << DATA_AT;
        if args.is_empty() {
            word |= derived(Flags(own.0 & Flags::SPREADING.0), head.depth);
        } else {
            assert!(head.depth == 0, "only a term without arguments has a depth of its own");
        }
        let hash = pairs(args).fold(mix(word, 1), mix);
        Wanted { head: word, args, hash }
    }

    fn own(&self) -> Flags {
        Flags((self.head >> OWN_AT) as u8)
    }

    /// Whether the term with these words is the wanted one.
    #[inline]
    fn is(&self, [head, tail]: [u64; 2], lists: Lists<'_>) -> bool {
        let known = if self.args.is_empty() { head } else { head & !DERIVED };
        known == self.head
            && if self.args.len() <= 2 {
                tail == pair(self.args)
            } else {
                (tail >> 32) as usize == self.args.len()
                    && pairs(self.args).zip(tail as u32..).all(|(word, at)| lists.word(at) == word)
            }
    }
}

fn derived(all: Flags, depth: u8) -> u64 {
    u64::from(all.0) << ALL_AT | u64::from(depth) << DEPTH_AT
}

/// Where the arguments of long terms are.
#[derive(Clone, Copy)]
enum Lists<'a> {
    Shared(&'a Store),
    Own(&'a [u64]),
}

impl Lists<'_> {
    #[inline]
    fn word(self, at: u32) -> u64 {
        match self {
            Lists::Shared(store) => store.words(at, 1)[0].load(Ordering::Relaxed),
            Lists::Own(words) => words[at as usize],
        }
    }
}

/// A term with everything that is stored about it.
#[derive(Clone, Copy)]
pub struct View<'a> {
    words: [u64; 2],
    lists: Lists<'a>,
}

impl View<'_> {
    pub fn kind(&self) -> u8 {
        self.words[0] as u8
    }

    pub fn data(&self) -> u32 {
        (self.words[0] >> DATA_AT) as u32
    }

    /// All that holds for the term.
    pub fn flags(&self) -> Flags {
        Flags((self.words[0] >> OWN_AT) as u8 & !Flags::LISTED.0 | (self.words[0] >> ALL_AT) as u8 & Flags::SPREADING.0)
    }

    /// How many binders around the term its bound variables need. Zero: none of them comes from outside.
    pub fn depth(&self) -> u8 {
        (self.words[0] >> DEPTH_AT) as u8
    }

    fn is_listed(&self) -> bool {
        Flags((self.words[0] >> OWN_AT) as u8).has_any(Flags::LISTED)
    }

    /// How many arguments it has.
    pub fn len(&self) -> usize {
        let [_, tail] = self.words;
        if self.is_listed() { (tail >> 32) as usize } else { usize::from(tail != 0) + usize::from(tail >> 32 != 0) }
    }

    pub fn is_empty(&self) -> bool {
        self.words[1] == 0
    }

    /// The argument with this number, if there is one.
    pub fn arg(&self, n: usize) -> Option<Term> {
        if n >= self.len() {
            return None;
        }
        let [_, tail] = self.words;
        let two = if self.is_listed() { self.lists.word(tail as u32 + (n / 2) as u32) } else { tail };
        NonZero::new((two >> (32 * (n % 2))) as u32).map(Term)
    }

    pub fn args(&self) -> impl Iterator<Item = Term> + '_ {
        (0..self.len()).filter_map(|n| self.arg(n))
    }

    /// The part that has to be given to make the term again from its arguments.
    fn head(&self) -> Head {
        let own = Flags((self.words[0] >> OWN_AT) as u8 & !Flags::LISTED.0);
        Head { kind: self.kind(), data: self.data(), own, depth: if self.is_empty() { self.depth() } else { 0 } }
    }
}

/// Terms that all workers may use.
struct Shared {
    layer: Layer,
    table: Table,
    /// Two words per term.
    terms: Store,
    lists: Store,
}

/// What a worker has taken from the stores of one layer.
#[derive(Default)]
struct Blocks {
    terms: Block,
    lists: Block,
}

impl Shared {
    fn new(layer: Layer) -> Self {
        Shared { layer, table: Table::new(), terms: Store::new(), lists: Store::new() }
    }

    #[inline]
    fn words(&self, index: u32) -> [u64; 2] {
        let words = self.terms.words(index * 2, 2);
        [words[0].load(Ordering::Relaxed), words[1].load(Ordering::Relaxed)]
    }

    #[inline]
    fn is(&self, handle: NonZero<u32>, wanted: &Wanted<'_>) -> bool {
        wanted.is(self.words(Term(handle).index()), Lists::Shared(&self.lists))
    }

    #[inline]
    fn get(&self, wanted: &Wanted<'_>) -> Option<Term> {
        self.table.get(wanted.hash, |handle| self.is(handle, wanted)).map(Term)
    }

    /// The handle of a term, which gets the word that `derive` returns if it is new. Also returns whether it is.
    fn get_or_add(&self, blocks: &mut Blocks, wanted: &Wanted<'_>, derive: impl FnOnce() -> u64) -> (Term, bool) {
        let make = || {
            // A variable means something in one body only. If this fires, other bodies would have seen it. The arguments
            // are not looked at before their layers are known: those of a body are not in these stores.
            let infer = u64::from(Flags::INFER.0) << ALL_AT;
            let derived = if wanted.args.iter().any(|arg| arg.layer() == Layer::Body) { infer } else { derive() };
            assert!(derived & infer == 0, "a term with inference variables was offered to all bodies");
            let tail = if wanted.args.len() <= 2 {
                pair(wanted.args)
            } else {
                let start = self.lists.push(&mut blocks.lists, pairs(wanted.args));
                u64::from(start) | (wanted.args.len() as u64) << 32
            };
            let place = self.terms.push(&mut blocks.terms, [wanted.head | derived, tail].into_iter());
            Term::new(self.layer, place / 2).0
        };
        let (handle, is_new) = self.table.get_or_add(wanted.hash, |handle| self.is(handle, wanted), make);
        (Term(handle), is_new)
    }
}

/// Terms that a session starts with. Nobody adds to them any more.
pub struct Base(Shared);

impl Base {
    /// Makes a base from the terms that `fill` interns.
    pub fn build<R>(fill: impl FnOnce(&Terms) -> R) -> (Base, R) {
        let terms = Terms { base: None, session: Shared::new(Layer::Base) };
        let result = fill(&terms);
        (Base(terms.session), result)
    }

    /// How many terms there are.
    pub fn len(&self) -> usize {
        self.0.table.len()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
}

/// All terms of a session, except those with inference variables.
pub struct Terms {
    base: Option<Arc<Base>>,
    session: Shared,
}

impl Terms {
    pub fn new(base: Option<Arc<Base>>) -> Self {
        Terms { base, session: Shared::new(Layer::Session) }
    }

    /// How many terms the session has added to its base.
    pub fn len(&self) -> usize {
        self.session.table.len()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    #[inline]
    fn shared(&self, layer: Layer) -> &Shared {
        match (layer, &self.base) {
            (Layer::Base, Some(base)) => &base.0,
            _ => &self.session,
        }
    }

    #[inline]
    fn view(&self, term: Term) -> View<'_> {
        let shared = self.shared(term.layer());
        View { words: shared.words(term.index()), lists: Lists::Shared(&shared.lists) }
    }
}

/// How often each layer had the answer.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Counts {
    pub cache: u64,
    pub base: u64,
    pub session: u64,
    /// The term was new to the session.
    pub added: u64,
    /// The term has inference variables.
    pub body: u64,
}

impl std::ops::AddAssign for Counts {
    fn add_assign(&mut self, other: Counts) {
        self.cache += other.cache;
        self.base += other.base;
        self.session += other.session;
        self.added += other.added;
        self.body += other.body;
    }
}

/// An answer that a worker remembers. For a long term, `tail` is the whole hash.
#[derive(Clone, Copy)]
struct Remembered {
    head: u64,
    tail: u64,
    term: Term,
}

/// Terms with inference variables, for one body.
#[derive(Default)]
struct Body {
    terms: Vec<[u64; 2]>,
    lists: Vec<u64>,
    /// Half of the hash and the handle, or zero.
    slots: Vec<u64>,
}

impl Body {
    const SLOTS: usize = 256;

    fn clear(&mut self) {
        self.terms.clear();
        self.lists.clear();
        // The table of a huge body would cost every later one the time to clear it.
        self.slots.truncate(Self::SLOTS);
        self.slots.fill(0);
    }

    /// The slot of the wanted term, or the empty one where it belongs.
    fn find(&self, hash: u64, is_same: impl Fn(Term) -> bool) -> Result<Term, usize> {
        let mask = self.slots.len() - 1;
        let mut at = hash as usize & mask;
        loop {
            let slot = self.slots[at];
            let Some(handle) = NonZero::new(slot as u32) else { return Err(at) };
            if slot >> 32 == hash >> 32 && is_same(Term(handle)) {
                return Ok(Term(handle));
            }
            at = (at + 1) & mask;
        }
    }

    fn get_or_add(&mut self, wanted: &Wanted<'_>, derived: impl FnOnce(&Body) -> u64) -> Term {
        if (self.terms.len() + 1) * 4 > self.slots.len() * 3 {
            self.grow();
        }
        let lists = Lists::Own(&self.lists);
        let empty = match self.find(wanted.hash, |term| wanted.is(self.terms[term.index() as usize], lists)) {
            Ok(term) => return term,
            Err(empty) => empty,
        };
        let head = wanted.head | derived(self);
        let tail = if wanted.args.len() <= 2 {
            pair(wanted.args)
        } else {
            let start = u32::try_from(self.lists.len()).expect("a body has fewer than 2^32 arguments");
            self.lists.extend(pairs(wanted.args));
            u64::from(start) | (wanted.args.len() as u64) << 32
        };
        let term = Term::new(Layer::Body, u32::try_from(self.terms.len()).unwrap_or(u32::MAX));
        self.terms.push([head, tail]);
        self.slots[empty] = wanted.hash >> 32 << 32 | u64::from(term.0.get());
        term
    }

    /// Doubles the table. A slot has only half of the hash, so the terms are hashed again.
    fn grow(&mut self) {
        let size = (self.slots.len() * 2).max(Self::SLOTS);
        self.slots.clear();
        self.slots.resize(size, 0);
        let mut args = Vec::new();
        for index in 0..self.terms.len() {
            let term = Term::new(Layer::Body, index as u32);
            let view = View { words: self.terms[index], lists: Lists::Own(&self.lists) };
            args.clear();
            args.extend(view.args());
            let hash = Wanted::new(view.head(), &args).hash;
            // All terms differ, so this looks for an empty slot only.
            if let Err(empty) = self.find(hash, |_| false) {
                self.slots[empty] = hash >> 32 << 32 | u64::from(term.0.get());
            }
        }
    }
}

/// How one worker makes and reads terms.
pub struct Interner<'s> {
    terms: &'s Terms,
    blocks: Blocks,
    /// Answers for ground terms, found by the lowest bits of the hash.
    cache: Box<[Option<Remembered>]>,
    body: Body,
    /// Arguments of the terms that [`Interner::replace`] is making.
    pending: Vec<Term>,
    counts: Counts,
}

impl<'s> Interner<'s> {
    /// About 128 KiB, which fits into the second-level cache of both target machines.
    pub const CACHE: usize = 1 << 12;

    pub fn new(terms: &'s Terms) -> Self {
        Self::with_cache(terms, Self::CACHE)
    }

    /// `size` is a power of two, or zero for no cache.
    pub fn with_cache(terms: &'s Terms, size: usize) -> Self {
        assert!(size == 0 || size.is_power_of_two(), "a cache of {size} answers");
        Interner {
            terms,
            blocks: Blocks::default(),
            cache: vec![None; size].into(),
            body: Body::default(),
            pending: Vec::new(),
            counts: Counts::default(),
        }
    }

    /// Swaps the caches of two interners for the same session. A worker that has several, because each has variables of its
    /// own, needs only one cache and gives it to the one that it uses next. So that one finds what the others looked up, and
    /// the second-level cache holds it once.
    pub fn trade_cache(&mut self, other: &mut Self) {
        assert!(std::ptr::eq(self.terms, other.terms), "handles of another session");
        std::mem::swap(&mut self.cache, &mut other.cache);
    }

    /// How often each layer had the answer until now.
    pub fn counts(&self) -> Counts {
        self.counts
    }

    /// Forgets all terms with inference variables. Their handles are void.
    pub fn next_body(&mut self) {
        self.body.clear();
    }

    /// What is stored about a term.
    #[inline]
    pub fn view(&self, term: Term) -> View<'_> {
        match term.layer() {
            Layer::Body => View { words: self.body.terms[term.index() as usize], lists: Lists::Own(&self.body.lists) },
            _ => self.terms.view(term),
        }
    }

    /// The handle of a term.
    #[inline]
    pub fn intern(&mut self, head: Head, args: &[Term]) -> Term {
        let wanted = Wanted::new(head, args);
        if head.own.has_any(Flags::INFER) || args.iter().any(|arg| arg.layer() == Layer::Body) {
            self.counts.body += 1;
            let terms = self.terms;
            return self.body.get_or_add(&wanted, |body| {
                derive(&wanted, |arg| match arg.layer() {
                    Layer::Body => body.terms[arg.index() as usize][0],
                    _ => terms.view(arg).words[0],
                })
            });
        }
        self.ground(&wanted)
    }

    fn ground(&mut self, wanted: &Wanted<'_>) -> Term {
        let is_long = wanted.args.len() > 2;
        let tail = if is_long { wanted.hash } else { pair(wanted.args) };
        let line = (wanted.hash as usize) & self.cache.len().wrapping_sub(1);
        if let Some(Some(known)) = self.cache.get(line)
            && known.head == wanted.head
            && known.tail == tail
            && (!is_long || self.terms.shared(known.term.layer()).is(known.term.0, wanted))
        {
            self.counts.cache += 1;
            return known.term;
        }
        let term = self.look_up(wanted);
        if let Some(place) = self.cache.get_mut(line) {
            *place = Some(Remembered { head: wanted.head, tail, term });
        }
        term
    }

    fn look_up(&mut self, wanted: &Wanted<'_>) -> Term {
        // The base has all parts of its terms, so a term with a part from the session is not there.
        if let Some(base) = &self.terms.base
            && wanted.args.iter().all(|arg| arg.layer() == Layer::Base)
            && let Some(term) = base.0.get(wanted)
        {
            self.counts.base += 1;
            return term;
        }
        let terms = self.terms;
        let derived = || derive(wanted, |arg| terms.view(arg).words[0]);
        let (term, is_new) = terms.session.get_or_add(&mut self.blocks, wanted, derived);
        *if is_new { &mut self.counts.added } else { &mut self.counts.session } += 1;
        term
    }

    /// Makes a term again with other leaves. `leaf` gets kind and data of each leaf that has one of `flags`, and
    /// returns what takes its place, or nothing to keep it. Parts without these flags are not visited.
    ///
    /// So this replaces generic parameters by arguments, and inference variables by what was found out about them. The
    /// result is a term for all bodies as soon as no variable is left. What takes the place of a leaf must not mention
    /// binders outside of itself.
    pub fn replace(&mut self, term: Term, flags: Flags, leaf: &mut impl FnMut(u8, u32) -> Option<Term>) -> Term {
        let view = self.view(term);
        if !view.flags().has_any(flags) {
            return term;
        }
        if view.is_empty() {
            return leaf(view.kind(), view.data()).unwrap_or(term);
        }
        let (head, count, start) = (view.head(), view.len(), self.pending.len());
        for n in 0..count {
            let arg = self.view(term).arg(n).expect("an argument below the length");
            let arg = self.replace(arg, flags, leaf);
            self.pending.push(arg);
        }
        let pending = std::mem::take(&mut self.pending);
        let term = self.intern(head, &pending[start..]);
        self.pending = pending;
        self.pending.truncate(start);
        term
    }
}

/// The bits of a new term's first word that follow from its arguments. `word` returns the first word of an argument.
fn derive(wanted: &Wanted<'_>, word: impl Fn(Term) -> u64) -> u64 {
    if wanted.args.is_empty() {
        // They are in the word already.
        return wanted.head & DERIVED;
    }
    let (mut all, mut depth) = (wanted.own().0 & Flags::SPREADING.0, 0);
    for &arg in wanted.args {
        let word = word(arg);
        all |= (word >> ALL_AT) as u8 & Flags::SPREADING.0;
        depth = depth.max((word >> DEPTH_AT) as u8);
    }
    if wanted.own().has_any(Flags::BINDS) {
        depth = depth.saturating_sub(1);
    }
    derived(Flags(all), depth)
}

#[cfg(all(test, not(feature = "loom-tests")))]
mod tests {
    use super::*;

    const VARIABLE: Head = Head { kind: 1, data: 0, own: Flags::INFER, depth: 0 };
    const VEC: Head = Head { kind: 2, data: 7, own: Flags::NONE, depth: 0 };

    /// [`Interner::intern`] never does this. The test goes around it.
    #[test]
    #[should_panic(expected = "offered to all bodies")]
    fn a_variable_is_refused_by_the_session() {
        let terms = Terms::new(None);
        Interner::new(&terms).ground(&Wanted::new(VARIABLE, &[]));
    }

    #[test]
    #[should_panic(expected = "offered to all bodies")]
    fn a_term_with_a_variable_is_refused_by_the_session() {
        let terms = Terms::new(None);
        let mut interner = Interner::new(&terms);
        let variable = interner.intern(VARIABLE, &[]);
        interner.ground(&Wanted::new(VEC, &[variable]));
    }

    /// The refused term has left nothing behind, and its shard still works.
    #[test]
    fn a_refusal_leaves_the_session_as_it_was() {
        let terms = Terms::new(None);
        for data in 0..300 {
            let refused = std::panic::catch_unwind(|| {
                Interner::new(&terms).ground(&Wanted::new(Head { data, ..VARIABLE }, &[]));
            });
            assert!(refused.is_err());
        }
        assert!(terms.is_empty());
        let mut interner = Interner::new(&terms);
        let all: Vec<_> = (0..2000).map(|data| interner.intern(Head { data, ..VEC }, &[])).collect();
        assert_eq!(terms.len(), 2000);
        assert!(all.iter().zip(0..).all(|(&term, data)| interner.view(term).data() == data));
    }

    /// Terms whose hashes agree in all bits that a table looks at are still told apart.
    #[test]
    fn equal_hashes_do_not_merge_terms() {
        let terms = Terms::new(None);
        let mut interner = Interner::new(&terms);
        let all: Vec<_> = (0..500)
            .map(|data| interner.ground(&Wanted { hash: 42, ..Wanted::new(Head { data, ..VEC }, &[]) }))
            .collect();
        assert_eq!(terms.len(), 500);
        assert!(all.iter().zip(0..).all(|(&term, data)| interner.view(term).data() == data));
    }
}
