//! Expands all macros of a crate (plan §9.4).
//!
//! [`Crate::expand`] starts at the first file. Each [`Piece`] tells the [`Names`] what it declares, and its calls are looked
//! up one after the other. What a call makes is parsed and is another piece, which several workers can do for many calls at
//! once (see [`rounds`]). A call that cannot be looked up yet, because an import or another call could still bring a nearer
//! macro, waits until all others are done.
//!
//! Macros that are written as rules are expanded here, and so are those of the compiler, see `compiler.rs`. What a function
//! of a macro crate makes comes from outside, and so do the macros of other crates: that is [`Others`].
//!
//! After `fully_expand_fragment` and `expand_invoc` in `rustc_expand/src/expand.rs`, and `expansion_cause` in
//! `rustc_span/src/hygiene.rs`, at 6f5af70d5 (MIT or Apache-2.0).

mod bodies;
mod compiler;
mod rounds;
mod units;
mod whole;

use std::collections::{HashMap, HashSet};
use std::ops::Range;
use std::path::Path;
use std::sync::Arc;

pub use self::bodies::{Item, Meanings};
pub use self::compiler::writes;
use self::compiler::{Derive, Derives, Native, Test};
use self::rounds::{Raw, Writer, read_made};
pub use self::whole::{At, Expanded, There, Whole};
use crate::crew::{Alone, Crew};
use crate::files::{Directory, File, Files, Trouble};
use crate::format;
use crate::hygiene::{Context, Expansion, ExpansionData, Transparency};
use crate::lex::Edition;
use crate::macros::{self, Definition, Expander, Macro, Miss, Output, define};
use crate::names::{
    Answer, Contexts, Def, DefKind, Home, Ident, ModuleId, Name, Names, Options, Origin, Use, Words, World,
};
use crate::parse::{self, Gate, Parsed, Slot, Stop, Tree};
use crate::piece::{self, Call, Called, Input, Piece, Rules, Spot, Value, Walk, Wrong, both};
use crate::print::plain;
use crate::token::{Kind, Source, Texts, View};
use crate::tree::Node;

/// Why a crate goes to rustc.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Left {
    File(Trouble),
    Wrong(Wrong),
    Gate(Gate),
    /// Something made by a macro, or read from a file, that is no Rust or that the parser does not know.
    Syntax(Stop),
    /// No macro has this name, or it cannot be called like this.
    NoMacro(String),
    Miss(Miss),
    /// A definition that is wrong, or that Scalpel does not know how to read.
    Definition(Stop),
    /// What only rustc knows how to expand.
    Unknown(String),
    /// Macros in macros, deeper than the crate allows.
    TooDeep,
    TooLarge,
}

impl From<Stop> for Left {
    fn from(stop: Stop) -> Left {
        Left::Syntax(stop)
    }
}

/// What a macro is, apart from its name.
#[derive(Clone)]
pub struct Loaded {
    pub what: What,
    pub edition: Edition,
    /// `#[macro_export(local_inner_macros)]`.
    pub is_local_inside: bool,
    /// Those in `#[allow_internal_unstable(…)]`.
    pub allows: Arc<[Name]>,
}

#[derive(Clone)]
pub enum What {
    Rules(Arc<Macro>),
    /// The compiler expands it, which knows it by this name.
    Compiler(Name),
    /// It is a function that was compiled.
    Function,
}

/// What other crates are asked for, in addition to their names.
pub trait Others: World {
    fn words(&mut self) -> &mut Words;
    /// A macro of another crate. The text of its tokens has to be added to `files`.
    fn load(&mut self, of_macro: Def, files: &mut Files, contexts: &mut Contexts) -> Result<Loaded, Left>;
    /// Adds what a function makes of a call to `output`, with a [`Kind::Eof`](crate::token::Kind::Eof) at the end, and says where.
    fn run(
        &mut self,
        call: Expansion,
        files: &mut Files,
        contexts: &mut Contexts,
        output: &mut Output,
    ) -> Result<Range<usize>, Left>;
    /// This crate has a macro that the compiler expands under this name, and these attributes belong to it.
    fn declare(&mut self, of_macro: Def, builtin: Name, helpers: &[Name]);
    /// A variable of the environment.
    fn variable(&mut self, name: &str) -> Option<String>;
    /// Whether the crate uses this unstable feature.
    fn has_feature(&mut self, name: &str) -> bool;
    /// Hears of each piece when [`Names`] has it. The calls in it have the numbers from `first` on.
    fn taken(&mut self, _expansion: Expansion, _first: Option<Expansion>, _piece: &Piece, _contexts: &Contexts) {}
    /// Hears of each literal in a signature or body.
    fn literal(&mut self, _literal: Literal<'_>) {}
}

/// A world that several workers can ask at once, each with one of its own.
pub trait Shared: Others + Sync {
    type Own: Others;
    /// A world for one worker, which says the same. Its first words are all that [`Others::words`] shares.
    fn own(&self) -> Self::Own;
}

/// A literal, and where it comes from.
#[derive(Clone, Copy)]
pub enum Literal<'a> {
    /// It is written.
    Token(View<'a>, u32),
    /// A macro of the compiler made it.
    Value(&'a Value),
    Format(&'a [format::Piece]),
}

/// Marks the numbers of texts that are no files.
const MADE: u32 = 1 << 31;

/// A position that is in no text.
const NOWHERE: u32 = u32::MAX;

/// Something that was parsed, and is no file as a whole.
struct Made {
    tokens: Tokens,
    tree: Tree,
    first_node: u32,
    /// Who wrote the tokens of it that were in no call, or [`Expansion::ROOT`] for those of a file.
    by: Expansion,
    /// The file where the outermost call stands.
    file: u32,
}

#[derive(Clone)]
enum Tokens {
    /// Those of a file.
    File(u32),
    /// Some of [`Crate::output`].
    Made(Range<usize>),
}

/// What an [`Input`] borrows from, so that new files can be opened next to it.
struct Held {
    file: Option<Arc<File>>,
    texts: Arc<Vec<Source>>,
}

/// A macro that is ready to be called.
#[derive(Clone)]
struct Known {
    does: Does,
    edition: Edition,
    is_local_inside: bool,
    /// See [`Loaded`].
    allows: Arc<[Name]>,
}

#[derive(Clone)]
enum Does {
    Rules(Arc<Macro>),
    Compiler(Native),
    Function,
    /// It is no macro, but an attribute that means something to others.
    Nothing,
}

impl Does {
    /// What the macro of the compiler with this name does.
    fn of(name: &str) -> Does {
        match Native::of(name) {
            Native::Function => Does::Function,
            native => Does::Compiler(native),
        }
    }
}

/// A piece that was taken in.
struct Part {
    /// Its place in the list of all.
    number: u32,
    piece: Piece,
    expansion: Expansion,
    depth: u32,
    /// The number of the expansion of its first call.
    first_call: u32,
}

/// So many tokens are read at once. This bounds what a macro without end makes before it is too deep.
const MOST: usize = if cfg!(test) { 1 << 10 } else { 1 << 18 };

/// How much it took to expand a crate. No time is in it, so it is the same each time.
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub struct Effort {
    /// How often a call was tried, also in vain.
    pub tries: u32,
    /// How often several workers read what calls had made.
    pub rounds: u32,
    /// How often no call could be expanded, so that what was not found counted as not there.
    pub forced: u32,
}

/// What a call makes.
enum Makes {
    Piece(Piece),
    Text(Box<Raw>),
}

/// A call that is not done.
#[derive(Clone, Copy)]
struct Open {
    expansion: Expansion,
    /// The number of the part that it stands in, and its own in there.
    part: u32,
    call: u32,
    /// What it calls, if only something else is missing.
    found: Option<Def>,
}

/// A crate that is being expanded.
pub struct Crate<'r, W> {
    rules: &'r Rules,
    /// How deep macros can stand in macros.
    deepest: u32,
    pub names: Names<W>,
    pub files: Files,
    pub output: Output,
    expander: Expander,
    /// See [`Walk`].
    marks: HashSet<(u32, u32)>,
    made: Vec<Made>,
    parts: Vec<Part>,
    known: HashMap<Def, Known>,
    /// Those that the harness has to list, in a test build.
    tests: Vec<Test>,
    /// The unstable features that macros may use without the crate, by their calls.
    allowed: HashMap<Expansion, Arc<[Name]>>,
    /// The compiler writes a call with `$crate` in its path as if its caller did. For each such `$crate`, that is who
    /// calls.
    callers: HashMap<Context, Context>,
    /// Where each call stands, by the number of its expansion: the position of its first byte, or [`NOWHERE`].
    sites: Vec<u32>,
    /// The calls of something with the name `include`. That is what rustc looks at.
    includes: HashSet<Expansion>,
    /// So many files were asked for unstable syntax.
    checked: usize,
    /// Those that can be looked up, the next one last.
    next: Vec<Open>,
    /// The derives of the compiler that are still to be written. They add no names, so nothing that is looked up waits for
    /// them, and the names of the crate are final before they have run (plan §9.9).
    impls: Vec<Derive>,
    /// The texts that they made.
    derived: Vec<u32>,
    /// What the calls of `#[derive(…)]` say about all traits in them.
    derives: HashMap<Expansion, Derives>,
    /// The call that was tried last, for who wants to say where something went wrong.
    pub last: Expansion,
    pub effort: Effort,
}

impl<'r, W: Others> Crate<'r, W> {
    pub fn new(world: W, options: &Options, rules: &'r Rules, files: Files, deepest: u32) -> Crate<'r, W> {
        Crate {
            rules,
            deepest,
            names: Names::new(world, options),
            files,
            output: Output::default(),
            expander: Expander::default(),
            marks: HashSet::new(),
            made: Vec::new(),
            parts: Vec::new(),
            known: HashMap::new(),
            tests: Vec::new(),
            allowed: HashMap::new(),
            callers: HashMap::new(),
            sites: Vec::new(),
            includes: HashSet::new(),
            checked: 0,
            next: Vec::new(),
            impls: Vec::new(),
            derived: Vec::new(),
            derives: HashMap::new(),
            last: Expansion::ROOT,
            effort: Effort::default(),
        }
    }

    /// Expands everything, from the first file on. Afterwards all imports are resolved.
    pub fn expand(&mut self, root: &Path) -> Result<(), Left> {
        self.expand_with(root, &Alone)
    }

    /// The same with several workers.
    pub fn expand_with(&mut self, root: &Path, crew: &dyn Crew) -> Result<(), Left> {
        self.files.read_ahead(root, &self.rules.config, crew);
        // The compiler puts its library in front of the crate.
        let library = self.of_compiler(ModuleId::EMPTY);
        let added = [Transparency::Opaque, Transparency::Transparent]
            .map(|how| self.names.contexts.hygiene.apply(Context::ROOT, library, how));

        let file = self.files.open(root).map_err(Left::File)?;
        let directory = Arc::new(Directory::of_root(root));
        let words = self.names.world.words();
        let mut walk = Walk::new(self.rules, words, &mut self.files, &self.marks, directory.clone());
        walk.krate(&file, added)?;
        let piece = walk.finish();
        self.take(piece, Expansion::ROOT, 0)?;
        self.names.resolve_imports();
        let mut waiting = Vec::new();
        let (mut progress, mut force) = (false, false);
        loop {
            progress |= self.calls(&mut waiting, force, crew)?;
            self.names.resolve_imports();
            if !waiting.is_empty() {
                std::mem::swap(&mut self.next, &mut waiting);
                force = !std::mem::take(&mut progress);
                self.effort.forced += u32::from(force);
            } else if !self.impls.is_empty() {
                self.write_impls(crew)?;
            } else {
                return if self.rules.is_test { self.harness(file.number, directory) } else { Ok(()) };
            }
        }
    }

    /// Expands all calls that are open, and those in what they make. Those that have to wait go to `waiting`. Returns whether
    /// there was another one.
    ///
    /// One thread looks the calls up and applies the macros, depth first, as in rustc. What a call made is read at once if it
    /// may say something about the next call. Everything else is collected and then read by all workers (see [`rounds`]).
    fn calls(&mut self, waiting: &mut Vec<Open>, force: bool, crew: &dyn Crew) -> Result<bool, Left> {
        let mut progress = false;
        let (mut unread, mut size): (Vec<(Open, Raw)>, usize) = (Vec::new(), 0);
        loop {
            while size < MOST
                && let Some(mut open) = self.next.pop()
            {
                self.effort.tries += 1;
                let Some(what) = self.make(&mut open, force)? else {
                    waiting.push(open);
                    continue;
                };
                progress = true;
                let piece = match what {
                    Makes::Piece(piece) => piece,
                    // With `force`, a call may fail because of what is not there yet, so each one counts for the next.
                    Makes::Text(raw) if !force && self.is_quiet(&raw) => {
                        self.names.pass(open.expansion);
                        size += raw.tokens.len();
                        unread.push((open, *raw));
                        continue;
                    }
                    Makes::Text(raw) => self.read(raw.tokens, raw.slot, raw.call.spot, &raw.call, raw.by)?,
                };
                self.take_from(&open, piece)?;
            }
            if unread.is_empty() {
                return Ok(progress);
            }
            size = 0;
            let (opens, raw): (Vec<Open>, Vec<Raw>) = std::mem::take(&mut unread).into_iter().unzip();
            let pieces = self.read_raw(&raw, crew, |_, _| {})?;
            self.effort.rounds += 1;
            let first = self.next.len();
            for (open, piece) in opens.iter().zip(pieces) {
                let calls = self.next.len();
                self.take_from(open, piece)?;
                self.next[calls..].reverse();
            }
            // The calls of the first one come first, so they stand last.
            self.next[first..].reverse();
        }
    }

    /// Takes in what a call made.
    fn take_from(&mut self, open: &Open, piece: Piece) -> Result<(), Left> {
        self.last = open.expansion;
        self.take(piece, open.expansion, self.parts[open.part as usize].depth + 1)
    }

    /// A call that nobody wrote, for what the compiler adds. What it writes can name what stands in `home`.
    fn of_compiler(&mut self, home: ModuleId) -> Expansion {
        let origin = Origin { parent: Expansion::ROOT, how: None, home: Home::Module(home), is_local_inside: false };
        let data = ExpansionData { call: Context::ROOT, edition: self.rules.edition };
        self.names.contexts.add_expansion(data, origin)
    }

    /// Takes a piece in. Its calls are next.
    fn take(&mut self, piece: Piece, expansion: Expansion, depth: u32) -> Result<(), Left> {
        if let Some(wrong) = piece.wrong.first() {
            return Err(Left::Wrong(wrong.clone()));
        }
        for &(gate, context) in &piece.gates {
            self.allow(gate, context)?;
        }
        while let Some(file) = self.files.list.get(self.checked) {
            self.checked += 1;
            for (gate, _) in file.clone().tree.gates.iter().filter(|(gate, _)| !gate.is_late()) {
                self.allow(*gate, Context::ROOT)?;
            }
        }
        for &(text, ends) in &piece.mixed {
            // Only macros that are no `macro_rules!` make a difference here.
            let [first, last] = ends.map(|context| self.names.contexts.hygiene.of_macros(context));
            if first != last && !self.is_sure(text, ends) {
                return Err(Left::Unknown("a place in two macros".to_owned()));
            }
        }
        self.define(&piece)?;
        let passed = self.names.rules_behind(expansion).filter(|_| expansion != Expansion::ROOT);
        let first = self.names.take(&piece, expansion);
        if passed.is_some() && passed != self.names.rules_behind(expansion) {
            // `is_quiet` was wrong, so other calls may have got the wrong macro.
            return Err(Left::Unknown("a macro that nobody expected".to_owned()));
        }
        self.names.world.taken(expansion, first, &piece, &self.names.contexts);
        let part = self.parts.len() as u32;
        if let Some(Expansion(first)) = first {
            let open = |call| Open { expansion: Expansion(first + call), part, call, found: None };
            let is_derive = |call: &u32| matches!(piece.calls[*call as usize].what, Called::Derive { .. });
            let all = 0..piece.calls.len() as u32;
            // Derives stand last and come first.
            self.next.extend(all.clone().rev().filter(|call| !is_derive(call)).map(open));
            self.next.extend(all.rev().filter(is_derive).map(open));
        }
        self.parts.push(Part { number: part, piece, expansion, depth, first_call: first.map_or(0, |first| first.0) });
        Ok(())
    }

    /// Whether the crate may use something unstable, or the macro that wrote it.
    fn allow(&mut self, gate: Gate, context: Context) -> Result<(), Left> {
        let Names { world, contexts, .. } = &mut self.names;
        let by = contexts.hygiene.without_last(context).and_then(|(_, by, _)| self.allowed.get(&by));
        let is_allowed = gate.is_allowed(|gate| {
            let feature = gate.feature();
            world.has_feature(&feature) || by.is_some_and(|allowed| allowed.contains(&world.words().add(&feature)))
        });
        if is_allowed { Ok(()) } else { Err(Left::Gate(gate)) }
    }

    /// Whether [`both`] says for certain who wrote something with these ends in this text. What the last macro wrote itself
    /// stands for no `$x`.
    fn is_sure(&self, text: u32, [first, last]: [Context; 2]) -> bool {
        let by = if text & MADE == 0 { Expansion::ROOT } else { self.made(text).by };
        let is_own = |context| {
            let last = self.names.contexts.hygiene.without_last(context);
            last.map_or(Expansion::ROOT, |(_, last, _)| last) == by
        };
        first == last || is_own(if first == Context::ROOT { last } else { first })
    }

    /// Whether everything counts that is known about who wrote a call of this macro. Else it is only what
    /// [`Hygiene::of_macros`](crate::hygiene::Hygiene::of_macros) says.
    pub fn needs_writer(&self, of_macro: Def) -> bool {
        !matches!(self.known.get(&of_macro), Some(Known { does: Does::Rules(rules), .. })
            if rules.transparency == Transparency::SemiOpaque)
    }

    /// Reads the rules of the macros in a piece.
    fn define(&mut self, piece: &Piece) -> Result<(), Left> {
        for defined in &piece.macros {
            let does = if let Some((name, helpers)) = &defined.builtin {
                self.names.world.declare(defined.def, *name, helpers);
                Does::of(self.names.world.words().text(*name))
            } else {
                let held = self.hold(defined.text);
                let definition = Definition {
                    tokens: self.input(&held, defined.text).tokens,
                    from: defined.tokens.start,
                    to: defined.tokens.end,
                    edition: defined.edition,
                    is_macro_rules: defined.is_macro_rules,
                    transparency: defined.transparency,
                };
                let rules = define(definition, &self.names.contexts.hygiene).map_err(Left::Definition)?;
                for &(gate, _) in &rules.gates {
                    self.allow(gate, Context::ROOT)?;
                }
                Does::Rules(Arc::new(rules))
            };
            let &piece::Defined { def, edition, is_local_inside, ref allows, .. } = defined;
            self.known.insert(def, Known { does, edition, is_local_inside, allows: allows.as_slice().into() });
        }
        Ok(())
    }

    // Texts.

    fn hold(&self, text: u32) -> Held {
        self.ground().hold(text)
    }

    fn made(&self, text: u32) -> &Made {
        &self.made[(text & !MADE) as usize]
    }

    fn input<'t>(&'t self, held: &'t Held, text: u32) -> Input<'t> {
        input(&self.made, &self.output, held, text)
    }

    /// Adds something that was parsed. Returns its number.
    fn add(&mut self, tokens: Tokens, tree: Tree, by: Expansion, file: u32) -> Result<u32, Left> {
        let first_node = self.files.add_nodes(tree.nodes.len()).ok_or(Left::TooLarge)?;
        self.made.push(Made { tokens, tree, first_node, by, file });
        Ok(MADE | (self.made.len() as u32 - 1))
    }

    /// What the derives of the compiler made, one [`plain`] text for each call. `name` says what to write for `$crate`.
    pub fn derived(&mut self, name: impl Fn(&W, Def) -> String) -> Vec<String> {
        let (made, names) = (&self.made, &mut self.names);
        let texts = self.derived.iter().map(|&text| {
            let Tokens::Made(tokens) = &made[(text & !MADE) as usize].tokens else { unreachable!("a derive made it") };
            let on = self.output.view(tokens.clone(), Texts::All(&self.files.texts));
            plain(on, |token| {
                let krate = names.dollar_crate(on.marks[token as usize].context());
                name(&names.world, krate)
            })
        });
        texts.collect()
    }

    /// What is written at the token of a node, see [`Input::first_node`].
    pub fn text_of(&self, node: u32) -> &str {
        let (tokens, token) = self.token_of(node);
        tokens.text(token)
    }

    /// The text that a node belongs to, and its token there.
    fn token_of(&self, node: u32) -> (View<'_>, u32) {
        let token = |first: u32, nodes: &[Node]| Some(nodes.get(node.checked_sub(first)? as usize)?.token);
        // Both lists are in the order of the numbers, and a text without nodes has the number of the next one.
        let file = self.files.list.partition_point(|file| file.first_node <= node).checked_sub(1);
        if let Some(file) = file.map(|at| &self.files.list[at])
            && let Some(token) = token(file.first_node, &file.tree.nodes)
        {
            return (file.input().tokens, token);
        }
        let made = self.made.partition_point(|made| made.first_node <= node) - 1;
        let made = &self.made[made];
        let tokens = match &made.tokens {
            Tokens::File(file) => self.files.list[*file as usize].input().tokens,
            Tokens::Made(range) => self.output.view(range.clone(), Texts::All(&self.files.texts)),
        };
        (tokens, token(made.first_node, &made.tree.nodes).expect("each node belongs to a text"))
    }

    /// The file where the outermost call of a text stands.
    fn file_of(&self, text: u32) -> u32 {
        if text & MADE == 0 { text } else { self.made(text).file }
    }

    /// Walks over a part of a text that takes the place of `site`.
    fn walk(
        &mut self,
        text: u32,
        site: &Call,
        in_attribute: bool,
        walk: impl FnOnce(&mut Walk, &Input) -> Parsed<()>,
    ) -> Result<Piece, Left> {
        let held = self.hold(text);
        let on = input(&self.made, &self.output, &held, text);
        let words = self.names.world.words();
        let walker = Walk::new(self.rules, words, &mut self.files, &self.marks, site.directory.clone());
        let mut walker = walker.at(site, in_attribute);
        walk(&mut walker, &on)?;
        Ok(walker.finish())
    }

    /// Parses tokens that a macro made, and walks over what they say.
    fn read(
        &mut self,
        tokens: Range<usize>,
        slot: Slot,
        spot: Spot,
        site: &Call,
        by: Expansion,
    ) -> Result<Piece, Left> {
        let text = self.parse(tokens, slot, site, by)?;
        let in_attribute = self.names.is_in_attribute(by);
        self.walk(text, site, in_attribute, |walk, on| read_made(walk, on, slot, spot))
    }

    fn parse(&mut self, tokens: Range<usize>, slot: Slot, site: &Call, by: Expansion) -> Result<u32, Left> {
        let tree = parse::made(self.output.view(tokens.clone(), Texts::All(&self.files.texts)), slot)?;
        self.allow_all(&tree, &tokens)?;
        self.add(Tokens::Made(tokens), tree, by, self.file_of(site.input))
    }

    /// Looks for unstable syntax in what a call made.
    fn allow_all(&mut self, tree: &Tree, tokens: &Range<usize>) -> Result<(), Left> {
        for &(gate, token) in tree.gates.iter().filter(|(gate, _)| !gate.is_late()) {
            let writer = self.output.view(tokens.clone(), Texts::All(&self.files.texts)).writer(token);
            self.allow(gate, writer)?;
        }
        Ok(())
    }

    // Calls.

    /// Expands a call, if that is possible now.
    fn make(&mut self, open: &mut Open, force: bool) -> Result<Option<Makes>, Left> {
        self.last = open.expansion;
        let Part { ref piece, expansion: parent, depth, .. } = self.parts[open.part as usize];
        let call = piece.calls[open.call as usize].clone();
        let how = call.how();
        let def = match open.found {
            Some(def) => def,
            None => {
                let path = piece.list(&call.path);
                let derives: Vec<Vec<Ident>> = match &call.what {
                    Called::Attribute { derives, .. } => {
                        let paths = &piece.paths[derives.start as usize..derives.end as usize];
                        paths.iter().map(|path| piece.list(path).to_vec()).collect()
                    }
                    _ => Vec::new(),
                };
                let found = self.names.resolve_macro(open.expansion, open.expansion, path, how, &derives, force);
                match found {
                    Answer::NotYet => return Ok(None),
                    Answer::Nothing => return Err(Left::NoMacro(shown(self.names.world.words(), path))),
                    Answer::Found(def) => def,
                }
            }
        };
        let known = self.known(def)?;
        if open.found.is_none() {
            open.found = Some(def);
            let site = self.site_of(&call, def)?;
            self.begin(open.expansion, def, &known, how, parent, site);
            if matches!(call.what, Called::Bang { .. })
                && let [Ident { name: Name::INCLUDE, .. }] = piece_of(&self.parts, open).list(&call.path)
            {
                self.includes.insert(open.expansion);
            }
        }
        if depth >= self.deepest {
            return Err(Left::TooDeep);
        }
        let (tokens, slot) = match &known.does {
            Does::Nothing => return Ok(Some(Makes::Piece(self.again(&call, open.expansion)?))),
            Does::Rules(rules) => {
                let slot = call.spot.slot().ok_or_else(|| Left::Unknown("rules in this place".to_owned()))?;
                (self.apply(rules, open.expansion, &call)?, slot)
            }
            Does::Function => {
                let Crate { names: Names { world, contexts, .. }, files, output, .. } = self;
                let tokens = world.run(open.expansion, files, contexts, output)?;
                let slot = match call.spot {
                    // Unlike the attribute itself, a derive only makes items.
                    _ if how == Use::Derive => Slot::Items,
                    Spot::MaybeExpr => Slot::MaybeExpr,
                    spot => spot.slot().ok_or_else(|| Left::Unknown("a function in this place".to_owned()))?,
                };
                (tokens, slot)
            }
            Does::Compiler(native) => return Ok(self.compile(native, &call, open, force)?.map(Makes::Piece)),
        };
        let raw = Raw { by: open.expansion, call, tokens, slot, writer: Writer::Macro };
        Ok(Some(Makes::Text(Box::new(raw))))
    }

    /// The macro behind a name.
    fn known(&mut self, def: Def) -> Result<Known, Left> {
        if !matches!(def.kind, DefKind::Macro(_)) {
            let edition = self.rules.edition;
            return Ok(Known { does: Does::Nothing, edition, is_local_inside: false, allows: [].into() });
        }
        if let Some(known) = self.known.get(&def) {
            return Ok(known.clone());
        }
        let world = &mut self.names.world;
        let Loaded { what, edition, is_local_inside, allows } =
            world.load(def, &mut self.files, &mut self.names.contexts)?;
        let does = match what {
            What::Rules(rules) => Does::Rules(rules),
            What::Function => Does::Function,
            What::Compiler(name) => Does::of(world.words().text(name)),
        };
        let known = Known { does, edition, is_local_inside, allows };
        self.known.insert(def, known.clone());
        Ok(known)
    }

    /// Who wrote a call of this macro, and where it starts.
    fn site_of(&self, call: &Call, of_macro: Def) -> Result<(Context, u32), Left> {
        let (text, ends, first) = match call.what {
            Called::Bang { group } => {
                if let Some(&caller) = self.callers.get(&call.writers[0]) {
                    let last = self.names.contexts.hygiene.without_last(call.writers[0]);
                    return Ok((caller, last.map_or(NOWHERE, |(_, by, _)| self.site(by))));
                }
                let held = self.hold(call.input);
                let tokens = self.input(&held, call.input).tokens;
                let close = tokens.writer(tokens.partner(group));
                // The path has a place of its own first.
                let path = both(call.writers);
                let is_path = self.is_sure(call.input, call.writers);
                // Of two places in different contexts, only one counts.
                let first = if path == both([path, close]) { call.first } else { group };
                let first = if call.writers[0] == call.writers[1] { tokens.starts[first as usize] } else { NOWHERE };
                (call.input, if is_path { [path, close] } else { call.writers }, first)
            }
            Called::Attribute { text, token, .. } => {
                let held = self.hold(text);
                let tokens = self.input(&held, text).tokens;
                let kind = |at: u32| tokens.list[at as usize].kind;
                // `::` and `unsafe(` can stand in front of the path, and a group around all if it came as `$x`.
                let mut first = token - u32::from(token > 0 && kind(token - 1) == Kind::PathSep);
                if first > 1 && kind(first - 1) == Kind::OpenParen && kind(first - 2) == Kind::Ident {
                    first -= 2;
                }
                let mut open = first;
                while open > 0 && kind(open - 1) == Kind::OpenGroup {
                    open -= 1;
                }
                let ends = if open == 0 || kind(open - 1) != Kind::OpenBracket {
                    // It is one of those in `cfg_attr`.
                    [first; 2]
                } else {
                    open -= 1;
                    [if kind(open - 1) == Kind::Bang { open - 2 } else { open - 1 }, tokens.partner(open)]
                };
                let writers = ends.map(|at| tokens.writer(at));
                let is_one = writers[0] == writers[1];
                (text, writers, if is_one { tokens.starts[ends[0] as usize] } else { NOWHERE })
            }
            Called::Derive { .. } => (call.input, call.writers, NOWHERE),
        };
        let is_same = || {
            let [first, last] = ends.map(|context| self.names.contexts.hygiene.of_macros(context));
            first == last && !self.needs_writer(of_macro)
        };
        if self.is_sure(text, ends) || is_same() {
            Ok((both(ends), first))
        } else {
            Err(Left::Unknown("a call in two macros".to_owned()))
        }
    }

    fn site(&self, by: Expansion) -> u32 {
        self.sites.get(by.0 as usize).copied().unwrap_or(NOWHERE)
    }

    /// The file and the byte in it where somebody wrote the outermost of the calls that led to this one. `None` if that is
    /// in no file.
    ///
    /// After `expansion_cause` in `rustc_span/src/hygiene.rs` at 6f5af70d5 (MIT or Apache-2.0).
    fn cause(&self, mut by: Expansion) -> Option<(&File, u32)> {
        let mut site = NOWHERE;
        // An included file has places of its own.
        while by != Expansion::ROOT && !self.includes.contains(&by) {
            site = self.site(by);
            let hygiene = &self.names.contexts.hygiene;
            by = hygiene.without_last(hygiene.call_of(by)).map_or(Expansion::ROOT, |(_, outer, _)| outer);
        }
        self.files.at(site)
    }

    /// Notes what an expansion is one of, before it writes anything.
    fn begin(
        &mut self,
        expansion: Expansion,
        def: Def,
        known: &Known,
        how: Use,
        parent: Expansion,
        (call, start): (Context, u32),
    ) {
        let number = expansion.0 as usize;
        if self.sites.len() <= number {
            self.sites.resize(number + 1, NOWHERE);
        }
        self.sites[number] = start;
        let is_macro = !matches!(known.does, Does::Nothing);
        let home = if is_macro { Home::Macro(def) } else { Home::Module(ModuleId::ROOT) };
        let how = if how == Use::Mark { Use::Attribute } else { how };
        let origin = Origin { parent, how: Some(how), home, is_local_inside: known.is_local_inside };
        self.names.contexts.set(expansion, ExpansionData { call, edition: known.edition }, origin);
        if !known.allows.is_empty() {
            self.allowed.insert(expansion, known.allows.clone());
        }
    }

    /// The same node once more, now that its first attribute is known to be no macro, or has done its work.
    fn again(&mut self, call: &Call, by: Expansion) -> Result<Piece, Left> {
        self.again_with(call, by, [None; 2])
    }

    /// The same with other texts before and behind the node.
    fn again_with(&mut self, call: &Call, by: Expansion, [before, behind]: [Option<u32>; 2]) -> Result<Piece, Left> {
        let Called::Attribute { text, token, node, .. } = call.what else {
            return Err(Left::Unknown("a call of something that is no macro".to_owned()));
        };
        if call.spot == Spot::Crate {
            return Err(Left::Unknown("an attribute of the crate".to_owned()));
        }
        self.marks.insert((text, token));
        let in_attribute = self.names.is_in_attribute(by);
        let mut piece = Piece::default();
        for text in [before.map(Some), Some(None), behind.map(Some)].into_iter().flatten() {
            let number = text.unwrap_or(call.input);
            let held = self.hold(number);
            let on = input(&self.made, &self.output, &held, number);
            let words = self.names.world.words();
            let walker = Walk::new(self.rules, words, &mut self.files, &self.marks, call.directory.clone());
            let mut walker = walker.at(call, in_attribute).after(piece);
            match text {
                None => walker.one(&on, node, call.spot)?,
                Some(_) => walker.made(&on, call.spot)?,
            }
            piece = walker.finish();
        }
        Ok(piece)
    }

    /// Applies the rules of a macro. Returns where the result is.
    fn apply(&mut self, rules: &Macro, expansion: Expansion, call: &Call) -> Result<Range<usize>, Left> {
        let &Called::Bang { group } = &call.what else {
            return Err(Left::Unknown("rules for attributes".to_owned()));
        };
        let held = self.hold(call.input);
        let tokens = input(&self.made, &self.output, &held, call.input).tokens;
        let to = tokens.partner(group);
        self.expander.read(macros::Call { tokens, from: group + 1, to, edition: self.rules.edition });
        let Crate { files, output, names, expander, .. } = self;
        let texts = Texts::All(&files.texts);
        let made = expander.expand(rules, texts, expansion, &mut names.contexts.hygiene, output).map_err(Left::Miss)?;
        let world = &mut names.world;
        let mut is_allowed = |gate: Gate| gate.is_allowed(|gate| world.has_feature(&gate.feature()));
        if let Some(&(gate, _)) = expander.gates.iter().find(|(gate, _)| !is_allowed(*gate)) {
            return Err(Left::Gate(gate));
        }
        Ok(made.tokens)
    }

    /// Adds some of the tokens of a text to the output, as they are.
    fn copy(&mut self, text: u32, tokens: Range<u32>) {
        if text & MADE != 0
            && let Tokens::Made(all) = &self.made(text).tokens
        {
            let first = all.start;
            return self.output.tokens.repeat(first + tokens.start as usize..first + tokens.end as usize);
        }
        let held = self.hold(text);
        let file = held.file.as_deref().expect("nothing else is left");
        let view = file.tokens.view_in(Texts::One(file.base, &file.text));
        for at in tokens {
            let mark = macros::mark_of(view, at, self.rules.edition);
            self.output.tokens.push(view.list[at as usize], view.starts[at as usize], mark);
        }
    }
}

fn piece_of<'p>(parts: &'p [Part], open: &Open) -> &'p Piece {
    &parts[open.part as usize].piece
}

fn input<'t>(made: &'t [Made], output: &'t Output, held: &'t Held, text: u32) -> Input<'t> {
    let file = |file: &'t File| -> View<'t> { file.tokens.view_in(Texts::One(file.base, &file.text)) };
    if text & MADE == 0 {
        return held.file.as_deref().expect("it was asked for").input();
    }
    let Made { tokens, tree, first_node, .. } = &made[(text & !MADE) as usize];
    let tokens = match tokens {
        Tokens::File(_) => file(held.file.as_deref().expect("it was asked for")),
        Tokens::Made(range) => output.view(range.clone(), Texts::All(&held.texts)),
    };
    Input { tokens, nodes: &tree.nodes, number: text, first_node: *first_node }
}

fn shown(words: &Words, path: &[Ident]) -> String {
    path.iter().map(|ident| words.text(ident.name)).collect::<Vec<_>>().join("::")
}

#[cfg(test)]
mod tests;
