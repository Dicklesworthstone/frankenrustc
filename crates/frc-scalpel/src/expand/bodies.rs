//! What the names in signatures and bodies mean, once the crate is expanded (plan §9.11).
//!
//! The walk goes through the files, and where a call stood, through what it made. It tells [`Scopes`] where a scope starts and
//! ends, what is bound there, and each path. A piece knows which of its nodes a condition took away and which became a
//! call, so nothing is decided twice.
//!
//! The order and the rules are those of `rustc_resolve/src/late.rs` at 6f5af70d5 (MIT or Apache-2.0).

use std::collections::HashMap;

use super::units::{Chunk, Done, Unit};
use super::whole::{At, Settled, Whole, is_name, may_differ, name_of, number, parts};
use super::{Literal, Others, Part};
use crate::lex::Edition;
use crate::macros::bare;
use crate::names::{
    Around, Def, DefKind, Fault, Few, Ident, Lifetime, Lifetimes, ModuleId, Name, Names, PathUse, Resolved, Scope,
    Scopes, Space,
};
use crate::parse::{Stop, Why};
use crate::piece::{Fate, Grown, Input};
use crate::token::{Fragment, Kind, Word};
use crate::tree::{
    ASYNC, CONST, ELSE, GEN, GLOB, GLOBAL, LOADED, MUT, NAMED, NESTED, Node, NodeKind, OF_TRAIT, PIN, REF, REF_MUT,
    SEGMENTS, SHORT, TRY, TURBOFISH, TYPED, children,
};

/// What [`Crate::bodies`] finds. A node is given by its number in the crate, see [`Input::first_node`].
#[derive(Default, PartialEq, Eq, Debug)]
pub struct Meanings {
    /// What each path, each parameter and each name in a pattern stands for, in the order of the walk. A new variable has the
    /// number of its node. For `self` without a type there are two: the variable, and `Self`.
    pub paths: Vec<(u32, Resolved)>,
    /// The loop or block that each `break 'a` and `continue 'a` means.
    pub jumps: Vec<(u32, Option<u32>)>,
    /// What each lifetime stands for, each one that is a parameter, and each one that a reference or the path of a type
    /// leaves out. A path has one for each. Those that an expression leaves out are not here.
    pub lifetimes: Vec<(u32, Lifetime)>,
    /// The node that each parameter belongs to that nobody wrote.
    pub hidden: Vec<u32>,
    /// What is wrong with the lifetimes.
    pub faults: Vec<Fault>,
    /// For each `a.b()` and each path whose last name is a value that is found by its type: the traits in scope that have
    /// something of this name, as a place in [`Meanings::lists`]. They are in the order of the walk, a call before what is
    /// in it.
    pub traits: Vec<(u32, u32)>,
    pub lists: Vec<Vec<Def>>,
    /// All items, also those in bodies, and each one behind the one around it.
    pub items: Vec<Item>,
    /// Each `impl` type, closure and `async` block, and each constant that is an argument, a length or the value of a
    /// variant. They are definitions without a name. Their parent is the item or the member around them. The constants of a
    /// pattern type have none.
    pub unnamed: Vec<Item>,
    /// Each constant that is an argument and does not look like a constant: a name in `<…>`, or an argument of a function
    /// such as `_mm_shuffle_epi32`. They are definitions too, but rustc makes them only after it has looked up all names.
    pub later: Vec<Item>,
}

/// An item, or a member of a trait or `impl`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Item {
    pub(super) part: u32,
    pub(super) text: u32,
    pub(super) node: u32,
    /// The trait, `impl` or `extern` block that it stands in, as a place in [`Meanings::items`].
    pub parent: Option<u32>,
}

/// The unstable features that change what a name can mean.
#[derive(Clone, Copy)]
pub(super) struct Features {
    non_lifetime_binders: bool,
    generic_const_parameter_types: bool,
    const_params_of_any_type: bool,
    generic_const_exprs: bool,
    generic_const_args: bool,
    never_patterns: bool,
}

/// A constant that is no item.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Constant {
    /// `a = 1` in an enum. It sees no parameters.
    Discriminant,
    /// `const { … }` and the like. It sees all of them.
    Free,
    /// The value of a `const` or `static` that is no member.
    Item,
    /// The length of an array, or a generic argument. It sees them if it is nothing but a name.
    Argument,
    /// The length in `[a; b]`. There, types are only warned about.
    Repeated,
}

/// A generic parameter with its name.
type Param<'a> = (At<'a>, Ident);

/// The part of a signature behind its parameters, and the node that the parameters belong to that nobody wrote.
#[derive(Clone, Copy)]
struct Outside<'i, 'a> {
    owner: u32,
    inputs: &'i [At<'a>],
    output: Option<(&'i Input<'a>, usize)>,
}

/// What is known about the type of `self`.
struct OfSelf {
    /// How often it was named up to now.
    seen: u32,
    /// The lifetimes of the references to it.
    lifetimes: Few,
}

pub(super) struct Bodies<'a, 'n, W> {
    scopes: Scopes<'n, W>,
    whole: Whole<'a>,
    /// The one that the walk is in.
    part: &'a Part,
    features: Features,
    found: Meanings,
    /// The names of a path. Nothing else uses it than the function that asks for its meaning.
    words: Vec<Ident>,
    /// Whether this is in a struct, enum or union. The defaults of its parameters cannot use `Self`.
    in_type: bool,
    /// Whether a pattern belongs to the parameters of a function.
    in_params: bool,
    /// The number of the last `macro_rules!` that counts here.
    last_macro: Option<u32>,
    /// A name that Scalpel cannot compare with others.
    unknown: Option<Stop>,
    lifetimes: Lifetimes,
    /// How many lifetimes each type and trait of the crate has, and for a type in a trait, how many that trait has. The
    /// second one is for other crates.
    counts: &'n HashMap<Def, u32>,
    other_counts: HashMap<Def, u32>,
    /// What the `impl` is for, if that is a struct or the like and nothing else.
    own_type: Option<Def>,
    /// The type of `self` that the walk is in.
    of_self: Option<OfSelf>,
    /// `'_`.
    underscore: Name,
    /// The item around the members that come now.
    parent: Option<u32>,
    /// The module of the last [`Unit`].
    module: ModuleId,
}

/// What is done with a node that is there.
type Inside<'f, 'a, 'n, W> = dyn FnMut(&mut Bodies<'a, 'n, W>, &Input<'a>, usize) + 'f;

impl Features {
    pub fn of(world: &mut impl Others) -> Features {
        let mut has = |name| world.has_feature(name);
        Features {
            non_lifetime_binders: has("non_lifetime_binders"),
            generic_const_parameter_types: has("generic_const_parameter_types"),
            const_params_of_any_type: has("min_adt_const_params") || has("adt_const_params"),
            generic_const_exprs: has("generic_const_exprs"),
            generic_const_args: has("gca_min_const_items") || has("gca_adts"),
            never_patterns: has("never_patterns"),
        }
    }
}

/// The first part of this kind.
fn part_of(on: &Input, node: usize, kind: NodeKind) -> Option<usize> {
    children(on.nodes, node).find(|&child| on.kind(child) == kind)
}

/// The arguments of the last name of a path.
fn last_arguments(on: &Input, path: usize) -> Option<usize> {
    if on.nodes[path].has(SEGMENTS) {
        let last = parts(on, path).last().expect("there are at least two names");
        parts(on, last).next()
    } else {
        parts(on, path).next()
    }
}

/// How a name in a pattern is bound: whether that is without `ref` and `mut`, and a number for each way.
fn mode_of(flags: u16) -> (bool, u8) {
    let has = |flag: u16| u8::from(flags & flag != 0);
    let by_ref = has(REF) * (1 + has(REF_MUT) + 2 * has(PIN));
    (flags & (REF | MUT) == 0, by_ref * 2 + has(MUT))
}

impl<'a, 'n, W: Others> Bodies<'a, 'n, W> {
    /// `part` is any one.
    pub fn new(
        names: &'n mut Names<W>,
        whole: Whole<'a>,
        part: &'a Part,
        features: Features,
        counts: &'n HashMap<Def, u32>,
    ) -> Self {
        let underscore = names.world.words().add("'_");
        Bodies {
            scopes: Scopes::new(names),
            whole,
            part,
            features,
            found: Meanings::default(),
            words: Vec::new(),
            in_type: false,
            in_params: false,
            last_macro: None,
            unknown: None,
            lifetimes: Lifetimes::default(),
            counts,
            other_counts: HashMap::new(),
            own_type: None,
            of_self: None,
            underscore,
            parent: None,
            module: ModuleId::ROOT,
        }
    }

    /// Walks over some units. Nothing that came before them counts.
    pub fn units(&mut self, units: &[Unit<'a>]) -> Chunk {
        for &Unit { what, module, last_macro } in units {
            if self.module != module {
                if self.module != ModuleId::ROOT {
                    self.scopes.close();
                }
                if module != ModuleId::ROOT {
                    self.scopes.open(Scope::Module(module));
                }
                self.module = module;
            }
            let (Settled::Node(At { part, .. }) | Settled::Other(part, _)) = what;
            self.part = part;
            self.last_macro(last_macro);
            match what {
                // What stands in it has units of its own.
                Settled::Node(at) if at.kind() == NodeKind::Mod => self.add_item(&at.on, at.node),
                Settled::Node(at) => self.item(&at.on, at.node),
                Settled::Other(_, grown) => self.other(grown),
            }
        }
        let Lifetimes { hidden, faults, .. } = &mut self.lifetimes;
        let found = std::mem::take(&mut self.found);
        Chunk {
            found: Meanings { hidden: std::mem::take(hidden), faults: std::mem::take(faults), ..found },
            complaints: self.scopes.names.complaints(),
            unknown: self.unknown.take(),
        }
    }

    /// Ends the walk of a worker.
    pub fn done(self, chunks: Vec<(usize, Chunk)>) -> Done {
        Done { chunks, lists: self.scopes.into_traits() }
    }

    // Where the walk is.

    /// Goes to all that a call of this part made.
    fn call_of(&mut self, call: u32, inside: &mut Inside<'_, 'a, 'n, W>) {
        if let Some(part) = self.whole.made_by(self.part, call) {
            self.in_part(part, |this| this.grown(inside));
        }
    }

    /// Goes to all that stands in the place of a call.
    fn grown(&mut self, inside: &mut Inside<'_, 'a, 'n, W>) {
        for grown in &self.part.piece.grown {
            match *grown {
                Grown::Nodes { text, ref nodes } => {
                    let on = &self.whole.input(text);
                    let mut next = nodes.start;
                    while next < nodes.end {
                        self.each(on, next, inside);
                        next += on.nodes[next].size as usize;
                    }
                }
                Grown::Call(call) => self.call_of(call, inside),
                ref other => self.other(other),
            }
        }
    }

    /// Goes to what a macro of the compiler made that is no node.
    fn other(&mut self, grown: &'a Grown) {
        match *grown {
            Grown::Nodes { .. } | Grown::Call(_) | Grown::Assembly => {}
            Grown::Value(ref value) => self.scopes.names.world.literal(Literal::Value(value)),
            Grown::Format(ref pieces) => self.scopes.names.world.literal(Literal::Format(pieces)),
            Grown::Constant { text, node } => self.constant(&self.whole.input(text), node, Constant::Free),
            Grown::Symbol { text, node } => {
                self.scope(Scope::Symbol, |this| this.path(&this.whole.input(text), node, PathUse::Value));
            }
            Grown::Opaque { text, ref nodes } => {
                for &node in nodes {
                    self.ask(&self.whole.input(text), node, PathUse::Opaque);
                }
            }
        }
    }

    fn in_part(&mut self, part: &'a Part, inside: impl FnOnce(&mut Self)) {
        let outside = std::mem::replace(&mut self.part, part);
        inside(self);
        self.part = outside;
    }

    /// Goes to a node if it is there, and else to what stands in its place.
    fn each(&mut self, on: &Input<'a>, node: usize, inside: &mut Inside<'_, 'a, 'n, W>) {
        let fate = if may_differ(on, node) { self.part.piece.fate(number(on, node)) } else { None };
        match fate {
            None | Some(Fate::Open) => inside(self, on, node),
            Some(Fate::Gone) => {}
            Some(Fate::Call(call)) => self.call_of(call, inside),
        }
    }

    /// All that is there of some nodes.
    fn list(&mut self, on: &Input<'a>, nodes: impl Iterator<Item = usize>) -> Vec<At<'a>> {
        let mut found = Vec::new();
        for node in nodes {
            self.each(on, node, &mut |this, on, node| found.push(At { on: *on, node, part: this.part }));
        }
        found
    }

    /// Goes to a node of [`Bodies::list`].
    fn at(&mut self, at: &At<'a>, inside: impl FnOnce(&mut Self, &Input<'a>, usize)) {
        self.in_part(at.part, |this| inside(this, &at.on, at.node));
    }

    fn scope(&mut self, scope: Scope, inside: impl FnOnce(&mut Self)) {
        self.scopes.open(scope);
        inside(self);
        self.scopes.close();
    }

    fn around(&mut self, around: Around, inside: impl FnOnce(&mut Self)) {
        let before = self.lifetimes.open(around);
        inside(self);
        self.lifetimes.close(before);
    }

    /// What is left out is found later, as in a body.
    fn inferred(&mut self, inside: impl FnOnce(&mut Self)) {
        self.around(Around::Same { lifetime: Lifetime::Inferred, in_paths: true }, inside);
    }

    fn last_macro(&mut self, number: Option<u32>) {
        if self.last_macro != number {
            self.last_macro = number;
            self.scopes.last_macro(number);
        }
    }

    // Names.

    fn ident(&mut self, on: &Input<'a>, token: u32) -> Ident {
        let name = match on.tokens.list[token as usize].word() {
            Word::DollarCrate => Name::DOLLAR_CRATE,
            word => {
                if word == Word::Unicode {
                    // Two spellings of it can be the same name.
                    self.unknown.get_or_insert(Stop { why: Why::Unknown, token });
                }
                self.scopes.names.world.words().add(bare(on.tokens.text(token)))
            }
        };
        Ident { name, context: on.context(token) }
    }

    /// The name of a label or lifetime, which starts with `'`.
    fn label(&mut self, on: &Input<'a>, label: usize) -> Ident {
        let token = on.nodes[label].token;
        let text = on.tokens.text(token);
        let name = bare(text);
        let context = self.ident(on, token).context;
        let words = self.scopes.names.world.words();
        let name = if text.len() == name.len() + 1 { words.add(text) } else { words.add(&format!("'{name}")) };
        Ident { name, context }
    }

    // Lifetimes.

    /// The name of a lifetime as it counts for others.
    fn name_of_lifetime(&mut self, on: &Input<'a>, node: usize) -> Ident {
        let Ident { name, context } = self.label(on, node);
        Ident { name, context: self.scopes.names.contexts.hygiene.of_macros(context) }
    }

    fn lifetime(&mut self, on: &Input<'a>, node: usize) -> Lifetime {
        let found = match bare(on.tokens.text(on.nodes[node].token)) {
            // `'r#static` is the same.
            "static" => self.lifetimes.used(Lifetime::Static),
            "_" => self.lifetimes.left_out(self.underscore),
            _ => {
                let name = self.name_of_lifetime(on, node);
                self.lifetimes.named(name)
            }
        };
        self.found.lifetimes.push((number(on, node), found));
        found
    }

    fn lifetimes_in(&mut self, on: &Input<'a>, node: usize) {
        for lifetime in parts(on, node).filter(|&part| on.kind(part) == NodeKind::Lifetime) {
            self.lifetime(on, lifetime);
        }
    }

    /// The lifetime of a reference, which is its first part or left out.
    fn lifetime_of_reference(&mut self, on: &Input<'a>, node: usize) -> Lifetime {
        if let Some(lifetime) = parts(on, node).next().filter(|&part| on.kind(part) == NodeKind::Lifetime) {
            return self.lifetime(on, lifetime);
        }
        let found = self.lifetimes.left_out(self.underscore);
        self.found.lifetimes.push((number(on, node), found));
        found
    }

    /// The lifetimes that the path of a type or trait leaves out. They belong to the name that `found` is, or to the trait
    /// that it stands in. `arguments` are those of a name, which is given by its place from the end.
    fn lifetimes_of_path(
        &mut self,
        on: &Input<'a>,
        node: usize,
        found: Resolved,
        arguments: impl FnOnce(usize) -> Option<usize>,
    ) {
        use DefKind::*;
        if !matches!(found.def.kind, Struct | Union | Enum | Alias | Trait | MemberType) {
            return;
        }
        let world = &mut self.scopes.names.world;
        let count = match self.counts.get(&found.def) {
            Some(&count) => count,
            None => *self.other_counts.entry(found.def).or_insert_with(|| world.lifetimes(found.def)),
        };
        if count == 0 {
            return;
        }
        let place = found.left as usize + usize::from(found.def.kind == MemberType);
        let has_own = arguments(place).is_some_and(|arguments| {
            on.kind(arguments) != NodeKind::Args
                || parts(on, arguments).any(|argument| on.kind(argument) == NodeKind::Lifetime)
        });
        if !has_own {
            let all = &mut self.found.lifetimes;
            self.lifetimes.left_out_in_path(self.underscore, count, |found| all.push((number(on, node), found)));
        }
    }

    /// Notes what the path of a type stands for, if it is in the type of `self`.
    fn sees_type(&mut self, found: Resolved) {
        if let Some(of_self) = &mut self.of_self {
            let is_self = matches!(found.def.kind, DefKind::SelfParam | DefKind::SelfType);
            of_self.seen += u32::from(found.left == 0 && (is_self || self.own_type == Some(found.def)));
        }
    }

    fn found(&mut self, on: &Input<'a>, node: usize, found: Resolved) {
        self.found.paths.push((number(on, node), found));
    }

    /// Adds the names of a path to the list.
    fn add_words(&mut self, on: &Input<'a>, path: usize) {
        let node = on.nodes[path];
        if node.has(GLOBAL) {
            self.words.push(Ident { name: Name::ROOT, context: on.context(node.token - 1) });
        }
        if node.has(SEGMENTS) {
            for segment in children(on.nodes, path).filter(|&child| on.kind(child) == NodeKind::Segment) {
                let name = self.ident(on, on.nodes[segment].token);
                self.words.push(name);
            }
        } else {
            for at in 0..u32::from(node.count) {
                let name = self.ident(on, node.token + 2 * at);
                self.words.push(name);
            }
        }
    }

    /// Asks what a path means, but not what stands in it.
    fn ask(&mut self, on: &Input<'a>, node: usize, how: PathUse) -> Resolved {
        self.words.clear();
        let found = if on.kind(node) == NodeKind::QPath {
            let mut paths = parts(on, node).skip(1);
            let mut of_trait = 0;
            if on.nodes[node].has(OF_TRAIT) {
                self.add_words(on, paths.next().expect("the flag says that it is there"));
                of_trait = self.words.len();
            }
            self.add_words(on, paths.next().expect("a type has a path behind it"));
            self.scopes.path_of_type(&self.words, of_trait, how)
        } else {
            self.add_words(on, node);
            self.scopes.path(&self.words, how)
        };
        self.found(on, node, found);
        if found.left > 0 && matches!(how, PathUse::Value | PathUse::Pattern | PathUse::TuplePattern) {
            let name = *self.words.last().expect("a path has a name");
            self.traits(on, node, name);
        }
        if matches!(how, PathUse::Type | PathUse::Trait | PathUse::Bound) {
            self.lifetimes_of_path(on, node, found, |place| name_of(on, node, place)?.1);
        }
        found
    }

    fn traits(&mut self, on: &Input<'a>, node: usize, name: Ident) {
        let list = self.scopes.traits(name);
        self.found.traits.push((number(on, node), list));
    }

    fn path(&mut self, on: &Input<'a>, node: usize, how: PathUse) {
        self.ask(on, node, how);
        self.in_path(on, node);
    }

    /// The types and constants in a path.
    fn in_path(&mut self, on: &Input<'a>, node: usize) {
        let Some(size @ 2..) = Some(on.nodes[node].size) else { return };
        debug_assert!(size > 1);
        if on.kind(node) == NodeKind::QPath {
            let mut all = parts(on, node);
            self.ty(on, all.next().expect("it starts with a type"));
            all.for_each(|path| self.in_path(on, path));
        } else if on.nodes[node].has(SEGMENTS) {
            for segment in parts(on, node) {
                parts(on, segment).for_each(|arguments| self.arguments(on, arguments));
            }
        } else {
            parts(on, node).for_each(|arguments| self.arguments(on, arguments));
        }
    }

    /// `<…>`, `(…) -> …` or `(..)` behind a name.
    fn arguments(&mut self, on: &Input<'a>, node: usize) {
        if on.kind(node) == NodeKind::ParenArgs {
            return self.arguments_of_function(on, node);
        }
        for child in parts(on, node) {
            match on.kind(child) {
                NodeKind::Lifetime => drop(self.lifetime(on, child)),
                NodeKind::ConstArg => self.constant_in(on, child, Constant::Argument),
                NodeKind::AssocArg => self.constraint(on, child),
                _ => self.each(on, child, &mut |this, on, node| {
                    if is_name(on, node) {
                        let name = this.ident(on, on.nodes[node].token);
                        let found = this.scopes.argument(name);
                        if found.def.kind.is_value() && found.left == 0 {
                            let here = this.here(on, node);
                            this.found.later.push(here);
                        }
                        this.found(on, node, found);
                        this.lifetimes_of_path(on, node, found, |_| None);
                        this.sees_type(found);
                    } else {
                        this.this_type(on, node);
                    }
                }),
            }
        }
    }

    /// `(u8) -> u8` in `Fn(u8) -> u8`.
    fn arguments_of_function(&mut self, on: &Input<'a>, node: usize) {
        let is_output = |&part: &usize| on.kind(part) == NodeKind::Output;
        let output = parts(on, node).find(is_output).map(|output| (on, output));
        let inputs = self.list(on, parts(on, node).filter(|part| !is_output(part)));
        match self.lifetimes.bound() {
            Some(owner) => {
                let outside = Outside { owner, inputs: &inputs, output };
                self.around(Around::New { owner, in_paths: true }, |this| this.types_outside(outside));
            }
            // It is no bound, which is wrong.
            None => {
                inputs.iter().for_each(|at| self.type_of_input(at));
                output.into_iter().for_each(|(on, output)| self.types_in(on, output));
            }
        }
    }

    /// `Item = u8` or `Item: Copy`.
    fn constraint(&mut self, on: &Input<'a>, node: usize) {
        for part in parts(on, node) {
            match on.kind(part) {
                NodeKind::Args | NodeKind::ParenArgs | NodeKind::ElidedArgs => {
                    self.around(Around::Refused, |this| this.arguments(on, part));
                }
                NodeKind::ConstArg => self.constant_in(on, part, Constant::Argument),
                NodeKind::Bounds => self.bounds(on, part),
                _ => self.ty(on, part),
            }
        }
    }

    // Types.

    fn ty(&mut self, on: &Input<'a>, node: usize) {
        self.each(on, node, &mut |this, on, node| this.this_type(on, node));
    }

    fn types_in(&mut self, on: &Input<'a>, node: usize) {
        parts(on, node).filter(|&part| on.kind(part) != NodeKind::Lifetime).for_each(|ty| self.ty(on, ty));
    }

    fn this_type(&mut self, on: &Input<'a>, node: usize) {
        match on.kind(node) {
            NodeKind::Path | NodeKind::QPath => {
                let last = if on.kind(node) == NodeKind::Path { Some(node) } else { parts(on, node).last() };
                let arguments = last.and_then(|last| last_arguments(on, last));
                let mut is_trait = false;
                if arguments.is_none_or(|arguments| on.kind(arguments) != NodeKind::ElidedArgs) {
                    let found = self.ask(on, node, PathUse::Type);
                    if on.kind(node) == NodeKind::Path {
                        self.sees_type(found);
                        is_trait = found.left == 0 && matches!(found.def.kind, DefKind::Trait | DefKind::TraitAlias);
                    }
                }
                if is_trait {
                    // It is a `dyn` that somebody left out.
                    let around = Around::Params { owner: number(on, node), is_bound: true };
                    self.around(around, |this| this.in_path(on, node));
                } else {
                    self.in_path(on, node);
                }
            }
            NodeKind::RefType => {
                let lifetime = self.lifetime_of_reference(on, node);
                let before = self.of_self.as_ref().map(|of_self| of_self.seen);
                self.types_in(on, node);
                if let Some(of_self) = self.of_self.as_mut().filter(|of_self| Some(of_self.seen) != before) {
                    of_self.lifetimes.add(lifetime);
                }
            }
            NodeKind::ArrayType => {
                let mut all = parts(on, node);
                self.ty(on, all.next().expect("it has a type"));
                self.constant(on, all.next().expect("it has a length"), Constant::Argument);
            }
            NodeKind::FnType => {
                self.binder(on, node, false, |this| {
                    let inputs = &this.inputs(on, node);
                    let output = part_of(on, node, NodeKind::Output).map(|output| (on, output));
                    let outside = Outside { owner: number(on, node), inputs, output };
                    this.signature(outside, false, false);
                });
            }
            NodeKind::ImplType => {
                self.add_unnamed(on, node);
                self.around(Around::ImplType, |this| this.bounds(on, node));
            }
            NodeKind::DynType => self.bounds(on, node),
            NodeKind::UnsafeBinder => self.binder(on, node, false, |this| {
                this.around(Around::Refused, |this| {
                    let is_type = |&part: &usize| on.kind(part) != NodeKind::Binder;
                    parts(on, node).filter(is_type).for_each(|ty| this.ty(on, ty));
                });
            }),
            NodeKind::Internal => self.internal_type(on, node),
            NodeKind::NeverType | NodeKind::InferType | NodeKind::VariadicType => {}
            _ => self.types_in(on, node),
        }
    }

    /// `k#name(…)` as a type.
    fn internal_type(&mut self, on: &Input<'a>, node: usize) {
        let mut all = parts(on, node);
        let first = all.next().expect("something stands in it");
        match bare(on.tokens.text(on.nodes[node].token)) {
            "gca" => {
                self.constant_scope([true; 2], false, |this| this.expr(on, first));
            }
            // The names behind the type are those of fields.
            "field_of" => self.ty(on, first),
            _ => {
                self.ty(on, first);
                all.for_each(|pattern| self.type_pattern(on, pattern));
            }
        }
    }

    /// The pattern in `k#pattern_type`.
    fn type_pattern(&mut self, on: &Input<'a>, node: usize) {
        match on.kind(node) {
            NodeKind::RangePat => {
                let parent = self.parent.take();
                parts(on, node).for_each(|end| self.constant(on, end, Constant::Argument));
                self.parent = parent;
            }
            _ => parts(on, node).for_each(|part| self.type_pattern(on, part)),
        }
    }

    fn bounds(&mut self, on: &Input<'a>, node: usize) {
        for bound in parts(on, node) {
            match on.kind(bound) {
                NodeKind::TraitBound => self.binder(on, bound, true, |this| {
                    let path = part_of(on, bound, NodeKind::Path).expect("a bound has a path");
                    this.path(on, path, PathUse::Bound);
                }),
                NodeKind::UseBound => {
                    for part in parts(on, bound) {
                        if on.kind(part) == NodeKind::Lifetime {
                            self.lifetime(on, part);
                        } else {
                            let name = self.ident(on, on.nodes[part].token);
                            let found = self.scopes.captured(name);
                            self.found(on, part, found);
                            self.in_path(on, part);
                        }
                    }
                }
                NodeKind::Lifetime => drop(self.lifetime(on, bound)),
                _ => {}
            }
        }
    }

    // Parameters.

    /// The parameters between the brackets of a node.
    fn params_in(&mut self, on: &Input<'a>, node: Option<usize>) -> Vec<Param<'a>> {
        let Some(node) = node else { return Vec::new() };
        let all = self.list(on, parts(on, node));
        all.into_iter().map(|at| (at, self.ident(&at.on, at.on.nodes[at.node].token))).collect()
    }

    /// Binds generic parameters. Those of a `for<…>` count only with a feature.
    fn bind_params(&mut self, params: &[Param<'a>], is_binder: bool) {
        for (at, name) in params {
            let (is_type, kind) = match at.on.kind(at.node) {
                NodeKind::TypeParam => (true, DefKind::TypeParam),
                NodeKind::ConstParam => (false, DefKind::ConstantParam),
                _ => continue,
            };
            let counts = !is_binder || is_type && self.features.non_lifetime_binders;
            let def = if counts { Def { kind, number: number(&at.on, at.node) } } else { Def::ERROR };
            let def = self.scopes.param(*name, is_type, def);
            self.found(&at.on, at.node, Resolved { def, left: 0 });
        }
    }

    /// Binds those of the parameters that are lifetimes. They belong to a node, which may be a bound.
    fn lifetime_params(&mut self, owner: u32, is_bound: bool, params: &[Param<'a>], inside: impl FnOnce(&mut Self)) {
        self.around(Around::Params { owner, is_bound }, |this| {
            for (at, _) in params.iter().filter(|(at, _)| at.on.kind(at.node) == NodeKind::LifetimeParam) {
                let name = this.name_of_lifetime(&at.on, at.node);
                let text = bare(at.on.tokens.text(at.on.nodes[at.node].token));
                let node = number(&at.on, at.node);
                let found = this.lifetimes.param(name, text, node);
                this.found.lifetimes.push((node, found));
            }
            inside(this);
        });
    }

    /// Something that can start with `for<…>`.
    fn binder(&mut self, on: &Input<'a>, node: usize, is_bound: bool, inside: impl FnOnce(&mut Self)) {
        let params = self.params_in(on, part_of(on, node, NodeKind::Binder));
        self.binder_of(number(on, node), is_bound, &params, |this| {
            this.parts_of_params(&params, false);
            inside(this);
        });
    }

    fn binder_of(&mut self, owner: u32, is_bound: bool, params: &[Param<'a>], inside: impl FnOnce(&mut Self)) {
        self.lifetime_params(owner, is_bound, params, |this| {
            if params.iter().all(|(at, _)| at.on.kind(at.node) == NodeKind::LifetimeParam) {
                return inside(this);
            }
            this.scope(Scope::Plain, |this| {
                this.bind_params(params, true);
                inside(this);
            });
        });
    }

    /// The bounds, types and defaults of parameters.
    fn parts_of_params(&mut self, params: &[Param<'a>], in_type: bool) {
        if !params.is_empty() {
            self.around(Around::Refused, |this| this.all_parts_of_params(params, in_type));
        }
    }

    fn all_parts_of_params(&mut self, params: &[Param<'a>], in_type: bool) {
        for (index, (at, _)) in params.iter().enumerate() {
            // Neither this parameter nor one after it is known yet. Of two with the same name, the second one is an error.
            let coming = params[index..].iter().filter(|(coming, name)| {
                coming.on.kind(coming.node) != NodeKind::LifetimeParam
                    && params[..index].iter().all(|(_, known)| known != name)
            });
            self.at(at, |this, on, node| match on.kind(node) {
                NodeKind::TypeParam => {
                    for part in parts(on, node) {
                        if on.kind(part) == NodeKind::Bounds {
                            this.bounds(on, part);
                        } else {
                            this.too_early(coming.clone(), true, in_type, |this| this.ty(on, part));
                        }
                    }
                }
                NodeKind::ConstParam => {
                    let mut all = parts(on, node);
                    let ty = all.next().expect("it has a type");
                    if this.features.generic_const_parameter_types {
                        this.too_early(coming.clone(), false, in_type, |this| this.ty(on, ty));
                    } else {
                        this.type_of_param(on, ty);
                    }
                    if let Some(default) = all.next() {
                        let inside = |this: &mut Self| this.constant_in(on, default, Constant::Argument);
                        this.too_early(coming, true, in_type, inside);
                    }
                }
                _ => this.lifetimes_in(on, node),
            });
        }
    }

    fn too_early<'p>(
        &mut self,
        params: impl Iterator<Item = &'p Param<'a>>,
        is_default: bool,
        in_type: bool,
        inside: impl FnOnce(&mut Self),
    ) where
        'a: 'p,
    {
        self.scope(Scope::TooEarly { is_default }, |this| {
            for (at, name) in params {
                this.scopes.too_early(name.name, at.on.kind(at.node) == NodeKind::TypeParam);
            }
            if in_type {
                this.scopes.too_early(Name::SELF_TYPE, true);
            }
            inside(this);
        });
    }

    /// The type of a constant parameter.
    fn type_of_param(&mut self, on: &Input<'a>, ty: usize) {
        if self.features.generic_const_parameter_types {
            return self.ty(on, ty);
        }
        let scope = Scope::ParamType { sees_self: self.features.const_params_of_any_type };
        self.scope(scope, |this| this.around(Around::ParamType, |this| this.ty(on, ty)));
    }

    /// What an item says about its parameters: in `<…>`, and behind each `where`.
    fn generics(&mut self, on: &Input<'a>, node: usize, params: &[Param<'a>]) {
        self.parts_of_params(params, self.in_type);
        for clause in children(on.nodes, node).filter(|&child| on.kind(child) == NodeKind::Where) {
            for predicate in parts(on, clause) {
                self.each(on, predicate, &mut |this, on, node| {
                    this.around(Around::Refused, |this| match on.kind(node) {
                        NodeKind::WhereType => this.predicate(on, node),
                        // The node is the first lifetime itself.
                        _ => {
                            this.lifetime(on, node);
                            this.lifetimes_in(on, node);
                        }
                    });
                });
            }
        }
    }

    fn predicate(&mut self, on: &Input<'a>, node: usize) {
        self.binder(on, node, false, |this| {
            for part in parts(on, node) {
                match on.kind(part) {
                    NodeKind::Binder => {}
                    NodeKind::Bounds => this.bounds(on, part),
                    _ => this.ty(on, part),
                }
            }
        });
    }

    // Constants.

    /// Whether generic parameters may stand in a constant that is an argument.
    fn may_have_params(&self, on: &Input<'a>, node: usize) -> bool {
        let at = At { on: *on, node, part: self.part };
        self.features.generic_const_exprs || self.features.generic_const_args || self.whole.only_name(at).is_some()
    }

    /// The constant in a [`NodeKind::ConstArg`].
    fn constant_in(&mut self, on: &Input<'a>, node: usize, constant: Constant) {
        self.constant(on, parts(on, node).next().expect("a constant has a value"), constant);
    }

    fn constant(&mut self, on: &Input<'a>, node: usize, constant: Constant) {
        if matches!(constant, Constant::Argument | Constant::Repeated | Constant::Discriminant) {
            self.add_unnamed(on, node);
        }
        let sees = match constant {
            Constant::Discriminant => [false; 2],
            Constant::Free | Constant::Item => [true; 2],
            _ if self.may_have_params(on, node) => [true; 2],
            Constant::Argument => [false; 2],
            Constant::Repeated => [false, true],
        };
        self.constant_scope(sees, constant == Constant::Item, |this| this.expr(on, node));
    }

    fn constant_scope(&mut self, sees: [bool; 2], is_item: bool, inside: impl FnOnce(&mut Self)) {
        let of_self = self.of_self.take();
        self.scope(Scope::Constant { sees, is_item }, |this| {
            if sees[0] {
                this.inferred(inside);
            } else {
                this.around(Around::Constant, |this| this.inferred(inside));
            }
        });
        self.of_self = of_self;
    }

    // Items.

    /// Goes to the items in a node that stand behind another one.
    fn items_in(&mut self, on: &Input<'a>, node: usize, before: usize, inside: &mut Inside<'_, 'a, 'n, W>) {
        for child in children(on.nodes, node).filter(|&child| child > before) {
            if on.kind(child).is_item() || on.kind(child) == NodeKind::MacroCall {
                self.each(on, child, inside);
            }
        }
    }

    fn def(on: &Input<'a>, node: usize, kind: DefKind) -> Def {
        Def { kind, number: number(on, node) }
    }

    /// An item with its parameters.
    fn item_of(&mut self, on: &Input<'a>, node: usize, scope: Scope, inside: impl FnOnce(&mut Self, &[Param<'a>])) {
        let params = self.params_in(on, part_of(on, node, NodeKind::Generics));
        self.lifetime_params(number(on, node), false, &params, |this| {
            this.scope(scope, |this| {
                this.bind_params(&params, false);
                inside(this, &params);
            });
        });
    }

    /// An item of a module or block.
    fn item(&mut self, on: &Input<'a>, node: usize) {
        if matches!(on.kind(node), NodeKind::Attr | NodeKind::Doc) {
            return;
        }
        let outside = self.parent.take();
        let number = self.found.items.len() as u32;
        self.add_item(on, node);
        self.parent = Some(number);
        self.around(Around::Item, |this| this.item_inside(on, node));
        self.parent = outside;
    }

    fn here(&self, on: &Input<'a>, node: usize) -> Item {
        Item { part: self.part.number, text: on.number, node: node as u32, parent: self.parent }
    }

    fn add_item(&mut self, on: &Input<'a>, node: usize) {
        self.found.items.push(self.here(on, node));
    }

    fn add_unnamed(&mut self, on: &Input<'a>, node: usize) {
        self.found.unnamed.push(self.here(on, node));
    }

    fn item_inside(&mut self, on: &Input<'a>, node: usize) {
        let kind = on.kind(node);
        match kind {
            NodeKind::TypeAlias => self.item_of(on, node, Scope::Item, |this, params| this.alias(on, node, params)),
            NodeKind::Fn => self.function(on, node, Scope::Item, false, |_| ()),
            NodeKind::Enum | NodeKind::Struct | NodeKind::Union => {
                let before = std::mem::replace(&mut self.in_type, true);
                self.item_of(on, node, Scope::Item, |this, params| {
                    this.scopes.own_type(Self::def(on, node, DefKind::SelfType));
                    this.generics(on, node, params);
                    for part in parts(on, node) {
                        match on.kind(part) {
                            NodeKind::Field => this.field(on, part),
                            NodeKind::Variant => this.each(on, part, &mut |this, on, node| this.variant(on, node)),
                            _ => {}
                        }
                    }
                });
                self.in_type = before;
            }
            NodeKind::Impl => self.implementation(on, node),
            NodeKind::Trait => {
                self.restriction(on, node);
                self.item_of(on, node, Scope::Item, |this, params| {
                    this.scopes.own_type(Self::def(on, node, DefKind::SelfParam));
                    this.generics(on, node, params);
                    part_of(on, node, NodeKind::Bounds).into_iter().for_each(|bounds| this.bounds(on, bounds));
                    this.items_in(on, node, node, &mut |this, on, node| this.member(on, node, false));
                });
            }
            NodeKind::TraitAlias => self.item_of(on, node, Scope::Item, |this, params| {
                this.scopes.own_type(Self::def(on, node, DefKind::SelfParam));
                this.generics(on, node, params);
                part_of(on, node, NodeKind::Bounds).into_iter().for_each(|bounds| this.bounds(on, bounds));
            }),
            NodeKind::Mod => self.module(on, node),
            NodeKind::Static => self.scope(Scope::Item, |this| this.value(on, node, Constant::Item)),
            NodeKind::Const => self.item_of(on, node, Scope::Item, |this, params| {
                this.generics(on, node, params);
                this.value(on, node, Constant::Item);
            }),
            NodeKind::ConstItem => self.scope(Scope::Item, |this| {
                this.constant_scope([true; 2], false, |this| {
                    let block = part_of(on, node, NodeKind::Block).expect("it has a block");
                    this.block(on, block);
                });
            }),
            NodeKind::Use => {
                let tree = part_of(on, node, NodeKind::UseTree).expect("an import has a tree");
                self.import(on, tree);
            }
            NodeKind::ForeignMod => self.items_in(on, node, node, &mut |this, on, node| this.foreign_item(on, node)),
            NodeKind::MacroRules => self.last_macro(Some(number(on, node))),
            _ => {}
        }
    }

    fn module(&mut self, on: &Input<'a>, node: usize) {
        let number = number(on, node);
        let module = self.scopes.names.known_module(Self::def(on, node, DefKind::Module));
        let before = self.last_macro;
        self.scope(Scope::Module(module.expect("the crate is expanded")), |this| {
            let item: &mut Inside<'_, 'a, 'n, W> = &mut |this, on, node| this.item(on, node);
            if on.nodes[node].has(LOADED) {
                this.items_in(on, node, node, item);
            } else {
                let file = this.whole.files.known_module(number).expect("the crate is expanded");
                this.items_in(&file.input(), 0, 0, item);
            }
        });
        if self.part.piece.fate(number) != Some(Fate::Open) {
            self.last_macro(before);
        }
    }

    /// The type and the value of a `const` or `static`.
    fn value(&mut self, on: &Input<'a>, node: usize, constant: Constant) {
        let mut all = parts(on, node)
            .filter(|&part| !matches!(on.kind(part), NodeKind::Visibility | NodeKind::Generics | NodeKind::Where));
        let ty = all.next().expect("it has a type");
        if constant == Constant::Item {
            self.around(Around::Same { lifetime: Lifetime::Static, in_paths: true }, |this| this.ty(on, ty));
        } else {
            // It is a member, whose parts are all in the same place.
            self.ty(on, ty);
        }
        if let Some(value) = all.next() {
            self.constant(on, value, constant);
        }
    }

    fn alias(&mut self, on: &Input<'a>, node: usize, params: &[Param<'a>]) {
        self.generics(on, node, params);
        for part in parts(on, node) {
            match on.kind(part) {
                NodeKind::Visibility | NodeKind::Generics | NodeKind::Where => {}
                NodeKind::Bounds => self.bounds(on, part),
                _ => self.ty(on, part),
            }
        }
    }

    fn restriction(&mut self, on: &Input<'a>, node: usize) {
        if let Some(restriction) = part_of(on, node, NodeKind::Restriction) {
            let path = parts(on, restriction).next().expect("it has a path");
            self.ask(on, path, PathUse::Module);
        }
    }

    fn field(&mut self, on: &Input<'a>, node: usize) {
        self.each(on, node, &mut |this, on, node| {
            this.restriction(on, node);
            let mut all =
                parts(on, node).filter(|&part| !matches!(on.kind(part), NodeKind::Visibility | NodeKind::Restriction));
            this.ty(on, all.next().expect("a field has a type"));
            if let Some(value) = all.next() {
                this.constant(on, value, Constant::Free);
            }
        });
    }

    fn variant(&mut self, on: &Input<'a>, node: usize) {
        for part in parts(on, node) {
            match on.kind(part) {
                NodeKind::Visibility => {}
                NodeKind::Field => self.field(on, part),
                _ => self.constant(on, part, Constant::Discriminant),
            }
        }
    }

    fn implementation(&mut self, on: &Input<'a>, node: usize) {
        self.item_of(on, node, Scope::Item, |this, params| {
            let around = Around::New { owner: number(on, node), in_paths: false };
            this.around(around, |this| this.implementation_inside(on, node, params));
        });
    }

    fn implementation_inside(&mut self, on: &Input<'a>, node: usize, params: &[Param<'a>]) {
        // In the path of the trait, `Self` means nothing.
        self.scopes.own_type(Def { kind: DefKind::SelfParam, number: 0 });
        let is_header =
            |&part: &usize| !matches!(on.kind(part), NodeKind::Visibility | NodeKind::Generics | NodeKind::Where);
        let mut header = parts(on, node).filter(is_header);
        let of_trait = on.nodes[node].has(OF_TRAIT).then(|| header.next().expect("the flag says so"));
        match of_trait {
            Some(of_trait) => {
                let found = self.ask(on, of_trait, PathUse::Trait);
                self.scopes.start_members(Some(found.def));
            }
            None => self.scopes.start_members(None),
        }
        self.scopes.own_type(Self::def(on, node, DefKind::SelfType));
        if let Some(of_trait) = of_trait {
            self.in_path(on, of_trait);
        }
        let ty = header.next().expect("it has a type");
        let first = self.found.paths.len();
        self.ty(on, ty);
        let own_type = self.whole.one([At { on: *on, node: ty, part: self.part }].into_iter()).and_then(|(at, _)| {
            let &(node, found) = self.found.paths.get(first)?;
            let is_type = matches!(found.def.kind, DefKind::Struct | DefKind::Union | DefKind::Enum)
                || found.def.kind == DefKind::Primitive;
            let is_path = at.on.kind(at.node) == NodeKind::Path && number(&at.on, at.node) == node;
            (is_path && is_type && found.left == 0).then_some(found.def)
        });
        self.generics(on, node, params);
        self.scopes.own_type(Self::def(on, node, DefKind::SelfConstructor));
        let outside = std::mem::replace(&mut self.own_type, own_type);
        // The type can be a call too.
        self.items_in(on, node, ty, &mut |this, on, node| this.member(on, node, of_trait.is_some()));
        self.own_type = outside;
        self.scopes.end_members();
    }

    /// A member of an `impl` or trait.
    fn member(&mut self, on: &Input<'a>, node: usize, is_of_trait: bool) {
        self.add_item(on, node);
        let kind = match on.kind(node) {
            NodeKind::Const => DefKind::MemberConstant,
            NodeKind::TypeAlias => DefKind::MemberType,
            _ => DefKind::MemberFunction,
        };
        let name = |this: &mut Self| {
            if !is_of_trait {
                return;
            }
            let mut name = this.ident(on, on.nodes[node].token);
            // `fn drop(&pin mut self)` is another function than `fn drop(&mut self)`.
            let is_pinned = |param: usize| {
                on.nodes[param].flags & (REF | PIN | MUT) == REF | PIN | MUT && parts(on, param).next().is_none()
            };
            let first = || part_of(on, node, NodeKind::SelfParam);
            if kind == DefKind::MemberFunction
                && on.tokens.text(on.nodes[node].token) == "drop"
                && first().is_some_and(is_pinned)
            {
                name.name = this.scopes.names.world.words().add("pin_drop");
            }
            if let Some(def) = this.scopes.member(name, kind).filter(|&def| def != Def::ERROR) {
                this.found(on, node, Resolved { def, left: 0 });
            }
        };
        match on.kind(node) {
            NodeKind::Fn => self.function(on, node, Scope::Member, false, name),
            NodeKind::Const => self.item_of(on, node, Scope::Member, |this, params| {
                name(this);
                this.around(Around::Same { lifetime: Lifetime::Static, in_paths: false }, |this| {
                    this.generics(on, node, params);
                    this.value(on, node, Constant::Free);
                });
            }),
            _ => self.item_of(on, node, Scope::Member, |this, params| {
                name(this);
                this.around(Around::Refused, |this| this.alias(on, node, params));
            }),
        }
    }

    fn foreign_item(&mut self, on: &Input<'a>, node: usize) {
        self.add_item(on, node);
        match on.kind(node) {
            NodeKind::Fn => self.function(on, node, Scope::Item, true, |_| ()),
            NodeKind::TypeAlias => self.item_of(on, node, Scope::Item, |this, params| this.alias(on, node, params)),
            _ => self.scope(Scope::Item, |this| {
                let mut all = parts(on, node).filter(|&part| on.kind(part) != NodeKind::Visibility);
                this.ty(on, all.next().expect("it has a type"));
                // A value is wrong here, but its names are looked up.
                all.for_each(|value| this.expr(on, value));
            }),
        }
    }

    fn import(&mut self, on: &Input<'a>, tree: usize) {
        let node = on.nodes[tree];
        let Some(path) = part_of(on, tree, NodeKind::Path) else {
            if node.has(NESTED) && !node.has(GLOBAL) {
                parts(on, tree).for_each(|tree| self.import(on, tree));
            }
            return;
        };
        let name = self.ident(on, on.nodes[path].token);
        let is_old = || self.scopes.names.contexts.hygiene.edition(name.context) == Edition::E2015;
        if on.nodes[path].has(GLOBAL) || name.name.is_path_word() || is_old() {
            return;
        }
        let is_alone = on.nodes[path].count == 1 && !node.has(GLOB | NESTED);
        self.scopes.import(name, if is_alone { &[Space::Types, Space::Values] } else { &[Space::Types] });
    }

    // Functions.

    /// `first` is done when the parameters are known.
    fn function(&mut self, on: &Input<'a>, node: usize, scope: Scope, is_foreign: bool, first: impl FnOnce(&mut Self)) {
        let inputs = self.inputs(on, node);
        let (constants, inputs): (Vec<_>, Vec<_>) = inputs.into_iter().partition(is_constant);
        self.item_of(on, node, scope, |this, params| {
            for at in &constants {
                let pattern = parts(&at.on, at.node).next().expect("it has a name");
                let name = this.ident(&at.on, at.on.nodes[pattern].token);
                let def = Self::def(&at.on, at.node, DefKind::ConstantParam);
                let def = this.scopes.param(name, false, def);
                this.found(&at.on, at.node, Resolved { def, left: 0 });
            }
            first(this);
            let body = part_of(on, node, NodeKind::Block).filter(|_| !is_foreign);
            if body.is_some() {
                this.scopes.open(Scope::Function);
            }
            this.generics(on, node, params);
            for at in &constants {
                this.at(at, |this, on, node| {
                    let ty = parts(on, node).nth(1).expect("it has a type");
                    this.around(Around::Refused, |this| this.type_of_param(on, ty));
                });
            }
            let output = part_of(on, node, NodeKind::Output).map(|output| (on, output));
            let outside = Outside { owner: number(on, node), inputs: &inputs, output };
            this.signature(outside, body.is_some(), on.nodes[node].has(ASYNC | GEN));
            if let Some(body) = body {
                this.inferred(|this| this.block(on, body));
                this.scopes.close();
            }
        });
    }

    /// The parameters of a function that are no generic ones.
    fn inputs(&mut self, on: &Input<'a>, node: usize) -> Vec<At<'a>> {
        // rustc only complains about `self` in the wrong place when it is done with the names.
        let is_input = |&child: &usize| matches!(on.kind(child), NodeKind::Param | NodeKind::SelfParam);
        self.list(on, parts(on, node).filter(is_input))
    }

    /// The parameters and the result of a function. Without a body, the parameters have no names that count.
    fn signature(&mut self, outside: Outside<'_, 'a>, has_body: bool, is_async: bool) {
        // In an `async fn`, a path cannot hide that it has lifetimes.
        let around = Around::New { owner: outside.owner, in_paths: !(has_body && is_async) };
        self.around(around, |this| {
            if has_body {
                this.inferred(|this| this.names_of_inputs(outside.inputs));
            }
            this.types_outside(outside);
        });
    }

    fn names_of_inputs(&mut self, inputs: &[At<'a>]) {
        let before = std::mem::replace(&mut self.in_params, true);
        self.scopes.start_pattern();
        for at in inputs {
            self.at(at, |this, on, node| {
                if on.kind(node) == NodeKind::SelfParam {
                    // Behind `&`, `mut` belongs to the type.
                    let flags = on.nodes[node].flags;
                    let flags = if flags & REF != 0 { 0 } else { flags & MUT };
                    this.new_name(on, node, flags, false);
                } else if on.nodes[node].has(NAMED) {
                    this.pattern(on, parts(on, node).next().expect("the flag says that it is there"));
                }
            });
        }
        self.scopes.end_pattern();
        self.in_params = before;
    }

    fn type_of_input(&mut self, at: &At<'a>) {
        self.at(at, |this, on, node| match on.kind(node) {
            NodeKind::SelfParam if !on.nodes[node].has(TYPED) => {
                let lifetime = on.nodes[node].has(REF).then(|| this.lifetime_of_reference(on, node));
                let found = this.scopes.implicit_self();
                this.found(on, node, found);
                if let (Some(of_self), Some(lifetime)) = (&mut this.of_self, lifetime) {
                    of_self.lifetimes.add(lifetime);
                }
            }
            NodeKind::SelfParam => this.types_in(on, node),
            NodeKind::Param => {
                let has_pattern = on.nodes[node].has(NAMED);
                parts(on, node).skip(usize::from(has_pattern)).for_each(|ty| this.ty(on, ty));
            }
            // In `Fn(u8)`, an input is nothing but a type.
            _ => this.this_type(on, node),
        });
    }

    /// The types of a signature. What the output leaves out is the lifetime of `self`, or the only one that the inputs have.
    fn types_outside(&mut self, Outside { inputs, output, .. }: Outside<'_, 'a>) {
        let mut of_inputs = Few::Nothing;
        let mut of_self = Few::Nothing;
        for at in inputs {
            let start = self.lifetimes.start_input();
            if at.on.kind(at.node) == NodeKind::SelfParam {
                // Only the lifetimes of references to it count.
                let outside = self.of_self.replace(OfSelf { seen: 0, lifetimes: Few::Nothing });
                self.type_of_input(at);
                let seen = std::mem::replace(&mut self.of_self, outside);
                of_self = seen.map_or(Few::Nothing, |seen| seen.lifetimes);
                self.lifetimes.end_input(start);
                continue;
            }
            self.type_of_input(at);
            match self.lifetimes.end_input(start) {
                Few::Nothing => {}
                found => of_inputs = if of_inputs == Few::Nothing { found } else { Few::Many },
            }
        }
        let Some((on, output)) = output else { return };
        let around = match (of_self, of_inputs) {
            (Few::One(lifetime), _) | (Few::Nothing, Few::One(lifetime)) => Around::Same { lifetime, in_paths: true },
            _ => Around::Unclear,
        };
        self.around(around, |this| this.types_in(on, output));
    }

    // Blocks.

    fn block(&mut self, on: &Input<'a>, node: usize) {
        let module = self.scopes.names.blocks.get(&number(on, node)).copied();
        let before = self.last_macro;
        // In `try bikeshed u8 { … }`, a type comes first.
        let has_type = on.nodes[node].flags & (TRY | TYPED) == TRY | TYPED;
        self.scope(Scope::Block(module), |this| {
            let mut macros = 0;
            for statement in parts(on, node).skip(usize::from(has_type)) {
                this.each(on, statement, &mut |this, on, node| this.statement(on, node, &mut macros));
            }
            (0..macros).for_each(|_| this.scopes.close());
        });
        self.last_macro(before);
    }

    /// `macros` counts the scopes that this opens and that end with the block.
    fn statement(&mut self, on: &Input<'a>, node: usize, macros: &mut u32) {
        match on.kind(node) {
            NodeKind::Empty | NodeKind::Attr | NodeKind::Doc => {}
            NodeKind::LetStatement => {
                let has = |flag| on.nodes[node].has(flag);
                let mut all = parts(on, node);
                let pattern = all.next().expect("it has a pattern");
                if has(TYPED) {
                    self.ty(on, all.next().expect("the flag says that it is there"));
                }
                if let Some(value) = all.next() {
                    self.expr(on, value);
                }
                if has(ELSE) {
                    self.block(on, all.next().expect("the flag says that it is there"));
                }
                self.whole_pattern(on, pattern);
            }
            kind if kind.is_item() => {
                if matches!(kind, NodeKind::MacroRules | NodeKind::MacroDef) {
                    *macros += 1;
                    self.scopes.open(Scope::Rules(number(on, node)));
                }
                self.item(on, node);
            }
            _ => self.this_expr(on, node),
        }
    }

    /// Something in the scope of its label, if it has one.
    fn labeled(&mut self, on: &Input<'a>, node: usize, inside: impl FnOnce(&mut Self)) {
        let Some(label) = part_of(on, node, NodeKind::Label) else { return inside(self) };
        self.scope(Scope::Plain, |this| {
            let name = this.label(on, label);
            this.scopes.label(name, number(on, node));
            inside(this);
        });
    }

    // Patterns.

    /// A pattern whose names can be seen from its end on.
    fn whole_pattern(&mut self, on: &Input<'a>, node: usize) {
        let before = std::mem::replace(&mut self.in_params, false);
        self.scopes.start_pattern();
        self.pattern(on, node);
        self.scopes.end_pattern();
        self.in_params = before;
    }

    fn pattern(&mut self, on: &Input<'a>, node: usize) {
        self.each(on, node, &mut |this, on, node| this.this_pattern(on, node));
    }

    /// A name that may be new. The node starts with it, and these of its flags say how it is bound.
    fn new_name(&mut self, on: &Input<'a>, node: usize, flags: u16, has_pattern: bool) {
        let (is_plain, mode) = mode_of(flags);
        let name = self.ident(on, on.nodes[node].token);
        let new = number(on, node);
        let def = self.scopes.pattern_name(name, is_plain && !has_pattern, mode, new, self.in_params);
        self.found(on, node, Resolved { def, left: 0 });
    }

    fn this_pattern(&mut self, on: &Input<'a>, node: usize) {
        let kind = on.kind(node);
        match kind {
            NodeKind::IdentPat => {
                let inner = parts(on, node).next();
                self.new_name(on, node, on.nodes[node].flags, inner.is_some());
                inner.into_iter().for_each(|inner| self.pattern(on, inner));
            }
            NodeKind::Path | NodeKind::QPath => {
                let Node { token, flags, .. } = on.nodes[node];
                let first = token - u32::from(flags & GLOBAL != 0);
                let before = first.checked_sub(1).map(|before| on.tokens.list[before as usize]);
                // A `$a:expr` stays an expression, and is wrong here.
                let is_expr = before.is_some_and(|before| {
                    before.kind == Kind::OpenGroup && before.fragment().is_some_and(Fragment::is_expr)
                });
                self.path(on, node, if is_expr { PathUse::Value } else { PathUse::Pattern });
            }
            NodeKind::StructPat | NodeKind::TupleStructPat => {
                let mut all = parts(on, node);
                let path = all.next().expect("it starts with a path");
                self.path(on, path, if kind == NodeKind::StructPat { PathUse::Struct } else { PathUse::TuplePattern });
                all.for_each(|part| self.pattern(on, part));
            }
            NodeKind::FieldPat if on.nodes[node].has(SHORT) => self.new_name(on, node, on.nodes[node].flags, false),
            NodeKind::OrPat => {
                self.scopes.start_alternatives();
                let mut first = None;
                for part in parts(on, node) {
                    self.scopes.start_alternative();
                    self.pattern(on, part);
                    let is_never =
                        self.features.never_patterns && self.is_never(At { on: *on, node: part, part: self.part });
                    first = self.scopes.end_alternative(first, is_never);
                }
                self.scopes.end_alternatives();
            }
            NodeKind::GuardPat => {
                let mut all = parts(on, node);
                self.scopes.start_alternative();
                self.pattern(on, all.next().expect("it has a pattern"));
                self.scopes.open_guard();
                self.expr(on, all.next().expect("it has a condition"));
                self.scopes.close();
                self.scopes.end_alternatives();
            }
            NodeKind::RangePat => parts(on, node).for_each(|end| self.expr(on, end)),
            NodeKind::FieldPat | NodeKind::RefPat | NodeKind::ParenPat | NodeKind::TuplePat | NodeKind::SlicePat => {
                parts(on, node).for_each(|part| self.pattern(on, part));
            }
            // `k#deref(…)`.
            NodeKind::Internal => parts(on, node).for_each(|part| self.pattern(on, part)),
            NodeKind::WildPat | NodeKind::RestPat | NodeKind::NeverPat => {}
            _ => self.this_expr(on, node),
        }
    }

    /// Whether a pattern matches nothing, because `!` is in it.
    fn is_never(&self, at: At<'a>) -> bool {
        let Some((at, _)) = self.whole.one([at].into_iter()) else { return false };
        let is_never = |node| self.is_never(At { node, ..at });
        match at.on.kind(at.node) {
            NodeKind::NeverPat => true,
            NodeKind::OrPat => parts(&at.on, at.node).all(is_never),
            NodeKind::GuardPat => parts(&at.on, at.node).take(1).any(is_never),
            NodeKind::IdentPat | NodeKind::RefPat | NodeKind::ParenPat | NodeKind::TuplePat | NodeKind::SlicePat => {
                parts(&at.on, at.node).any(is_never)
            }
            NodeKind::FieldPat | NodeKind::StructPat | NodeKind::TupleStructPat | NodeKind::Internal => {
                parts(&at.on, at.node).any(is_never)
            }
            _ => false,
        }
    }

    // Expressions.

    fn expr(&mut self, on: &Input<'a>, node: usize) {
        self.each(on, node, &mut |this, on, node| this.this_expr(on, node));
    }

    fn exprs_in(&mut self, on: &Input<'a>, node: usize) {
        parts(on, node).for_each(|part| self.expr(on, part));
    }

    fn this_expr(&mut self, on: &Input<'a>, node: usize) {
        let mut all = parts(on, node);
        let mut next = || all.next().expect("the tree says that it is there");
        match on.kind(node) {
            NodeKind::Literal => {
                self.scopes.names.world.literal(Literal::Token(on.tokens, on.nodes[node].token));
            }
            NodeKind::Underscore => {}
            NodeKind::Path | NodeKind::QPath => self.path(on, node, PathUse::Value),
            NodeKind::Block => self.block_expr(on, node),
            NodeKind::StructLiteral => {
                self.path(on, next(), PathUse::Struct);
                for part in all {
                    if on.kind(part) == NodeKind::FieldValue {
                        self.each(on, part, &mut |this, on, node| this.field_value(on, node));
                    } else {
                        self.expr(on, part);
                    }
                }
            }
            NodeKind::Break | NodeKind::Continue => {
                if let Some(label) = part_of(on, node, NodeKind::Label) {
                    let name = self.label(on, label);
                    let found = self.scopes.find_label(name);
                    self.found.jumps.push((number(on, node), found));
                }
                self.exprs_in(on, node);
            }
            NodeKind::Let => {
                let (pattern, value) = (next(), next());
                self.expr(on, value);
                self.whole_pattern(on, pattern);
            }
            NodeKind::If => {
                let (condition, then) = (next(), next());
                self.scope(Scope::Plain, |this| {
                    this.expr(on, condition);
                    this.block(on, then);
                });
                all.for_each(|otherwise| self.expr(on, otherwise));
            }
            NodeKind::Loop => self.labeled(on, node, |this| this.block(on, next())),
            NodeKind::While => {
                let (condition, body) = (next(), next());
                self.labeled(on, node, |this| {
                    this.scope(Scope::Plain, |this| {
                        this.expr(on, condition);
                        this.block(on, body);
                    });
                });
            }
            NodeKind::For => {
                let (pattern, values, body) = (next(), next(), next());
                self.expr(on, values);
                self.scope(Scope::Plain, |this| {
                    this.whole_pattern(on, pattern);
                    this.labeled(on, node, |this| this.block(on, body));
                });
            }
            NodeKind::Match => {
                self.expr(on, next());
                all.for_each(|arm| self.each(on, arm, &mut |this, on, node| this.arm(on, node)));
            }
            NodeKind::Closure => self.closure(on, node),
            NodeKind::Repeat => {
                self.expr(on, next());
                self.constant(on, next(), Constant::Repeated);
            }
            NodeKind::Call => self.call(on, node),
            NodeKind::MethodCall => {
                let name = self.ident(on, on.nodes[node].token);
                self.traits(on, node, name);
                self.expr(on, next());
                if on.nodes[node].has(TURBOFISH) {
                    self.arguments(on, next());
                }
                all.for_each(|input| self.expr(on, input));
            }
            NodeKind::Cast => {
                self.expr(on, next());
                self.ty(on, next());
            }
            NodeKind::Internal => {
                let first = next();
                if bare(on.tokens.text(on.nodes[node].token)) == "offset_of" {
                    // The names behind the type are those of fields.
                    self.ty(on, first);
                } else {
                    self.expr(on, first);
                    all.for_each(|ty| self.ty(on, ty));
                }
            }
            _ => self.exprs_in(on, node),
        }
    }

    fn block_expr(&mut self, on: &Input<'a>, node: usize) {
        let block = on.nodes[node];
        if block.has(ASYNC | GEN) {
            self.add_unnamed(on, node);
        }
        if block.has(CONST) {
            self.constant_scope([true; 2], false, |this| this.block(on, node));
        } else if block.has(ASYNC | GEN) {
            self.scope(Scope::Function, |this| this.block(on, node));
        } else if block.has(TRY) {
            self.block(on, node);
            if block.has(TYPED) {
                self.ty(on, parts(on, node).next().expect("the flag says that it is there"));
            }
        } else {
            self.labeled(on, node, |this| this.block(on, node));
        }
    }

    fn field_value(&mut self, on: &Input<'a>, node: usize) {
        if on.nodes[node].has(SHORT) {
            let name = self.ident(on, on.nodes[node].token);
            let found = self.scopes.path(&[name], PathUse::Value);
            self.found(on, node, found);
        } else {
            self.exprs_in(on, node);
        }
    }

    fn arm(&mut self, on: &Input<'a>, node: usize) {
        self.scope(Scope::Plain, |this| {
            let mut all = parts(on, node);
            this.whole_pattern(on, all.next().expect("an arm has a pattern"));
            all.for_each(|part| this.expr(on, part));
        });
    }

    fn closure(&mut self, on: &Input<'a>, node: usize) {
        let binder = part_of(on, node, NodeKind::Binder);
        let params = self.params_in(on, binder);
        let owner = number(on, node);
        self.add_unnamed(on, node);
        let inside = |this: &mut Self| {
            this.scope(Scope::Function, |this| {
                this.parts_of_params(&params, this.in_type);
                let inputs = this.inputs(on, node);
                let output = part_of(on, node, NodeKind::Output);
                let new = Around::New { owner, in_paths: true };
                this.around(if binder.is_some() { Around::Refused } else { new }, |this| {
                    this.inferred(|this| this.names_of_inputs(&inputs));
                    inputs.iter().for_each(|at| this.type_of_input(at));
                });
                let inferred = Around::Same { lifetime: Lifetime::Inferred, in_paths: true };
                this.around(if binder.is_some() { Around::Refused } else { inferred }, |this| {
                    output.into_iter().for_each(|output| this.types_in(on, output));
                });
                this.inferred(|this| this.expr(on, parts(on, node).last().expect("a closure has a body")));
            });
        };
        if binder.is_some() { self.binder_of(owner, false, &params, inside) } else { inside(self) }
    }

    /// `f(…)`. Some arguments of a few functions of the library have to be constants.
    fn call(&mut self, on: &Input<'a>, node: usize) {
        let mut all = parts(on, node);
        let function = all.next().expect("something is called");
        self.expr(on, function);
        let is_plain = self
            .whole
            .one([At { on: *on, node: function, part: self.part }].into_iter())
            .is_some_and(|(at, _)| at.on.kind(at.node) == NodeKind::Path && last_arguments(&at.on, at.node).is_none());
        let constants = match self.found.paths.last() {
            Some(&(_, found)) if is_plain => self.scopes.constant_inputs(found).to_vec(),
            _ => Vec::new(),
        };
        if constants.is_empty() {
            return all.for_each(|input| self.expr(on, input));
        }
        let mut index = 0;
        for input in all {
            let is_constant = constants.contains(&index);
            index += u32::from(self.is_there(on, input, self.part));
            self.each(on, input, &mut |this, on, node| {
                if is_constant {
                    let here = this.here(on, node);
                    this.found.later.push(here);
                    let sees = [this.may_have_params(on, node); 2];
                    this.constant_scope(sees, false, |this| this.this_expr(on, node));
                } else {
                    this.this_expr(on, node);
                }
            });
        }
    }

    /// Whether anything stands in the place of an argument. It is one expression then, whatever a macro of the compiler
    /// says about it.
    fn is_there(&self, on: &Input<'a>, node: usize, part: &Part) -> bool {
        let fate = if may_differ(on, node) { part.piece.fate(number(on, node)) } else { None };
        match fate {
            None | Some(Fate::Open) => true,
            Some(Fate::Gone) => false,
            Some(Fate::Call(call)) => self.whole.made_by(part, call).is_none_or(|part| {
                part.piece.grown.iter().any(|grown| match grown {
                    Grown::Nodes { text, nodes } => {
                        !nodes.is_empty() && self.is_there(&self.whole.input(*text), nodes.start, part)
                    }
                    _ => true,
                })
            }),
        }
    }
}

/// Whether a parameter of a function is a constant: `const a: u8`.
fn is_constant(at: &At) -> bool {
    let pattern = || parts(&at.on, at.node).next();
    at.on.nodes[at.node].flags & (CONST | NAMED) == CONST | NAMED
        && pattern().is_some_and(|pattern| {
            let pattern = at.on.nodes[pattern];
            pattern.kind == NodeKind::IdentPat && pattern.size == 1 && pattern.flags & (REF | MUT) == 0
        })
}
