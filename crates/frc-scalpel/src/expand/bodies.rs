//! What the names in signatures and bodies mean, once the crate is expanded (plan §9.11).
//!
//! The walk goes through the files, and where a call stood, through what it made. It tells [`Scopes`] where a scope starts and
//! ends, what is bound there, and each path. A piece knows which of its nodes a condition took away and which became a
//! call, so nothing is decided twice.
//!
//! The order and the rules are those of `rustc_resolve/src/late.rs` at 6f5af70d5 (MIT or Apache-2.0).

use super::{Crate, Left, Literal, MADE, Made, Others, Part, Tokens};
use crate::files::Files;
use crate::hygiene::Expansion;
use crate::lex::Edition;
use crate::macros::{Output, bare};
use crate::names::{Def, DefKind, Ident, Name, PathUse, Resolved, Scope, Scopes, Space};
use crate::parse::{Stop, Why};
use crate::piece::{Fate, Grown, Input};
use crate::token::{Fragment, Kind, Texts, Word};
use crate::tree::{
    ASYNC, CONST, ELSE, GEN, GLOB, GLOBAL, LOADED, MUT, NAMED, NESTED, Node, NodeKind, OF_TRAIT, PIN, REF, REF_MUT,
    SEGMENTS, SEMI, SHORT, TRY, TURBOFISH, TYPED, children,
};

/// What [`Crate::bodies`] finds. A node is given by its number in the crate, see [`Input::first_node`].
#[derive(Default, PartialEq, Eq)]
pub struct Meanings {
    /// What each path, each parameter and each name in a pattern stands for, in the order of the walk. A new variable has the
    /// number of its node. For `self` without a type there are two: the variable, and `Self`.
    pub paths: Vec<(u32, Resolved)>,
    /// The loop or block that each `break 'a` and `continue 'a` means.
    pub jumps: Vec<(u32, Option<u32>)>,
}

/// The unstable features that change what a name can mean.
struct Features {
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

/// A node, and the part that says what became of it and of what is in it.
#[derive(Clone, Copy)]
struct At<'a> {
    on: Input<'a>,
    node: usize,
    part: &'a Part,
}

/// A generic parameter with its name.
type Param<'a> = (At<'a>, Ident);

struct Bodies<'a, W> {
    scopes: Scopes<'a, W>,
    files: &'a Files,
    output: &'a Output,
    made: &'a [Made],
    parts: &'a [Part],
    /// The part that each call made.
    by_call: Vec<u32>,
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
}

/// What is done with a node that is there.
type Inside<'f, 'a, W> = dyn FnMut(&mut Bodies<'a, W>, &Input<'a>, usize) + 'f;

impl<W: Others> Crate<'_, W> {
    /// Finds out what all names in signatures and bodies mean. [`Names::finish`](crate::names::Names::finish) comes before.
    pub fn bodies(&mut self) -> Result<Meanings, Left> {
        let mut has = |name| self.names.world.has_feature(name);
        let features = Features {
            non_lifetime_binders: has("non_lifetime_binders"),
            generic_const_parameter_types: has("generic_const_parameter_types"),
            const_params_of_any_type: has("min_adt_const_params") || has("adt_const_params"),
            generic_const_exprs: has("generic_const_exprs"),
            generic_const_args: has("gca_min_const_items") || has("gca_adts"),
            never_patterns: has("never_patterns"),
        };
        let Crate { names, files, output, made, parts, .. } = self;
        let calls = parts.iter().map(|part| part.expansion.0 as usize + 1).max().unwrap_or(0);
        let mut by_call = vec![u32::MAX; calls];
        for (part, at) in parts.iter().zip(0..) {
            by_call[part.expansion.0 as usize] = at;
        }
        let mut bodies = Bodies {
            scopes: Scopes::new(names),
            files,
            output,
            made,
            parts,
            by_call,
            part: &parts[0],
            features,
            found: Meanings::default(),
            words: Vec::new(),
            in_type: false,
            in_params: false,
            last_macro: None,
            unknown: None,
        };
        // The harness of a test build comes last, and belongs to nobody either.
        for part in parts.iter().filter(|part| part.expansion == Expansion::ROOT) {
            bodies.part = part;
            bodies.grown(&mut |this, on, node| this.item(on, node));
        }
        match bodies.unknown {
            None => Ok(bodies.found),
            Some(stop) => Err(Left::Syntax(stop)),
        }
    }
}

/// The parts of a node without its attributes and its label.
fn parts<'t>(on: &Input<'t>, node: usize) -> impl Iterator<Item = usize> + use<'t> {
    let nodes = on.nodes;
    children(nodes, node)
        .filter(|&child| !matches!(nodes[child].kind, NodeKind::Attr | NodeKind::Doc | NodeKind::Label))
}

/// The first part of this kind.
fn part_of(on: &Input, node: usize, kind: NodeKind) -> Option<usize> {
    children(on.nodes, node).find(|&child| on.kind(child) == kind)
}

fn number(on: &Input, node: usize) -> u32 {
    on.first_node + node as u32
}

/// Whether the piece may know more about a node than what is written: it is a call, or has attributes. These can also stand
/// at the start of its content, or of its file.
fn may_differ(on: &Input, node: usize) -> bool {
    let kind = on.kind(node);
    kind == NodeKind::MacroCall
        || kind == NodeKind::Mod
        || on.nodes[node].size > 1
            && (matches!(on.kind(node + 1), NodeKind::Attr | NodeKind::Doc)
                || matches!(kind, NodeKind::Fn | NodeKind::Block | NodeKind::Match)
                || matches!(kind, NodeKind::Impl | NodeKind::Trait | NodeKind::ForeignMod))
}

/// Whether a path is one name and nothing else.
fn is_name(on: &Input, node: usize) -> bool {
    let path = on.nodes[node];
    path.kind == NodeKind::Path
        && path.count == 1
        && !path.has(GLOBAL | SEGMENTS)
        && (path.size == 1 || parts(on, node).next().is_none())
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

impl<'a, W: Others> Bodies<'a, W> {
    // Where the walk is.

    fn input(&self, text: u32) -> Input<'a> {
        let (files, output) = (self.files, self.output);
        if text & MADE == 0 {
            return files.list[text as usize].input();
        }
        let Made { tokens, tree, first_node, .. } = &self.made[(text & !MADE) as usize];
        let tokens = match tokens {
            Tokens::File(file) => files.list[*file as usize].input().tokens,
            Tokens::Made(range) => output.view(range.clone(), Texts::All(&files.texts)),
        };
        Input { tokens, nodes: &tree.nodes, number: text, first_node: *first_node }
    }

    /// What a call of a part made. There is nothing for the derives of the compiler, whose impls are not written yet.
    fn made_by(&self, part: &Part, call: u32) -> Option<&'a Part> {
        let made = *self.by_call.get((part.first_call + call) as usize)?;
        self.parts.get(made as usize)
    }

    /// Goes to all that a call of this part made.
    fn call_of(&mut self, call: u32, inside: &mut Inside<'_, 'a, W>) {
        if let Some(part) = self.made_by(self.part, call) {
            self.in_part(part, |this| this.grown(inside));
        }
    }

    /// Goes to all that stands in the place of a call.
    fn grown(&mut self, inside: &mut Inside<'_, 'a, W>) {
        for grown in &self.part.piece.grown {
            match *grown {
                Grown::Nodes { text, ref nodes } => {
                    let on = &self.input(text);
                    let mut next = nodes.start;
                    while next < nodes.end {
                        self.each(on, next, inside);
                        next += on.nodes[next].size as usize;
                    }
                }
                Grown::Call(call) => self.call_of(call, inside),
                Grown::Value(ref value) => self.scopes.names.world.literal(Literal::Value(value)),
                Grown::Format(ref pieces) => self.scopes.names.world.literal(Literal::Format(pieces)),
                Grown::Constant { text, node } => self.constant(&self.input(text), node, Constant::Free),
                Grown::Symbol { text, node } => {
                    self.scope(Scope::Symbol, |this| this.path(&this.input(text), node, PathUse::Value));
                }
                Grown::Opaque { text, ref nodes } => {
                    nodes.iter().for_each(|&node| self.ask(&self.input(text), node, PathUse::Opaque));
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
    fn each(&mut self, on: &Input<'a>, node: usize, inside: &mut Inside<'_, 'a, W>) {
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

    /// Adds what stands in the place of a node to the list, and whether a `;` ends it.
    fn add_all(&self, at: At<'a>, found: &mut Vec<(At<'a>, bool)>) {
        let has_end = at.on.nodes[at.node].has(SEMI);
        let fate = if may_differ(&at.on, at.node) { at.part.piece.fate(number(&at.on, at.node)) } else { None };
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

    /// The one node that stands in the place of another one, and whether there is a `;` behind it.
    fn one(&self, nodes: impl Iterator<Item = At<'a>>) -> Option<(At<'a>, bool)> {
        let mut found = Vec::new();
        nodes.for_each(|at| self.add_all(at, &mut found));
        if let [one] = found[..] { Some(one) } else { None }
    }

    fn scope(&mut self, scope: Scope, inside: impl FnOnce(&mut Self)) {
        self.scopes.open(scope);
        inside(self);
        self.scopes.close();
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

    /// The name of a label, which starts with `'`.
    fn label(&mut self, on: &Input<'a>, label: usize) -> Ident {
        let token = on.nodes[label].token;
        let name = format!("'{}", bare(on.tokens.text(token)));
        let context = self.ident(on, token).context;
        Ident { name: self.scopes.names.world.words().add(&name), context }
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
    fn ask(&mut self, on: &Input<'a>, node: usize, how: PathUse) {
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
        let kind = on.kind(node);
        for child in parts(on, node) {
            match on.kind(child) {
                NodeKind::Lifetime => {}
                NodeKind::Output => self.types_in(on, child),
                NodeKind::ConstArg => self.constant_in(on, child, Constant::Argument),
                NodeKind::AssocArg => self.constraint(on, child),
                // The parameters in `Fn(a: u8)` have names with a feature, but nothing sees them.
                NodeKind::Param => self.each(on, child, &mut |this, on, node| {
                    let has_pattern = on.nodes[node].has(NAMED);
                    parts(on, node).skip(usize::from(has_pattern)).for_each(|ty| this.ty(on, ty));
                }),
                _ if kind == NodeKind::ParenArgs => self.ty(on, child),
                _ => self.each(on, child, &mut |this, on, node| {
                    if is_name(on, node) {
                        let name = this.ident(on, on.nodes[node].token);
                        let found = this.scopes.argument(name);
                        this.found(on, node, found);
                    } else {
                        this.this_type(on, node);
                    }
                }),
            }
        }
    }

    /// `Item = u8` or `Item: Copy`.
    fn constraint(&mut self, on: &Input<'a>, node: usize) {
        for part in parts(on, node) {
            match on.kind(part) {
                NodeKind::Args | NodeKind::ParenArgs | NodeKind::ElidedArgs => self.arguments(on, part),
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
                if arguments.is_none_or(|arguments| on.kind(arguments) != NodeKind::ElidedArgs) {
                    self.ask(on, node, PathUse::Type);
                }
                self.in_path(on, node);
            }
            NodeKind::ArrayType => {
                let mut all = parts(on, node);
                self.ty(on, all.next().expect("it has a type"));
                self.constant(on, all.next().expect("it has a length"), Constant::Argument);
            }
            NodeKind::FnType => {
                self.binder(on, part_of(on, node, NodeKind::Binder), |this| {
                    let inputs = this.inputs(on, node);
                    this.signature(&inputs, part_of(on, node, NodeKind::Output).map(|output| (on, output)), false);
                });
            }
            NodeKind::ImplType | NodeKind::DynType => self.bounds(on, node),
            NodeKind::UnsafeBinder => {
                let binder = part_of(on, node, NodeKind::Binder);
                self.binder(on, binder, |this| {
                    parts(on, node).filter(|&part| Some(part) != binder).for_each(|ty| this.ty(on, ty));
                });
            }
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
                let scope = Scope::Constant { sees: [true; 2], is_item: false };
                self.scope(scope, |this| this.expr(on, first));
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
            NodeKind::RangePat => parts(on, node).for_each(|end| self.constant(on, end, Constant::Argument)),
            _ => parts(on, node).for_each(|part| self.type_pattern(on, part)),
        }
    }

    fn bounds(&mut self, on: &Input<'a>, node: usize) {
        for bound in parts(on, node) {
            match on.kind(bound) {
                NodeKind::TraitBound => {
                    self.binder(on, part_of(on, bound, NodeKind::Binder), |this| {
                        let path = part_of(on, bound, NodeKind::Path).expect("a bound has a path");
                        this.path(on, path, PathUse::Bound);
                    });
                }
                NodeKind::UseBound => {
                    for path in parts(on, bound).filter(|&part| on.kind(part) == NodeKind::Path) {
                        let name = self.ident(on, on.nodes[path].token);
                        let found = self.scopes.captured(name);
                        self.found(on, path, found);
                        self.in_path(on, path);
                    }
                }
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

    /// `for<…>`.
    fn binder(&mut self, on: &Input<'a>, binder: Option<usize>, inside: impl FnOnce(&mut Self)) {
        let params = self.params_in(on, binder);
        self.binder_of(&params, |this| {
            this.parts_of_params(&params, false);
            inside(this);
        });
    }

    fn binder_of(&mut self, params: &[Param<'a>], inside: impl FnOnce(&mut Self)) {
        if params.iter().all(|(at, _)| at.on.kind(at.node) == NodeKind::LifetimeParam) {
            return inside(self);
        }
        self.scope(Scope::Plain, |this| {
            this.bind_params(params, true);
            inside(this);
        });
    }

    /// The bounds, types and defaults of parameters.
    fn parts_of_params(&mut self, params: &[Param<'a>], in_type: bool) {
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
                _ => {}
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
        self.scope(scope, |this| this.ty(on, ty));
    }

    /// What an item says about its parameters: in `<…>`, and behind each `where`.
    fn generics(&mut self, on: &Input<'a>, node: usize, params: &[Param<'a>]) {
        self.parts_of_params(params, self.in_type);
        for clause in children(on.nodes, node).filter(|&child| on.kind(child) == NodeKind::Where) {
            for predicate in parts(on, clause) {
                self.each(on, predicate, &mut |this, on, node| {
                    if on.kind(node) == NodeKind::WhereType {
                        this.predicate(on, node);
                    }
                });
            }
        }
    }

    fn predicate(&mut self, on: &Input<'a>, node: usize) {
        self.binder(on, part_of(on, node, NodeKind::Binder), |this| {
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
        self.features.generic_const_exprs || self.features.generic_const_args || self.is_only_name(on, node)
    }

    /// Whether a value is a name, perhaps in a block.
    fn is_only_name(&self, on: &Input<'a>, node: usize) -> bool {
        let Some((at, _)) = self.one([At { on: *on, node, part: self.part }].into_iter()) else { return false };
        let is_block = at.on.kind(at.node) == NodeKind::Block
            && !at.on.nodes[at.node].has(CONST | ASYNC | GEN | TRY)
            && part_of(&at.on, at.node, NodeKind::Label).is_none();
        if !is_block {
            return is_name(&at.on, at.node);
        }
        let statements = parts(&at.on, at.node).map(|node| At { node, ..at });
        self.one(statements).is_some_and(|(at, has_end)| !has_end && is_name(&at.on, at.node))
    }

    /// The constant in a [`NodeKind::ConstArg`].
    fn constant_in(&mut self, on: &Input<'a>, node: usize, constant: Constant) {
        self.constant(on, parts(on, node).next().expect("a constant has a value"), constant);
    }

    fn constant(&mut self, on: &Input<'a>, node: usize, constant: Constant) {
        let sees = match constant {
            Constant::Discriminant => [false; 2],
            Constant::Free | Constant::Item => [true; 2],
            _ if self.may_have_params(on, node) => [true; 2],
            Constant::Argument => [false; 2],
            Constant::Repeated => [false, true],
        };
        let is_item = constant == Constant::Item;
        self.scope(Scope::Constant { sees, is_item }, |this| this.expr(on, node));
    }

    // Items.

    /// Goes to the items in a node that stand behind another one.
    fn items_in(&mut self, on: &Input<'a>, node: usize, before: usize, inside: &mut Inside<'_, 'a, W>) {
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
        self.scope(scope, |this| {
            this.bind_params(&params, false);
            inside(this, &params);
        });
    }

    /// An item of a module or block.
    fn item(&mut self, on: &Input<'a>, node: usize) {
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
                let scope = Scope::Constant { sees: [true; 2], is_item: false };
                this.scope(scope, |this| {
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
            let item: &mut Inside<'_, 'a, W> = &mut |this, on, node| this.item(on, node);
            if on.nodes[node].has(LOADED) {
                this.items_in(on, node, node, item);
            } else {
                let file = this.files.known_module(number).expect("the crate is expanded");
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
        self.ty(on, all.next().expect("it has a type"));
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
            // In the path of the trait, `Self` means nothing.
            this.scopes.own_type(Def { kind: DefKind::SelfParam, number: 0 });
            let is_header =
                |&part: &usize| !matches!(on.kind(part), NodeKind::Visibility | NodeKind::Generics | NodeKind::Where);
            let mut header = parts(on, node).filter(is_header);
            let of_trait = on.nodes[node].has(OF_TRAIT).then(|| header.next().expect("the flag says so"));
            match of_trait {
                Some(of_trait) => {
                    this.ask(on, of_trait, PathUse::Trait);
                    let found = this.found.paths.last().expect("it was just asked for").1;
                    this.scopes.start_members(Some(found.def));
                }
                None => this.scopes.start_members(None),
            }
            this.scopes.own_type(Self::def(on, node, DefKind::SelfType));
            if let Some(of_trait) = of_trait {
                this.in_path(on, of_trait);
            }
            let ty = header.next().expect("it has a type");
            this.ty(on, ty);
            this.generics(on, node, params);
            this.scopes.own_type(Self::def(on, node, DefKind::SelfConstructor));
            // The type can be a call too.
            this.items_in(on, node, ty, &mut |this, on, node| this.member(on, node, of_trait.is_some()));
            this.scopes.end_members();
        });
    }

    /// A member of an `impl` or trait.
    fn member(&mut self, on: &Input<'a>, node: usize, is_of_trait: bool) {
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
                this.generics(on, node, params);
                this.value(on, node, Constant::Free);
            }),
            _ => self.item_of(on, node, Scope::Member, |this, params| {
                name(this);
                this.alias(on, node, params);
            }),
        }
    }

    fn foreign_item(&mut self, on: &Input<'a>, node: usize) {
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
                    this.type_of_param(on, ty);
                });
            }
            let output = part_of(on, node, NodeKind::Output).map(|output| (on, output));
            this.signature(&inputs, output, body.is_some());
            if let Some(body) = body {
                this.block(on, body);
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
    fn signature(&mut self, inputs: &[At<'a>], output: Option<(&Input<'a>, usize)>, has_body: bool) {
        if has_body {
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
        for at in inputs {
            self.at(at, |this, on, node| {
                let is_self = on.kind(node) == NodeKind::SelfParam;
                if is_self && !on.nodes[node].has(TYPED) {
                    let found = this.scopes.implicit_self();
                    return this.found(on, node, found);
                }
                let has_pattern = !is_self && on.nodes[node].has(NAMED);
                let mut types = parts(on, node).skip(usize::from(has_pattern));
                types.by_ref().filter(|&part| on.kind(part) != NodeKind::Lifetime).for_each(|ty| this.ty(on, ty));
            });
        }
        if let Some((on, output)) = output {
            self.types_in(on, output);
        }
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
        let Some((at, _)) = self.one([at].into_iter()) else { return false };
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
        if block.has(CONST) {
            let scope = Scope::Constant { sees: [true; 2], is_item: false };
            self.scope(scope, |this| this.block(on, node));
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
        let params = self.params_in(on, part_of(on, node, NodeKind::Binder));
        self.binder_of(&params, |this| {
            this.scope(Scope::Function, |this| {
                this.parts_of_params(&params, this.in_type);
                let inputs = this.inputs(on, node);
                let output = part_of(on, node, NodeKind::Output);
                this.signature(&inputs, output.map(|output| (on, output)), true);
                this.expr(on, parts(on, node).last().expect("a closure has a body"));
            });
        });
    }

    /// `f(…)`. Some arguments of a few functions of the library have to be constants.
    fn call(&mut self, on: &Input<'a>, node: usize) {
        let mut all = parts(on, node);
        let function = all.next().expect("something is called");
        self.expr(on, function);
        let is_plain = self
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
                    let scope = Scope::Constant { sees: [this.may_have_params(on, node); 2], is_item: false };
                    this.scope(scope, |this| this.this_expr(on, node));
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
            Some(Fate::Call(call)) => self.made_by(part, call).is_none_or(|part| {
                part.piece.grown.iter().any(|grown| match grown {
                    Grown::Nodes { text, nodes } => {
                        !nodes.is_empty() && self.is_there(&self.input(*text), nodes.start, part)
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
