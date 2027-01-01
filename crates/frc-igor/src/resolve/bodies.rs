//! What names mean in signatures and bodies, in rustc and in Scalpel (`SCL.07`).
//!
//! When the whole crate is expanded, [`Bodies`] walks over it and writes down what [`Scopes`] has to hear: where a scope
//! starts and ends, what is bound there, and each path. The order and the rules are those of `rustc_resolve/src/late.rs`
//! at 6f5af70d5 (MIT or Apache-2.0). Then [`Events::run`] says it to Scalpel, which can be measured without the walk.

use std::collections::BTreeMap;
use std::ops::Range;

use frc_scalpel::names::{Def, DefKind, Ident, Name, Names, PathUse, Resolved, Scope, Scopes, Space, World};
use frc_scalpel::tree::NodeKind;
use rustc_ast::token;
use rustc_ast::visit::{self, AssocCtxt, BoundKind, FnKind, Visitor};
use rustc_ast::{
    self as ast, AssocItemKind, ExprKind, GenericParamKind, ItemKind, NodeId, PatKind, StmtKind, TyKind,
    WherePredicateKind,
};
use rustc_ast_pretty::pprust::item_to_string;
use rustc_data_structures::fx::{FxHashMap, FxHashSet};
use rustc_hir::def::Res;
use rustc_middle::middle::resolve::ResolverAstLowering;
use rustc_middle::ty::TyCtxt;
use rustc_span::hygiene::{AstPass, ExpnId, ExpnKind, MacroKind};
use rustc_span::{ByteSymbol, Span, sym};

use super::kept;
use super::lifetimes::Site;
use super::outside::local;
use super::replay::Told;
use super::{Resolve, Wrong, owners, with_seen};

/// Some names in [`Events::words`].
#[derive(Clone, Copy)]
pub struct Words(u32, u32);

/// Something to say to [`Scopes`]. The last number is the node that rustc keeps the answer for.
#[derive(Clone, Copy)]
pub enum Event {
    Open(Scope),
    Close,
    Param(Ident, bool, Def, u32),
    TooEarly(Name, bool),
    OwnType(Def),
    Label(Ident, u32),
    /// `break 'a` or `continue 'a`.
    Jump(Ident, u32),
    Path(Words, PathUse, u32),
    PathOfType(Words, u32, PathUse, u32),
    Argument(Ident, u32),
    Captured(Ident, u32),
    Import(Ident, &'static [Space]),
    StartImpl,
    StartImplOf(Words, u32),
    Member(Ident, DefKind, u32),
    EndImpl,
    StartPattern,
    EndPattern,
    StartAlternatives,
    StartAlternative,
    /// Whether one of its parts is `!`.
    EndAlternative(bool),
    EndAlternatives,
    /// `a if b` in a pattern.
    StartGuarded,
    OpenGuard,
    EndGuarded,
    /// The end of a pattern in a `let` that stands in the wrong place.
    LosePattern,
    NewName(NewName),
    ImplicitSelf(u32),
    LastMacro(Option<u32>),
    /// The function that is called was named just before.
    StartCall,
    /// An argument, and whether it could use generic parameters if it has to be a constant.
    StartInput(u32, bool, u32),
    EndInput,
    EndCall,
    /// Around what Scalpel does not write yet when it expands the crate by itself.
    StartUnwritten,
    EndUnwritten,
}

#[derive(Clone, Copy)]
pub struct NewName {
    name: Ident,
    is_plain: bool,
    mode: u8,
    in_params: bool,
    node: u32,
}

#[derive(Default)]
pub struct Events {
    said: Vec<Event>,
    words: Vec<Ident>,
    /// Where the nodes are for which there is an answer, and the labels.
    pub spans: FxHashMap<u32, Span>,
    /// The parts of paths, for which rustc keeps an answer too, and imports, which are compared elsewhere.
    others: FxHashSet<u32>,
    /// What Scalpel is not asked, because it is unstable and its rules can still change.
    left: FxHashSet<u32>,
    /// All literals, except for those in what Scalpel does not write yet.
    pub literals: Vec<(Literal, Span)>,
    /// Where lifetimes are or may be left out, except for the same.
    pub lifetimes: Vec<(Site, Span)>,
    /// The method calls, and the paths whose last name may be a value that is found by its type. Except for the same.
    pub traits: Vec<(NodeId, Span)>,
    /// The items that Cortex reads, then each `impl` type, closure and `async` block, and each constant that is an argument,
    /// a length or the value of a variant. Except for the same.
    pub items: Vec<(NodeKind, NodeId)>,
    pub unnamed: Vec<NodeId>,
    /// What each call of a derive of the compiler made, as rustc prints it. Some make two items.
    pub derived: Vec<(ExpnId, String)>,
}

#[derive(Clone)]
pub enum Literal {
    Written(token::Lit),
    /// What `include_bytes!` makes.
    Bytes(ByteSymbol),
    /// What a format says.
    Format(Vec<ast::FormatArgsPiece>),
}

#[derive(Default, PartialEq, Eq)]
pub struct Meanings {
    pub paths: Vec<(u32, Resolved)>,
    /// The loop or block for each jump out of it.
    pub labels: Vec<(u32, Option<u32>)>,
    /// Which of the paths, labels, faults and lints belong to what Scalpel does not write yet.
    pub unwritten: Vec<[Range<usize>; 4]>,
    /// The arguments that turn out to be constants, except for those in the same.
    pub later: Vec<u32>,
}

impl Events {
    pub fn run<W: World>(&self, names: &mut Names<W>) -> Meanings {
        let mut scopes = Scopes::new(names);
        let paths = Vec::with_capacity(self.said.len());
        let mut meanings = Meanings { paths, labels: Vec::new(), unwritten: Vec::new(), later: Vec::new() };
        let mut is_written = true;
        let mut alternatives = Vec::new();
        // The arguments of each open call that have to be constants, and whether an open argument is one.
        let (mut calls, mut inputs): (Vec<Vec<u32>>, Vec<bool>) = (Vec::new(), Vec::new());
        let full = |def| Resolved { def, left: 0 };
        for event in &self.said {
            let (node, found) = match *event {
                Event::Path(words, how, node) => (node, scopes.path(self.words(words), how)),
                Event::NewName(NewName { name, is_plain, mode, in_params, node }) => {
                    (node, full(scopes.pattern_name(name, is_plain, mode, node * 2, in_params)))
                }
                Event::PathOfType(words, of_trait, how, node) => {
                    (node, scopes.path_of_type(self.words(words), of_trait as usize, how))
                }
                Event::Argument(name, node) => {
                    let found = scopes.argument(name);
                    if is_written && found.def.kind.is_value() && found.left == 0 {
                        meanings.later.push(node);
                    }
                    (node, found)
                }
                Event::ImplicitSelf(node) => (node, scopes.implicit_self()),
                Event::Captured(name, node) => (node, scopes.captured(name)),
                Event::Param(name, is_type, def, node) => (node, full(scopes.param(name, is_type, def))),
                Event::StartImplOf(words, node) => {
                    let found = scopes.path(self.words(words), PathUse::Trait);
                    scopes.start_members(Some(found.def));
                    (node, found)
                }
                Event::Member(name, kind, node) => match scopes.member(name, kind) {
                    Some(def) if def != Def::ERROR => (node, full(def)),
                    _ => continue,
                },
                other => {
                    match other {
                        Event::Open(scope) => scopes.open(scope),
                        Event::Close => scopes.close(),
                        Event::TooEarly(name, is_type) => scopes.too_early(name, is_type),
                        Event::OwnType(def) => scopes.own_type(def),
                        Event::Label(name, node) => scopes.label(name, node),
                        Event::Jump(name, node) => meanings.labels.push((node, scopes.find_label(name))),
                        Event::Import(name, spaces) => scopes.import(name, spaces),
                        Event::StartImpl => scopes.start_members(None),
                        Event::EndImpl => scopes.end_members(),
                        Event::StartPattern => scopes.start_pattern(),
                        Event::EndPattern => scopes.end_pattern(),
                        Event::StartAlternatives => {
                            alternatives.push(None);
                            scopes.start_alternatives();
                        }
                        Event::StartAlternative => scopes.start_alternative(),
                        Event::EndAlternative(is_never) => {
                            let first = alternatives.last_mut().expect("it was started");
                            *first = scopes.end_alternative(*first, is_never);
                        }
                        Event::EndAlternatives => {
                            alternatives.pop();
                            scopes.end_alternatives();
                        }
                        Event::StartGuarded => scopes.start_alternative(),
                        Event::OpenGuard => scopes.open_guard(),
                        Event::EndGuarded => scopes.end_alternatives(),
                        Event::LosePattern => scopes.lose_pattern(),
                        Event::LastMacro(number) => scopes.last_macro(number),
                        Event::StartCall => {
                            let &(_, function) = meanings.paths.last().expect("it was named");
                            calls.push(scopes.constant_inputs(function).to_vec());
                        }
                        Event::StartInput(at, may_have_params, node) => {
                            let is_constant = calls.last().expect("its call is open").contains(&at);
                            if is_constant {
                                meanings.later.push(node);
                                scopes.open(Scope::Constant { sees: [may_have_params; 2], is_item: false });
                            }
                            inputs.push(is_constant);
                        }
                        Event::EndInput => {
                            if inputs.pop() == Some(true) {
                                scopes.close();
                            }
                        }
                        Event::EndCall => drop(calls.pop()),
                        Event::StartUnwritten | Event::EndUnwritten => {
                            let Names { faults, lints, .. } = &*scopes.names;
                            let now = [meanings.paths.len(), meanings.labels.len(), faults.len(), lints.len()];
                            is_written = matches!(event, Event::EndUnwritten);
                            if !is_written {
                                meanings.unwritten.push(now.map(|now| now..now));
                            } else {
                                let last = meanings.unwritten.last_mut().expect("it was started");
                                last.iter_mut().zip(now).for_each(|(part, now)| part.end = now);
                            }
                        }
                        _ => unreachable!("those with an answer come first"),
                    }
                    continue;
                }
            };
            meanings.paths.push((node, found));
        }
        meanings
    }

    fn words(&self, Words(start, end): Words) -> &[Ident] {
        &self.words[start as usize..end as usize]
    }

    /// What is written at a node, and where.
    pub fn text_of(&self, tcx: TyCtxt<'_>, node: u32) -> String {
        let Some(&span) = self.spans.get(&node) else { return format!("node {node}") };
        let map = tcx.sess.source_map();
        let text = map.span_to_snippet(span).unwrap_or_default();
        format!("{} at {}", text.replace(['\n', '\t'], " "), map.span_to_diagnostic_string(span))
    }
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

/// Walks over the expanded crate.
pub struct Bodies<'a, 'tcx> {
    names: &'a mut Told<'tcx>,
    events: Events,
    /// Whether this is in a struct, enum or union. The defaults of its parameters cannot use `Self`.
    in_type: bool,
    /// Whether a pattern belongs to the parameters of a function.
    in_params: bool,
    /// The number of the last `macro_rules!` that counts here.
    last_macro: Option<u32>,
    /// Whether this is in something that Scalpel does not write yet.
    in_unwritten: bool,
}

/// All that is to be said about a crate.
pub fn events(names: &mut Told<'_>, krate: &ast::Crate) -> Events {
    let events = Events::default();
    let mut bodies = Bodies { names, events, in_type: false, in_params: false, last_macro: None, in_unwritten: false };
    visit::walk_crate(&mut bodies, krate);
    bodies.events
}

impl<'ast, 'tcx> Bodies<'_, 'tcx> {
    fn say(&mut self, event: Event) {
        self.events.said.push(event);
    }

    fn literal(&mut self, literal: Literal, span: Span) {
        if !self.in_unwritten {
            self.events.literals.push((literal, span));
        }
    }

    fn lifetime(&mut self, site: Site, span: Span) {
        if !self.in_unwritten {
            self.events.lifetimes.push((site, span));
        }
    }

    fn traits(&mut self, node: NodeId, span: Span) {
        if !self.in_unwritten {
            self.events.traits.push((node, span));
        }
    }

    fn add_item(&mut self, kind: Option<NodeKind>, node: NodeId) {
        if let Some(kind) = kind.filter(|_| !self.in_unwritten) {
            self.events.items.push((kind, node));
        }
    }

    fn unnamed(&mut self, node: NodeId) {
        if !self.in_unwritten {
            self.events.unnamed.push(node);
        }
    }

    /// The path of a type or trait, whose names can leave out lifetimes.
    fn lifetimes_of_path(&mut self, path: &ast::Path) {
        path.segments.iter().for_each(|segment| self.lifetime(Site::Segment(segment.id), path.span));
    }

    fn lifetime_params(&mut self, params: &[ast::GenericParam]) {
        for param in params.iter().filter(|param| matches!(param.kind, GenericParamKind::Lifetime)) {
            self.lifetime(Site::One(param.id), param.ident.span);
        }
    }

    /// Notes where a node stands that gets an answer.
    fn node(&mut self, node: NodeId, span: Span) -> u32 {
        self.events.spans.insert(node.as_u32(), span);
        node.as_u32()
    }

    fn leave(&mut self, node: NodeId) {
        self.events.left.insert(node.as_u32());
    }

    fn ident(&mut self, ident: rustc_span::Ident) -> Ident {
        self.names.ident(ident)
    }

    fn words(&mut self, path: &ast::Path) -> Words {
        let start = self.events.words.len() as u32;
        let words = self.names.path(path);
        self.events.words.extend(words);
        Words(start, self.events.words.len() as u32)
    }

    fn path(&mut self, node: NodeId, of_type: &Option<Box<ast::QSelf>>, path: &ast::Path, how: PathUse) {
        if matches!(how, PathUse::Type | PathUse::Trait | PathUse::Bound) {
            self.lifetimes_of_path(path);
        }
        if matches!(how, PathUse::Value | PathUse::Pattern | PathUse::TuplePattern) {
            self.traits(node, path.span);
        }
        let node = self.node(node, path.span);
        let words = self.words(path);
        self.say(match of_type {
            None => Event::Path(words, how, node),
            Some(of_type) => Event::PathOfType(words, of_type.position as u32, how, node),
        });
    }

    /// A path in an attribute or the like, where nothing else is resolved.
    fn path_alone(&mut self, node: NodeId, path: &ast::Path, how: PathUse) {
        self.path(node, &None, path, how);
        Nodes(&mut self.events.others).visit_path(path);
    }

    fn last_macro(&mut self, number: Option<u32>) {
        if self.last_macro != number {
            self.last_macro = number;
            self.say(Event::LastMacro(number));
        }
    }

    fn scope(&mut self, scope: Scope, inside: impl FnOnce(&mut Self)) {
        self.say(Event::Open(scope));
        inside(self);
        self.say(Event::Close);
    }

    fn features(&self) -> &'tcx rustc_feature::Features {
        self.names.world.tcx.features()
    }

    /// Generic parameters. Those of a `for<…>` count only with a feature.
    fn params(&mut self, params: &[ast::GenericParam], is_binder: bool) {
        for param in params {
            let (is_type, kind) = match param.kind {
                GenericParamKind::Lifetime => continue,
                GenericParamKind::Type { .. } => (true, DefKind::TypeParam),
                GenericParamKind::Const { .. } => (false, DefKind::ConstantParam),
            };
            let counts = !is_binder || (is_type && self.features().non_lifetime_binders());
            let def = if counts { local(kind, param.id) } else { Def::ERROR };
            let (name, node) = (self.ident(param.ident), self.node(param.id, param.ident.span));
            self.say(Event::Param(name, is_type, def, node));
        }
    }

    /// An item or a member of one, with its parameters. `inputs` are those of a function: some can be constants.
    fn item(
        &mut self,
        scope: Scope,
        params: &[ast::GenericParam],
        inputs: &[ast::Param],
        inside: impl FnOnce(&mut Self),
    ) {
        self.lifetime_params(params);
        self.scope(scope, |this| {
            this.params(params, false);
            for input in inputs {
                if let Some(name) = input.const_param_ident() {
                    let (name, node) = (this.ident(name), this.node(input.id, name.span));
                    this.say(Event::Param(name, false, local(DefKind::ConstantParam, input.id), node));
                }
            }
            inside(this);
        });
    }

    /// `for<…>`.
    fn binder(&mut self, params: &'ast [ast::GenericParam], inside: impl FnOnce(&mut Self)) {
        self.lifetime_params(params);
        if params.iter().all(|param| matches!(param.kind, GenericParamKind::Lifetime)) {
            return inside(self);
        }
        self.scope(Scope::Plain, |this| {
            this.params(params, true);
            inside(this);
        });
    }

    /// The bounds, types and defaults of parameters.
    fn parts_of_params(&mut self, params: &'ast [ast::GenericParam], in_type: bool) {
        for (at, param) in params.iter().enumerate() {
            param.bounds.iter().for_each(|bound| self.visit_param_bound(bound, BoundKind::Bound));
            // Neither this parameter nor one after it is known yet. Of two with the same name, the second one is an error.
            let coming = params[at..].iter().filter(|coming| {
                !matches!(coming.kind, GenericParamKind::Lifetime)
                    && params[..at].iter().all(|known| known.ident != coming.ident)
            });
            match &param.kind {
                GenericParamKind::Lifetime | GenericParamKind::Type { default: None } => {}
                GenericParamKind::Type { default: Some(default) } => {
                    self.too_early(coming, true, in_type, |this| this.visit_ty(default));
                }
                GenericParamKind::Const { ty, default, .. } => {
                    if self.features().generic_const_parameter_types() {
                        self.too_early(coming.clone(), false, in_type, |this| this.visit_ty(ty));
                    } else {
                        self.type_of_param(ty);
                    }
                    if let Some(default) = default {
                        let inside = |this: &mut Self| this.argument(default, Constant::Argument);
                        self.too_early(coming, true, in_type, inside);
                    }
                }
            }
        }
    }

    fn too_early(
        &mut self,
        params: impl Iterator<Item = &'ast ast::GenericParam>,
        is_default: bool,
        in_type: bool,
        inside: impl FnOnce(&mut Self),
    ) {
        self.scope(Scope::TooEarly { is_default }, |this| {
            for param in params {
                let name = this.ident(param.ident).name;
                this.say(Event::TooEarly(name, matches!(param.kind, GenericParamKind::Type { .. })));
            }
            if in_type {
                this.say(Event::TooEarly(Name::SELF_TYPE, true));
            }
            inside(this);
        });
    }

    /// The type of a constant parameter.
    fn type_of_param(&mut self, ty: &'ast ast::Ty) {
        let features = self.features();
        if features.generic_const_parameter_types() {
            return self.visit_ty(ty);
        }
        let sees_self = features.min_adt_const_params() || features.adt_const_params();
        self.scope(Scope::ParamType { sees_self }, |this| this.visit_ty(ty));
    }

    /// Whether generic parameters may stand in a constant that is an argument.
    fn may_have_params(&self, value: &ast::Expr) -> bool {
        let features = self.features();
        value.is_potential_trivial_const_arg() || features.generic_const_exprs() || features.gca()
    }

    /// A constant that is a definition without a name.
    fn argument(&mut self, value: &'ast ast::AnonConst, constant: Constant) {
        self.unnamed(value.id);
        self.constant(&value.value, constant);
    }

    fn constant(&mut self, value: &'ast ast::Expr, constant: Constant) {
        let sees = match constant {
            Constant::Discriminant => [false; 2],
            Constant::Free | Constant::Item => [true; 2],
            _ if self.may_have_params(value) => [true; 2],
            Constant::Argument => [false; 2],
            Constant::Repeated => [false, true],
        };
        let is_item = constant == Constant::Item;
        self.scope(Scope::Constant { sees, is_item }, |this| this.visit_expr(value));
    }

    /// The parameters and the result of a function. Without a body, the parameters have no names that count.
    fn signature(&mut self, inputs: &'ast [ast::Param], output: &'ast ast::FnRetTy, has_body: bool) {
        let inputs = || inputs.iter().filter(|input| !input.is_const_param());
        if has_body {
            let before = std::mem::replace(&mut self.in_params, true);
            self.say(Event::StartPattern);
            inputs().for_each(|input| self.visit_pat(&input.pat));
            self.say(Event::EndPattern);
            self.in_params = before;
        }
        inputs().for_each(|input| self.visit_ty(&input.ty));
        visit::walk_fn_ret_ty(self, output);
    }

    fn pattern(&mut self, pattern: &'ast ast::Pat, end: Event) {
        let before = std::mem::replace(&mut self.in_params, false);
        self.say(Event::StartPattern);
        self.visit_pat(pattern);
        self.say(end);
        self.in_params = before;
    }

    fn labeled(&mut self, label: Option<ast::Label>, node: NodeId, inside: impl FnOnce(&mut Self)) {
        let Some(label) = label else { return inside(self) };
        self.scope(Scope::Plain, |this| {
            let (name, node) = (this.ident(label.ident), this.node(node, label.ident.span));
            this.say(Event::Label(name, node));
            inside(this);
        });
    }

    fn jump(&mut self, label: ast::Label, node: NodeId) {
        let (name, node) = (self.ident(label.ident), self.node(node, label.ident.span));
        self.say(Event::Jump(name, node));
    }

    fn implementation(&mut self, item: &'ast ast::Item, implementation: &'ast ast::Impl) {
        let ast::Impl { generics, of_trait, self_ty, items, .. } = implementation;
        self.item(Scope::Item, &generics.params, &[], |this| {
            // In the path of the trait, `Self` means nothing.
            this.say(Event::OwnType(local(DefKind::SelfParam, ast::CRATE_NODE_ID)));
            let of_trait = of_trait.as_ref().map(|of_trait| &of_trait.trait_ref);
            let start = match of_trait {
                Some(of_trait) => {
                    this.lifetimes_of_path(&of_trait.path);
                    let node = this.node(of_trait.ref_id, of_trait.path.span);
                    Event::StartImplOf(this.words(&of_trait.path), node)
                }
                None => Event::StartImpl,
            };
            this.say(start);
            this.say(Event::OwnType(local(DefKind::SelfType, item.id)));
            if let Some(of_trait) = of_trait {
                visit::walk_trait_ref(this, of_trait);
            }
            this.visit_ty(self_ty);
            this.visit_generics(generics);
            this.say(Event::OwnType(local(DefKind::SelfConstructor, item.id)));
            items.iter().for_each(|member| this.member(member, of_trait.is_some()));
            this.say(Event::EndImpl);
        });
    }

    /// A member of an `impl` or trait.
    fn member(&mut self, item: &'ast ast::AssocItem, is_of_trait: bool) {
        let (name, kind, generics, inputs) = match &item.kind {
            AssocItemKind::Const(member) => (member.ident, DefKind::MemberConstant, &member.generics, &[][..]),
            AssocItemKind::Type(member) => (member.ident, DefKind::MemberType, &member.generics, &[][..]),
            AssocItemKind::Fn(member) => {
                let is_pin_drop = is_of_trait && member.is_pin_drop_sugar();
                let name = if is_pin_drop { sym::pin_drop } else { member.ident.name };
                let name = rustc_span::Ident::new(name, member.ident.span);
                (name, DefKind::MemberFunction, &member.generics, &member.sig.decl.inputs[..])
            }
            AssocItemKind::Delegation(_) => {
                return visit::walk_assoc_item(&mut Nodes(&mut self.events.left), item, AssocCtxt::Trait);
            }
            AssocItemKind::MacCall(_) | AssocItemKind::DelegationMac(_) => unreachable!("rustc has expanded it"),
        };
        self.add_item(kept::of_member(&item.kind), item.id);
        self.visit_vis(&item.vis);
        match &item.kind {
            AssocItemKind::Fn(member) => self.unstable_parts(&member.define_opaque, member.eii_impl.as_deref()),
            AssocItemKind::Const(member) => self.unstable_parts(&member.define_opaque, None),
            _ => {}
        }
        self.item(Scope::Member, &generics.params, inputs, |this| {
            if is_of_trait {
                let (name, node) = (this.ident(name), this.node(item.id, name.span));
                this.say(Event::Member(name, kind, node));
            }
            match &item.kind {
                AssocItemKind::Const(member) => this.constant_item(member, Constant::Free),
                _ => visit::walk_assoc_item(this, item, AssocCtxt::Trait),
            }
        });
    }

    fn constant_item(&mut self, item: &'ast ast::ConstItem, constant: Constant) {
        self.visit_generics(&item.generics);
        self.visit_ty(&item.ty);
        if let Some(body) = &item.body {
            self.constant(body, constant);
        }
    }

    fn unstable_parts(
        &mut self,
        opaque: &Option<rustc_data_structures::thin_vec::ThinVec<(NodeId, ast::Path)>>,
        foreign: Option<&ast::EiiImpl>,
    ) {
        opaque.iter().flatten().for_each(|(node, path)| self.path_alone(*node, path, PathUse::Opaque));
        if let Some(foreign) = foreign {
            match &foreign.known_eii_macro_resolution {
                Some(path) => self.path_alone(foreign.node_id, path, PathUse::External),
                None => self.path_alone(foreign.node_id, &foreign.eii_macro_path, PathUse::Macro),
            }
        }
    }

    fn restriction(&mut self, restriction: &ast::RestrictionKind) {
        if let ast::RestrictionKind::Restricted { path, id, .. } = restriction {
            self.path_alone(*id, path, PathUse::Module);
        }
    }

    fn import(&mut self, tree: &ast::UseTree) {
        if let [first, rest @ ..] = tree.prefix.segments.as_slice() {
            if first.ident.is_path_segment_keyword() || first.ident.span.is_rust_2015() {
                return;
            }
            let is_alone = rest.is_empty() && matches!(tree.kind, ast::UseTreeKind::Simple(_));
            let name = self.ident(first.ident);
            self.say(Event::Import(name, if is_alone { &[Space::Types, Space::Values] } else { &[Space::Types] }));
        } else if let ast::UseTreeKind::Nested { items, .. } = &tree.kind {
            items.iter().for_each(|item| self.import(&item.inner));
        }
    }
}

/// What the compiler wrote, and whether Scalpel writes it too when it expands the crate by itself.
#[derive(Clone, Copy, PartialEq, Eq)]
enum OfCompiler {
    Derived,
    /// The `impl` of a derive that Scalpel does not know, or the list of functions behind a macro crate.
    Unwritten,
}

fn of_compiler(names: &mut Told<'_>, item: &ast::Item) -> Option<OfCompiler> {
    let data = item.span.ctxt().outer_expn_data();
    match data.kind {
        ExpnKind::AstPass(AstPass::ProcMacroHarness) => Some(OfCompiler::Unwritten),
        ExpnKind::Macro(MacroKind::Derive, _) => {
            let world = &mut names.world;
            let of_macro = data.macro_def_id?;
            let builtin = if of_macro.is_local() {
                world.builtin_of_crate(of_macro)
            } else {
                let of_macro = world.def(of_macro);
                world.facts(of_macro).builtin
            };
            let builtin = builtin?;
            let is_written = frc_scalpel::expand::writes(world.words.text(builtin));
            Some(if is_written { OfCompiler::Derived } else { OfCompiler::Unwritten })
        }
        _ => None,
    }
}

/// Whether a derive wrote what stands there.
fn is_derived(span: Span) -> bool {
    matches!(span.ctxt().outer_expn_data().kind, ExpnKind::Macro(MacroKind::Derive, _))
}

/// Whether a pattern matches nothing, because `!` is in it.
fn is_never(pattern: &ast::Pat) -> bool {
    let mut is_never = false;
    pattern.walk(&mut |part| {
        match &part.kind {
            PatKind::Never => is_never = true,
            PatKind::Or(parts) => is_never |= parts.iter().all(self::is_never),
            _ => return true,
        }
        false
    });
    is_never
}

/// Whether this names a function without generic arguments. Then some of its arguments may have to be constants.
fn is_plain_path(function: &ast::Expr) -> bool {
    let ExprKind::Path(None, path) = &function.kind else { return false };
    path.segments.last().is_some_and(|last| last.args.is_none())
}

/// Notes all nodes in something.
struct Nodes<'a>(&'a mut FxHashSet<u32>);

impl Visitor<'_> for Nodes<'_> {
    fn visit_id(&mut self, node: NodeId) {
        self.0.insert(node.as_u32());
    }
}

impl<'ast> Visitor<'ast> for Bodies<'_, '_> {
    fn visit_attribute(&mut self, _: &'ast ast::Attribute) {}

    fn visit_vis(&mut self, vis: &'ast ast::Visibility) {
        // The other walk had to know it at once.
        visit::walk_vis(&mut Nodes(&mut self.events.others), vis);
    }

    fn visit_item(&mut self, item: &'ast ast::Item) {
        let of_compiler = of_compiler(self.names, item);
        if of_compiler == Some(OfCompiler::Derived) {
            let (call, text) = (item.span.ctxt().outer_expn(), item_to_string(item));
            match self.events.derived.last_mut() {
                Some((last, before)) if *last == call => *before += &text,
                _ => self.events.derived.push((call, text)),
            }
        }
        let is_unwritten = of_compiler == Some(OfCompiler::Unwritten);
        if is_unwritten {
            self.say(Event::StartUnwritten);
            self.in_unwritten = true;
        }
        self.add_item(kept::of_item(&item.kind), item.id);
        self.visit_vis(&item.vis);
        match &item.kind {
            ItemKind::TyAlias(alias) => {
                self.item(Scope::Item, &alias.generics.params, &[], |this| visit::walk_item(this, item));
            }
            ItemKind::Fn(function) => {
                self.unstable_parts(&function.define_opaque, function.eii_impl.as_deref());
                let (params, inputs) = (&function.generics.params, &function.sig.decl.inputs);
                self.item(Scope::Item, params, inputs, |this| visit::walk_item(this, item));
            }
            ItemKind::Enum(_, generics, _) | ItemKind::Struct(_, generics, _) | ItemKind::Union(_, generics, _) => {
                let before = std::mem::replace(&mut self.in_type, true);
                self.item(Scope::Item, &generics.params, &[], |this| {
                    this.say(Event::OwnType(local(DefKind::SelfType, item.id)));
                    visit::walk_item(this, item);
                });
                self.in_type = before;
            }
            ItemKind::Impl(implementation) => self.implementation(item, implementation),
            ItemKind::Trait(item_trait) => {
                self.restriction(&item_trait.impl_restriction.kind);
                self.item(Scope::Item, &item_trait.generics.params, &[], |this| {
                    this.say(Event::OwnType(local(DefKind::SelfParam, item.id)));
                    this.visit_generics(&item_trait.generics);
                    let bounds = item_trait.bounds.iter();
                    bounds.for_each(|bound| this.visit_param_bound(bound, BoundKind::SuperTraits));
                    item_trait.items.iter().for_each(|member| this.member(member, false));
                });
            }
            ItemKind::TraitAlias(alias) => self.item(Scope::Item, &alias.generics.params, &[], |this| {
                this.say(Event::OwnType(local(DefKind::SelfParam, item.id)));
                this.visit_generics(&alias.generics);
                alias.bounds.iter().for_each(|bound| this.visit_param_bound(bound, BoundKind::Bound));
            }),
            ItemKind::Mod(..) => {
                let module = self.names.known_module(local(DefKind::Module, item.id));
                let module = module.expect("the other walk came past it");
                let before = self.last_macro;
                self.scope(Scope::Module(module), |this| visit::walk_item(this, item));
                let is_open = |attribute: &ast::Attribute| {
                    attribute.has_name(sym::macro_use) || attribute.has_name(sym::macro_escape)
                };
                if !item.attrs.iter().any(is_open) {
                    self.last_macro(before);
                }
            }
            ItemKind::Static(constant) => {
                self.unstable_parts(&constant.define_opaque, constant.eii_impl.as_deref());
                self.scope(Scope::Item, |this| {
                    this.visit_ty(&constant.ty);
                    if let Some(value) = &constant.expr {
                        this.constant(value, Constant::Item);
                    }
                });
            }
            ItemKind::Const(constant) => {
                self.unstable_parts(&constant.define_opaque, None);
                self.item(Scope::Item, &constant.generics.params, &[], |this| {
                    this.constant_item(constant, Constant::Item);
                });
            }
            ItemKind::ConstBlock(constant) => self.scope(Scope::Item, |this| {
                let scope = Scope::Constant { sees: [true; 2], is_item: false };
                this.scope(scope, |this| this.visit_block(&constant.block));
            }),
            ItemKind::Use(tree) => {
                self.import(tree);
                visit::walk_item(&mut Nodes(&mut self.events.others), item);
            }
            ItemKind::ForeignMod(_) | ItemKind::GlobalAsm(_) => visit::walk_item(self, item),
            ItemKind::MacroDef(_, definition) => {
                if definition.macro_rules {
                    self.last_macro(Some(local(DefKind::Error, item.id).number));
                }
                if let Some(declaration) = &definition.eii_declaration {
                    self.path_alone(item.id, &declaration.foreign_item, PathUse::External);
                }
            }
            ItemKind::ExternCrate(..) => {}
            ItemKind::Delegation(_) | ItemKind::TestBinderConstraints(_) => {
                visit::walk_item(&mut Nodes(&mut self.events.left), item);
            }
            ItemKind::MacCall(_) | ItemKind::DelegationMac(_) => unreachable!("rustc has expanded it"),
        }
        if is_unwritten {
            self.say(Event::EndUnwritten);
            self.in_unwritten = false;
        }
    }

    fn visit_foreign_item(&mut self, item: &'ast ast::ForeignItem) {
        self.add_item(kept::of_foreign(&item.kind), item.id);
        self.visit_vis(&item.vis);
        let params = match &item.kind {
            ast::ForeignItemKind::Fn(function) => &function.generics.params[..],
            ast::ForeignItemKind::TyAlias(alias) => &alias.generics.params,
            _ => &[],
        };
        self.item(Scope::Item, params, &[], |this| visit::walk_item(this, item));
    }

    fn visit_fn(&mut self, function: FnKind<'ast>, _: &ast::AttrVec, _: Span, _: NodeId) {
        let has_body =
            !matches!(function, FnKind::Fn(visit::FnCtxt::Foreign, ..) | FnKind::Fn(_, _, ast::Fn { body: None, .. }));
        if has_body {
            self.say(Event::Open(Scope::Function));
        }
        match function {
            FnKind::Fn(_, _, ast::Fn { sig, generics, contract, body, .. }) => {
                let ast::FnDecl { inputs, output } = &*sig.decl;
                self.visit_generics(generics);
                inputs.iter().filter(|input| input.is_const_param()).for_each(|input| self.type_of_param(&input.ty));
                self.signature(inputs, output, has_body);
                if has_body {
                    contract.iter().for_each(|contract| self.visit_contract(contract));
                    body.iter().for_each(|body| self.visit_block(body));
                }
            }
            FnKind::Closure(binder, _, declaration, body) => {
                self.visit_closure_binder(binder);
                self.signature(&declaration.inputs, &declaration.output, true);
                self.visit_expr(body);
            }
        }
        if has_body {
            self.say(Event::Close);
        }
    }

    fn visit_generics(&mut self, generics: &'ast ast::Generics) {
        self.parts_of_params(&generics.params, self.in_type);
        generics.where_clause.predicates.iter().for_each(|predicate| self.visit_where_predicate(predicate));
    }

    fn visit_closure_binder(&mut self, binder: &'ast ast::ClosureBinder) {
        if let ast::ClosureBinder::For { generic_params, .. } = binder {
            self.parts_of_params(generic_params, self.in_type);
        }
    }

    fn visit_where_predicate(&mut self, predicate: &'ast ast::WherePredicate) {
        let WherePredicateKind::BoundPredicate(bound) = &predicate.kind else {
            return visit::walk_where_predicate(self, predicate);
        };
        self.binder(&bound.bound_generic_params, |this| {
            this.parts_of_params(&bound.bound_generic_params, false);
            this.visit_ty(&bound.bounded_ty);
            bound.bounds.iter().for_each(|bound| this.visit_param_bound(bound, BoundKind::Bound));
        });
    }

    fn visit_poly_trait_ref(&mut self, bound: &'ast ast::PolyTraitRef) {
        self.binder(&bound.bound_generic_params, |this| {
            this.parts_of_params(&bound.bound_generic_params, false);
            let ast::TraitRef { path, ref_id } = &bound.trait_ref;
            this.path(*ref_id, &None, path, PathUse::Bound);
            this.visit_trait_ref(&bound.trait_ref);
        });
    }

    fn visit_lifetime(&mut self, lifetime: &'ast ast::Lifetime, _: visit::LifetimeCtxt) {
        self.lifetime(Site::One(lifetime.id), lifetime.ident.span);
    }

    fn visit_precise_capturing_arg(&mut self, argument: &'ast ast::PreciseCapturingArg) {
        match argument {
            ast::PreciseCapturingArg::Lifetime(lifetime) => {
                self.lifetime(Site::One(lifetime.id), lifetime.ident.span);
            }
            ast::PreciseCapturingArg::Arg(path, node) => {
                let (name, node) = (self.ident(path.segments[0].ident), self.node(*node, path.span));
                self.say(Event::Captured(name, node));
                self.visit_path(path);
            }
        }
    }

    fn visit_generic_arg(&mut self, argument: &'ast ast::GenericArg) {
        match argument {
            ast::GenericArg::Lifetime(lifetime) => self.lifetime(Site::One(lifetime.id), lifetime.ident.span),
            // Only a derive writes the name of a parameter like this. It means the same as the path of everybody else.
            ast::GenericArg::Const(value)
                if is_derived(value.value.span) && value.value.is_potential_trivial_const_arg() =>
            {
                self.constant(&value.value, Constant::Argument);
            }
            ast::GenericArg::Const(value) => self.argument(value, Constant::Argument),
            ast::GenericArg::Type(ty) => {
                if let TyKind::Path(None, path) = &ty.kind
                    && let Some(name) = path.as_single_argless_ident()
                {
                    self.lifetimes_of_path(path);
                    let (name, node) = (self.ident(name), self.node(ty.id, ty.span));
                    self.say(Event::Argument(name, node));
                    self.visit_path(path);
                } else {
                    self.visit_ty(ty);
                }
            }
        }
    }

    fn visit_assoc_item_constraint(&mut self, constraint: &'ast ast::AssocItemConstraint) {
        constraint.gen_args.iter().for_each(|arguments| self.visit_generic_args(arguments));
        match &constraint.kind {
            ast::AssocItemConstraintKind::Equality { term: ast::Term::Ty(ty) } => self.visit_ty(ty),
            ast::AssocItemConstraintKind::Equality { term: ast::Term::Const(value) } => {
                self.argument(value, Constant::Argument);
            }
            ast::AssocItemConstraintKind::Bound { bounds } => {
                bounds.iter().for_each(|bound| self.visit_param_bound(bound, BoundKind::Bound));
            }
        }
    }

    fn visit_generic_args(&mut self, arguments: &'ast ast::GenericArgs) {
        if let ast::GenericArgs::Parenthesized(arguments) = arguments {
            // The parameters in `Fn(a: u8)` have names with a feature, but nothing sees them.
            arguments.inputs.iter().for_each(|input| self.visit_ty(&input.ty));
            return visit::walk_fn_ret_ty(self, &arguments.output);
        }
        visit::walk_generic_args(self, arguments);
    }

    fn visit_path_segment(&mut self, segment: &'ast ast::PathSegment) {
        self.events.others.insert(segment.id.as_u32());
        visit::walk_path_segment(self, segment);
    }

    fn visit_ty(&mut self, ty: &'ast ast::Ty) {
        match &ty.kind {
            TyKind::Path(of_type, path) => {
                let arguments = path.segments.last().and_then(|last| last.args.as_deref());
                if matches!(arguments, Some(ast::GenericArgs::ParenthesizedElided(_))) {
                    self.leave(ty.id);
                } else {
                    self.path(ty.id, of_type, path, PathUse::Type);
                }
                visit::walk_ty(self, ty);
            }
            TyKind::ImplicitSelf => {
                let node = self.node(ty.id, ty.span);
                self.say(Event::ImplicitSelf(node));
            }
            TyKind::FnPtr(pointer) => self.binder(&pointer.generic_params, |this| {
                this.parts_of_params(&pointer.generic_params, false);
                this.signature(&pointer.decl.inputs, &pointer.decl.output, false);
            }),
            TyKind::UnsafeBinder(binder) => self.binder(&binder.generic_params, |this| {
                this.parts_of_params(&binder.generic_params, false);
                this.visit_ty(&binder.inner_ty);
            }),
            TyKind::Ref(None, ..) | TyKind::PinnedRef(None, ..) => {
                self.lifetime(Site::Reference(ty.id), ty.span);
                visit::walk_ty(self, ty);
            }
            TyKind::Array(element, length) => {
                self.visit_ty(element);
                self.argument(length, Constant::Argument);
            }
            TyKind::ImplTrait(node, _) => {
                self.unnamed(*node);
                visit::walk_ty(self, ty);
            }
            TyKind::Gca(value) => {
                let scope = Scope::Constant { sees: [true; 2], is_item: false };
                self.scope(scope, |this| this.visit_expr(value));
            }
            _ => visit::walk_ty(self, ty),
        }
    }

    fn visit_ty_pat(&mut self, pattern: &'ast ast::TyPat) {
        match &pattern.kind {
            ast::TyPatKind::Range(start, end, _) => {
                start.iter().chain(end).for_each(|value| self.argument(value, Constant::Argument));
            }
            ast::TyPatKind::Or(patterns) => patterns.iter().for_each(|pattern| self.visit_ty_pat(pattern)),
            ast::TyPatKind::NotNull | ast::TyPatKind::Err(_) => {}
        }
    }

    fn visit_variant(&mut self, variant: &'ast ast::Variant) {
        self.visit_vis(&variant.vis);
        self.visit_variant_data(&variant.data);
        if let Some(value) = &variant.disr_expr {
            self.argument(value, Constant::Discriminant);
        }
    }

    fn visit_field_def(&mut self, field: &'ast ast::FieldDef) {
        self.visit_vis(&field.vis);
        self.restriction(&field.mut_restriction().kind);
        self.visit_ty(&field.ty);
        if let Some(value) = field.default_value() {
            self.constant(&value.value, Constant::Free);
        }
    }

    fn visit_anon_const(&mut self, _: &'ast ast::AnonConst) {
        unreachable!("a constant that rustc does not expect here either");
    }

    fn visit_block(&mut self, block: &'ast ast::Block) {
        let module = self.names.world.blocks.get(&block.id).copied();
        let before = self.last_macro;
        self.scope(Scope::Block(module), |this| {
            let mut macros = 0;
            for stmt in &block.stmts {
                if let StmtKind::Item(item) = &stmt.kind
                    && let ItemKind::MacroDef(..) = item.kind
                {
                    macros += 1;
                    this.say(Event::Open(Scope::Rules(local(DefKind::Error, item.id).number)));
                }
                this.visit_stmt(stmt);
            }
            (0..macros).for_each(|_| this.say(Event::Close));
        });
        self.last_macro(before);
    }

    fn visit_local(&mut self, local: &'ast ast::Local) {
        local.ty.iter().for_each(|ty| self.visit_ty(ty));
        if let Some((value, otherwise)) = local.kind.init_else_opt() {
            self.visit_expr(value);
            otherwise.iter().for_each(|block| self.visit_block(block));
        }
        self.pattern(&local.pat, Event::EndPattern);
    }

    fn visit_arm(&mut self, arm: &'ast ast::Arm) {
        self.scope(Scope::Plain, |this| {
            this.pattern(&arm.pat, Event::EndPattern);
            arm.guard.iter().for_each(|guard| this.visit_expr(&guard.cond));
            arm.body.iter().for_each(|body| this.visit_expr(body));
        });
    }

    fn visit_pat(&mut self, pattern: &'ast ast::Pat) {
        match &pattern.kind {
            PatKind::Ident(mode, name, inner) => {
                let is_plain = inner.is_none() && *mode == ast::BindingMode::NONE;
                let is_plain = is_plain && self.names.world.wrong != Some(Wrong::Constants);
                let ast::BindingMode(by_ref, mutable) = mode;
                let of_ref = match by_ref {
                    ast::ByRef::No => 0,
                    ast::ByRef::Yes(pinned, mutable) => {
                        1 + u8::from(mutable.is_mut()) + 2 * u8::from(*pinned == ast::Pinnedness::Pinned)
                    }
                };
                let new = NewName {
                    name: self.ident(*name),
                    is_plain,
                    mode: of_ref * 2 + u8::from(mutable.is_mut()),
                    in_params: self.in_params,
                    node: self.node(pattern.id, name.span),
                };
                self.say(Event::NewName(new));
            }
            PatKind::TupleStruct(of_type, path, _) => self.path(pattern.id, of_type, path, PathUse::TuplePattern),
            PatKind::Path(of_type, path) => self.path(pattern.id, of_type, path, PathUse::Pattern),
            PatKind::Struct(of_type, path, ..) => self.path(pattern.id, of_type, path, PathUse::Struct),
            PatKind::Or(parts) => {
                self.say(Event::StartAlternatives);
                for part in parts {
                    self.say(Event::StartAlternative);
                    self.visit_pat(part);
                    self.say(Event::EndAlternative(is_never(part)));
                }
                self.say(Event::EndAlternatives);
                return;
            }
            PatKind::Guard(inner, guard) => {
                self.say(Event::StartGuarded);
                self.visit_pat(inner);
                self.say(Event::OpenGuard);
                self.visit_expr(&guard.cond);
                self.say(Event::Close);
                self.say(Event::EndGuarded);
                return;
            }
            _ => {}
        }
        visit::walk_pat(self, pattern);
    }

    fn visit_expr(&mut self, expr: &'ast ast::Expr) {
        match &expr.kind {
            &ExprKind::Lit(literal) => self.literal(Literal::Written(literal), expr.span),
            &ExprKind::IncludedBytes(bytes) => self.literal(Literal::Bytes(bytes), expr.span),
            ExprKind::FormatArgs(format) => {
                self.literal(Literal::Format(format.template.clone()), expr.span);
                visit::walk_expr(self, expr);
            }
            ExprKind::Path(of_type, path) => {
                self.path(expr.id, of_type, path, PathUse::Value);
                visit::walk_expr(self, expr);
            }
            ExprKind::MethodCall(..) => {
                self.traits(expr.id, expr.span);
                visit::walk_expr(self, expr);
            }
            ExprKind::Struct(made) => {
                self.path(expr.id, &made.qself, &made.path, PathUse::Struct);
                made.qself.iter().for_each(|of_type| self.visit_ty(&of_type.ty));
                self.visit_path(&made.path);
                made.fields.iter().for_each(|field| self.visit_expr(&field.expr));
                if let ast::StructRest::Base(base) = &made.rest {
                    self.visit_expr(base);
                }
            }
            ExprKind::Break(Some(label), _) | ExprKind::Continue(Some(label)) => {
                self.jump(*label, expr.id);
                visit::walk_expr(self, expr);
            }
            ExprKind::Let(pattern, value, _, recovered) => {
                self.visit_expr(value);
                let is_wrong = matches!(recovered, ast::Recovered::Yes(_));
                let end = if is_wrong { Event::LosePattern } else { Event::EndPattern };
                self.pattern(pattern, end);
            }
            ExprKind::Move(..) if self.features().move_expr() => {
                visit::walk_expr(&mut Nodes(&mut self.events.left), expr);
            }
            ExprKind::If(condition, then, otherwise) => {
                self.scope(Scope::Plain, |this| {
                    this.visit_expr(condition);
                    this.visit_block(then);
                });
                otherwise.iter().for_each(|otherwise| self.visit_expr(otherwise));
            }
            ExprKind::Loop(block, label, _) => self.labeled(*label, expr.id, |this| this.visit_block(block)),
            ExprKind::Block(block, label) => self.labeled(*label, block.id, |this| this.visit_block(block)),
            ExprKind::While(condition, block, label) => self.labeled(*label, expr.id, |this| {
                this.scope(Scope::Plain, |this| {
                    this.visit_expr(condition);
                    this.visit_block(block);
                });
            }),
            ExprKind::ForLoop(for_loop) => {
                let ast::ForLoop { pat, iter, body, label, .. } = &**for_loop;
                self.visit_expr(iter);
                self.scope(Scope::Plain, |this| {
                    this.pattern(pat, Event::EndPattern);
                    this.labeled(*label, expr.id, |this| this.visit_block(body));
                });
            }
            ExprKind::Closure(closure) => {
                self.unnamed(expr.id);
                match &closure.binder {
                    ast::ClosureBinder::NotPresent => visit::walk_expr(self, expr),
                    ast::ClosureBinder::For { generic_params, .. } => {
                        self.binder(generic_params, |this| visit::walk_expr(this, expr));
                    }
                }
            }
            ExprKind::Gen(..) => {
                self.unnamed(expr.id);
                self.scope(Scope::Function, |this| visit::walk_expr(this, expr));
            }
            ExprKind::Repeat(element, length) => {
                self.visit_expr(element);
                self.argument(length, Constant::Repeated);
            }
            ExprKind::ConstBlock(value) => self.constant(&value.value, Constant::Free),
            ExprKind::Call(function, inputs) if is_plain_path(function) && !inputs.is_empty() => {
                self.visit_expr(function);
                self.say(Event::StartCall);
                for (at, input) in inputs.iter().enumerate() {
                    let node = self.node(input.id, input.span);
                    self.say(Event::StartInput(at as u32, self.may_have_params(input), node));
                    self.visit_expr(input);
                    self.say(Event::EndInput);
                }
                self.say(Event::EndCall);
            }
            _ => visit::walk_expr(self, expr),
        }
    }

    fn visit_inline_asm(&mut self, asm: &'ast ast::InlineAsm) {
        for (operand, _) in &asm.operands {
            match operand {
                ast::InlineAsmOperand::In { expr, .. } | ast::InlineAsmOperand::InOut { expr, .. } => {
                    self.visit_expr(expr);
                }
                ast::InlineAsmOperand::Out { expr, .. } => expr.iter().for_each(|expr| self.visit_expr(expr)),
                ast::InlineAsmOperand::SplitInOut { in_expr, out_expr, .. } => {
                    self.visit_expr(in_expr);
                    out_expr.iter().for_each(|expr| self.visit_expr(expr));
                }
                ast::InlineAsmOperand::Const { anon_const, .. } => self.constant(&anon_const.value, Constant::Free),
                ast::InlineAsmOperand::Sym { sym } => self.scope(Scope::Symbol, |this| {
                    this.path(sym.id, &sym.qself, &sym.path, PathUse::Value);
                    visit::walk_inline_asm_sym(this, sym);
                }),
                ast::InlineAsmOperand::Label { block } => self.visit_block(block),
            }
        }
    }
}

impl Resolve<'_> {
    /// Every path of the crate must mean the same in both, and every jump must lead to the same place.
    pub(super) fn compare_bodies(&mut self, nodes: &ResolverAstLowering<'_>) {
        let theirs = nodes.partial_res_map.items().map(|(node, found)| (node.as_u32(), *found));
        let theirs = theirs.into_sorted_stable_ord_by_key(|(node, _)| node);
        let mut theirs: BTreeMap<u32, _> = theirs.into_iter().collect();
        let paths = std::mem::take(&mut self.meanings.paths);
        let labels = std::mem::take(&mut self.meanings.labels);
        let mut counts = [0; 3];
        for (node, ours) in paths {
            let found = theirs.remove(&node);
            let found = found.map(|found| Resolved {
                def: self.meaning(found.base_res()),
                left: found.unresolved_segments() as u32,
            });
            if found == Some(ours) {
                counts[usize::from(ours.def.kind == DefKind::Local)] += 1;
            } else {
                let what = format!("{ours:?}, and {found:?} in rustc");
                with_seen(|seen| seen.find("another path", &self.text_of(node), what));
            }
        }
        for owner in owners(nodes) {
            let jumps = owner.label_res_map.items().map(|(node, target)| (node.as_u32(), target.as_u32()));
            self.jumps.extend(jumps.into_sorted_stable_ord_by_key(|(node, _)| node));
        }
        for (node, ours) in labels {
            let found = self.jumps.remove(&node);
            if found == ours {
                counts[2] += 1;
            } else {
                let what = format!("{ours:?}, and {found:?} in rustc");
                with_seen(|seen| seen.find("another label", &self.text_of(node), what));
            }
        }
        let Events { others, left, .. } = &self.events;
        let missed = theirs.keys().filter(|node| !others.contains(node) && !left.contains(node));
        let missed: Vec<_> = missed.chain(self.jumps.keys()).map(|&node| self.text_of(node)).collect();
        with_seen(|seen| {
            let [paths, locals, jumps] = counts;
            (seen.paths, seen.locals, seen.jumps) = (paths, locals, jumps);
            seen.left_paths = theirs.keys().filter(|node| left.contains(node)).count() as u64;
            missed.iter().for_each(|place| seen.find("a path only in rustc", place, String::new()));
        });
    }

    /// The meaning of a path in Scalpel's terms.
    fn meaning(&mut self, found: Res<NodeId>) -> Def {
        let world = &mut self.names.world;
        let (kind, def) = match found {
            Res::Local(node) => return local(DefKind::Local, node),
            Res::SelfTyParam { trait_ } => (DefKind::SelfParam, trait_),
            Res::SelfTyAlias { alias_to, .. } => (DefKind::SelfType, alias_to),
            Res::SelfCtor(of_impl) => (DefKind::SelfConstructor, of_impl),
            other => return world.res(other).unwrap_or(Def::ERROR),
        };
        Def { kind, number: world.number(def) }
    }

    fn text_of(&self, node: u32) -> String {
        self.events.text_of(self.tcx, node)
    }
}
