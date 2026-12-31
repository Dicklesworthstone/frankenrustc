//! rustc's syntax tree of a file, written as ours: the same nodes in the same order with the same flags and tokens.
//!
//! This is where the two are told to mean the same, so it says nothing with a default. What rustc's tree does not keep,
//! such as the `:` in `trait A: {}`, is looked up in the tokens.

use frc_scalpel::parse::{Slot, Tree};
use frc_scalpel::token::{Kind, Tokens, Word};
use frc_scalpel::tree::{self, Node, NodeKind};
use rustc_ast::ast;
use rustc_ast::token::TokenKind;
use rustc_ast::tokenstream::TokenStream;
use rustc_ast::visit::{self, Visitor};
use rustc_expand::expand::{AstFragment, AstFragmentKind, parse_ast_fragment};
use rustc_parse::parser::Parser;
use rustc_session::parse::ParseSess;
use rustc_span::{BytePos, Ident, Span, Spanned, kw};

/// The token at a place, and whether the place is behind the first sign of it.
type At = (u32, u16);

pub struct Theirs<'a> {
    tokens: &'a Tokens,
    nodes: Vec<Node>,
}

/// The nodes for a whole file.
pub fn nodes(tokens: &Tokens, file: &ast::Crate) -> Vec<Node> {
    let mut this = Theirs { tokens, nodes: Vec::new() };
    this.node(NodeKind::File, (0, 0), 0, |this| {
        this.inner(&file.attrs);
        file.items.iter().for_each(|item| this.module_item(item));
    });
    let mut all = Attributes(0);
    visit::walk_crate(&mut all, file);
    this.finish(all)
}

/// The places where a macro can be called, as we name them and as rustc does.
pub const SLOTS: [(Slot, AstFragmentKind); 9] = [
    (Slot::Items, AstFragmentKind::Items),
    (Slot::TraitItems, AstFragmentKind::TraitItems),
    (Slot::ImplItems, AstFragmentKind::ImplItems),
    (Slot::ForeignItems, AstFragmentKind::ForeignItems),
    (Slot::Statements, AstFragmentKind::Stmts),
    (Slot::Expr, AstFragmentKind::Expr),
    (Slot::MaybeExpr, AstFragmentKind::OptExpr),
    (Slot::Type, AstFragmentKind::Ty),
    (Slot::Pattern, AstFragmentKind::Pat),
];

/// Reads what a macro made with rustc's own function for that. Errors are reported to the session. For what is done with
/// the rest, see `ParserAnyMacro::make` in `rustc_expand/src/mbe/macro_rules.rs`.
pub fn read(session: &ParseSess, tokens: TokenStream, slot: Slot) -> Option<AstFragment> {
    let (_, kind) = SLOTS[slot as usize];
    let mut parser = Parser::new(session, tokens, None);
    let made = parse_ast_fragment(&mut parser, kind).map_err(|error| error.emit()).ok()?;
    if slot == Slot::Expr && parser.token == TokenKind::Semi {
        parser.bump();
    }
    if parser.token != TokenKind::Eof {
        session.dcx().err("the macro made more than fits");
        return None;
    }
    Some(made)
}

/// The nodes for what a macro made, one tree behind the other.
pub fn made(tokens: &Tokens, made: &AstFragment) -> Vec<Node> {
    let mut this = Theirs { tokens, nodes: Vec::new() };
    match made {
        AstFragment::Items(items) => items.iter().for_each(|item| this.module_item(item)),
        AstFragment::TraitItems(items) | AstFragment::ImplItems(items) => {
            items.iter().for_each(|item| this.member(item));
        }
        AstFragment::ForeignItems(items) => items.iter().for_each(|item| this.foreign_item(item)),
        AstFragment::Stmts(statements) => this.statements(statements),
        AstFragment::Expr(expr) => _ = this.expr(expr),
        AstFragment::OptExpr(expr) => this.exprs(expr),
        AstFragment::Ty(ty) => this.ty(ty),
        AstFragment::Pat(pat) => this.pat(pat),
        _ => panic!("no macro is called for this"),
    }
    let mut all = Attributes(0);
    made.visit_with(&mut all);
    this.finish(all)
}

/// Counts them.
struct Attributes(usize);

impl<'a> Visitor<'a> for Attributes {
    fn visit_attribute(&mut self, attribute: &'a ast::Attribute) {
        self.0 += 1;
        visit::walk_attribute(self, attribute);
    }
}

fn when(is_so: bool, flag: u16) -> u16 {
    if is_so { flag } else { 0 }
}

impl Theirs<'_> {
    /// The nodes, which have to hold all attributes of rustc's tree. Outer and inner ones are in one list there, and each
    /// place takes only those that it expects.
    fn finish(self, all: Attributes) -> Vec<Node> {
        let ours = self.nodes.iter().filter(|node| matches!(node.kind, NodeKind::Attr | NodeKind::Doc)).count();
        assert_eq!(ours, all.0, "attributes of rustc are missing");
        self.nodes
    }

    // Places.

    fn kind(&self, token: u32) -> Kind {
        self.tokens.list[token as usize].kind
    }

    fn is(&self, token: u32, word: Word) -> bool {
        self.tokens.list[token as usize].is(word)
    }

    /// The token that has this byte.
    fn exact(&self, byte: BytePos) -> At {
        let token = self.tokens.starts.partition_point(|&start| start <= byte.0) - 1;
        let place = self.tokens.place(token as u32);
        assert!(place.contains(&(byte.0 as usize)) || byte.0 as usize == place.end, "byte {} is in no token", byte.0);
        (token as u32, when(place.start < byte.0 as usize, tree::SECOND))
    }

    /// The same, behind the attributes that start there.
    fn at(&self, byte: BytePos) -> At {
        let at = self.exact(byte);
        (self.behind_attributes(at.0), at.1)
    }

    fn behind_attributes(&self, mut token: u32) -> u32 {
        loop {
            token = match self.kind(token) {
                Kind::OuterLineDoc | Kind::OuterBlockDoc => token + 1,
                Kind::Pound => self.tokens.partner(token + 1) + 1,
                _ => return token,
            };
        }
    }

    /// The first token that starts at this byte or later.
    fn next(&self, byte: BytePos) -> u32 {
        self.tokens.starts.partition_point(|&start| start < byte.0) as u32
    }

    /// The first token of an item behind its attributes and visibility.
    fn head(&self, visibility: &ast::Visibility, span: Span) -> u32 {
        match visibility.kind {
            ast::VisibilityKind::Inherited => self.at(span.lo()).0,
            _ => self.next(visibility.span.hi()),
        }
    }

    fn find(&self, from: u32, word: Word) -> u32 {
        (from..).find(|&token| self.is(token, word)).expect("the word is there")
    }

    // Nodes.

    fn node(&mut self, kind: NodeKind, at: At, flags: u16, children: impl FnOnce(&mut Self)) -> usize {
        let slot = self.nodes.len();
        self.nodes.push(Node { kind, count: 0, flags: flags | at.1, token: at.0, size: 0 });
        children(self);
        self.nodes[slot].size = (self.nodes.len() - slot) as u32;
        slot
    }

    fn leaf(&mut self, kind: NodeKind, at: At, flags: u16) {
        self.node(kind, at, flags, |_| ());
    }

    // Attributes.

    fn outer(&mut self, attributes: &[ast::Attribute]) {
        attributes.iter().filter(|one| one.style == ast::AttrStyle::Outer).for_each(|one| self.attribute(one, 0));
    }

    fn inner(&mut self, attributes: &[ast::Attribute]) {
        let inner = attributes.iter().filter(|one| one.style == ast::AttrStyle::Inner);
        inner.for_each(|one| self.attribute(one, tree::INNER));
    }

    fn attribute(&mut self, attribute: &ast::Attribute, flags: u16) {
        let at = self.exact(attribute.span.lo());
        match &attribute.kind {
            ast::AttrKind::DocComment(..) => self.leaf(NodeKind::Doc, at, flags),
            ast::AttrKind::Normal(normal) => {
                let item = &normal.item;
                let flags = flags | when(matches!(item.unsafety, ast::Safety::Unsafe(_)), tree::UNSAFE);
                self.node(NodeKind::Attr, at, flags, |this| {
                    this.path(&item.path);
                    match &item.args {
                        ast::AttrArgs::Empty => {}
                        ast::AttrArgs::Delimited(arguments) => this.group(arguments),
                        ast::AttrArgs::Eq { expr, .. } => _ = this.expr(expr),
                    }
                });
            }
            other => panic!("a parser does not make {other:?}"),
        }
    }

    fn group(&mut self, arguments: &ast::DelimArgs) {
        self.leaf(NodeKind::Group, self.exact(arguments.dspan.open.lo()), 0);
    }

    // Items.

    fn visibility(&mut self, visibility: &ast::Visibility) {
        let at = |this: &Self| this.exact(visibility.span.lo());
        match &visibility.kind {
            ast::VisibilityKind::Inherited => {}
            ast::VisibilityKind::Public => self.leaf(NodeKind::Visibility, at(self), 0),
            ast::VisibilityKind::Restricted { path, shorthand, .. } => {
                let flags = when(!shorthand, tree::IN);
                self.node(NodeKind::Visibility, at(self), flags, |this| this.path(path));
            }
        }
    }

    /// `word(path)`, or nothing.
    fn restriction(&mut self, kind: &ast::RestrictionKind) {
        if let ast::RestrictionKind::Restricted { path, shorthand, .. } = kind {
            let first = self.exact(path.span.lo()).0;
            // `mut(crate)` or `mut(in path)`.
            let word = first - if *shorthand { 2 } else { 3 };
            let flags = when(!shorthand, tree::IN);
            self.node(NodeKind::Restriction, (word, 0), flags, |this| this.path(path));
        }
    }

    fn module_item(&mut self, item: &ast::Item) {
        use ast::ItemKind as Theirs;
        let (attributes, visibility) = (&item.attrs[..], &item.vis);
        let head = self.head(visibility, item.span);
        let before = |this: &mut Self| {
            this.outer(attributes);
            this.visibility(visibility);
        };
        // rustc calls the block in `const { }` `_`, a name that is not in the text.
        let name = item.kind.ident().filter(|name| !name.span.is_dummy()).map(|name| self.exact(name.span.lo()));
        match &item.kind {
            Theirs::ExternCrate(original, name) => {
                let at = (self.find(head, Word::Crate) + 1, 0);
                self.node(NodeKind::ExternCrate, at, 0, |this| {
                    before(this);
                    if original.is_some() {
                        this.leaf(NodeKind::Rename, this.exact(name.span.lo()), 0);
                    }
                });
            }
            Theirs::Use(tree) => {
                self.node(NodeKind::Use, (head, 0), 0, |this| {
                    before(this);
                    this.use_tree(tree);
                });
            }
            Theirs::Static(item) => self.static_item(item, before),
            Theirs::Const(item) => self.constant(item, before),
            Theirs::ConstBlock(item) => {
                self.node(NodeKind::ConstItem, (head, 0), 0, |this| {
                    before(this);
                    this.block(&item.block, attributes);
                });
            }
            Theirs::Fn(function) => self.function(function, attributes, before),
            Theirs::Mod(safety, _, kind) => {
                let is_loaded = matches!(kind, ast::ModKind::Loaded(..));
                let flags = safety_flag(safety) | when(is_loaded, tree::LOADED);
                self.node(NodeKind::Mod, name.unwrap(), flags, |this| {
                    before(this);
                    if let ast::ModKind::Loaded(items, ..) = kind {
                        this.inner(attributes);
                        items.iter().for_each(|item| this.module_item(item));
                    }
                });
            }
            Theirs::ForeignMod(block) => {
                self.node(NodeKind::ForeignMod, (head, 0), safety_flag(&block.safety), |this| {
                    before(this);
                    let word = this.find(head, Word::Extern);
                    this.abi((word, 0), block.abi.as_ref());
                    this.inner(attributes);
                    block.items.iter().for_each(|item| this.foreign_item(item));
                });
            }
            Theirs::TyAlias(alias) => self.alias(alias, before),
            Theirs::Enum(_, generics, definition) => {
                self.node(NodeKind::Enum, name.unwrap(), 0, |this| {
                    before(this);
                    this.generics(generics);
                    this.where_clause(&generics.where_clause);
                    definition.variants.iter().for_each(|variant| this.variant(variant));
                });
            }
            Theirs::Struct(_, generics, data) => {
                self.node(NodeKind::Struct, name.unwrap(), data_flag(data), |this| {
                    before(this);
                    this.generics(generics);
                    let is_tuple = matches!(data, ast::VariantData::Tuple(..));
                    if !is_tuple {
                        this.where_clause(&generics.where_clause);
                    }
                    data.fields().iter().for_each(|field| this.field(field));
                    if is_tuple {
                        this.where_clause(&generics.where_clause);
                    }
                });
            }
            Theirs::Union(_, generics, data) => {
                self.node(NodeKind::Union, name.unwrap(), 0, |this| {
                    before(this);
                    this.generics(generics);
                    this.where_clause(&generics.where_clause);
                    data.fields().iter().for_each(|field| this.field(field));
                });
            }
            Theirs::Trait(definition) => {
                let flags = const_flag(definition.constness)
                    | safety_flag(&definition.safety)
                    | when(definition.is_auto == ast::IsAuto::Yes, tree::AUTO);
                self.node(NodeKind::Trait, name.unwrap(), flags, |this| {
                    before(this);
                    this.restriction(&definition.impl_restriction.kind);
                    this.generics(&definition.generics);
                    this.bounds_behind(&definition.generics, &definition.bounds);
                    this.where_clause(&definition.generics.where_clause);
                    this.inner(attributes);
                    definition.items.iter().for_each(|item| this.member(item));
                });
            }
            Theirs::TraitAlias(alias) => {
                self.node(NodeKind::TraitAlias, name.unwrap(), const_flag(alias.constness), |this| {
                    before(this);
                    this.generics(&alias.generics);
                    // In `trait A<T>= B;`, the sign is the rest of `>=`.
                    let end = alias.generics.span.hi();
                    let last = this.exact(end).0;
                    let is_half = this.tokens.place(last).end > end.0 as usize;
                    let sign = if is_half { last } else { this.next(end) };
                    this.bounds(&alias.bounds, sign + 1);
                    this.where_clause(&alias.generics.where_clause);
                });
            }
            Theirs::Impl(definition) => self.implementation(definition, attributes, head, before),
            Theirs::MacCall(call) => _ = self.macro_call(call, before),
            Theirs::MacroDef(_, definition) if definition.macro_rules => {
                self.node(NodeKind::MacroRules, name.unwrap(), 0, |this| {
                    before(this);
                    this.group(&definition.body);
                });
            }
            Theirs::MacroDef(..) => {
                let name = name.unwrap();
                self.node(NodeKind::MacroDef, name, 0, |this| {
                    before(this);
                    // rustc makes one group of both, with a `=>` between them.
                    let mut token = name.0 + 1;
                    if this.kind(token) == Kind::OpenParen {
                        this.leaf(NodeKind::Group, (token, 0), 0);
                        token = this.tokens.partner(token) + 1;
                    }
                    this.leaf(NodeKind::Group, (token, 0), 0);
                });
            }
            Theirs::GlobalAsm(_)
            | Theirs::Delegation(_)
            | Theirs::DelegationMac(_)
            | Theirs::TestBinderConstraints(_) => {
                panic!("we do not read this item")
            }
        }
    }

    fn member(&mut self, item: &ast::AssocItem) {
        use ast::AssocItemKind as Theirs;
        let before = |this: &mut Self| {
            this.outer(&item.attrs);
            this.visibility(&item.vis);
        };
        match &item.kind {
            Theirs::Const(constant) => self.constant(constant, before),
            Theirs::Fn(function) => self.function(function, &item.attrs, before),
            Theirs::Type(alias) => self.alias(alias, before),
            Theirs::MacCall(call) => _ = self.macro_call(call, before),
            Theirs::Delegation(_) | Theirs::DelegationMac(_) => panic!("we do not read this item"),
        }
    }

    fn foreign_item(&mut self, item: &ast::ForeignItem) {
        use ast::ForeignItemKind as Theirs;
        let before = |this: &mut Self| {
            this.outer(&item.attrs);
            this.visibility(&item.vis);
        };
        match &item.kind {
            Theirs::Static(one) => self.static_item(one, before),
            Theirs::Fn(function) => self.function(function, &item.attrs, before),
            Theirs::TyAlias(alias) => self.alias(alias, before),
            Theirs::MacCall(call) => _ = self.macro_call(call, before),
        }
    }

    fn use_tree(&mut self, tree: &ast::UseTree) {
        let at = self.exact(tree.prefix.span.lo());
        let is_root = |segment: &ast::PathSegment| segment.ident.name == kw::PathRoot;
        let has_path = tree.prefix.segments.iter().any(|segment| !is_root(segment));
        let flags = when(!has_path && !tree.prefix.segments.is_empty(), tree::GLOBAL)
            | match &tree.kind {
                ast::UseTreeKind::Simple(_) => 0,
                ast::UseTreeKind::Glob(_) => tree::GLOB,
                ast::UseTreeKind::Nested { .. } => tree::NESTED,
            };
        self.node(NodeKind::UseTree, at, flags, |this| {
            if has_path {
                this.path(&tree.prefix);
            }
            match &tree.kind {
                ast::UseTreeKind::Simple(Some(name)) => {
                    this.leaf(NodeKind::Rename, this.exact(name.span.lo()), 0);
                }
                ast::UseTreeKind::Simple(None) | ast::UseTreeKind::Glob(_) => {}
                ast::UseTreeKind::Nested { items, .. } => items.iter().for_each(|one| this.use_tree(&one.inner)),
            }
        });
    }

    fn static_item(&mut self, item: &ast::StaticItem, before: impl FnOnce(&mut Self)) {
        let flags = safety_flag(&item.safety) | mut_flag(item.mutability);
        self.node(NodeKind::Static, self.exact(item.ident.span.lo()), flags, |this| {
            before(this);
            this.ty(&item.ty);
            this.exprs(&item.expr);
        });
    }

    fn constant(&mut self, item: &ast::ConstItem, before: impl FnOnce(&mut Self)) {
        let flags = default_flag(&item.defaultness);
        self.node(NodeKind::Const, self.exact(item.ident.span.lo()), flags, |this| {
            before(this);
            this.generics(&item.generics);
            this.ty(&item.ty);
            this.exprs(&item.body);
            this.where_clause(&item.generics.where_clause);
        });
    }

    fn alias(&mut self, alias: &ast::TyAlias, before: impl FnOnce(&mut Self)) {
        let flags = default_flag(&alias.defaultness);
        self.node(NodeKind::TypeAlias, self.exact(alias.ident.span.lo()), flags, |this| {
            before(this);
            this.generics(&alias.generics);
            this.bounds_behind(&alias.generics, &alias.bounds);
            this.where_clause(&alias.generics.where_clause);
            if let Some(ty) = &alias.ty {
                this.ty(ty);
            }
            this.where_clause(&alias.after_where_clause);
        });
    }

    fn function(&mut self, function: &ast::Fn, attributes: &[ast::Attribute], before: impl FnOnce(&mut Self)) {
        assert!(function.contract.is_none(), "we do not read contracts");
        let header = &function.sig.header;
        let flags = default_flag(&function.defaultness)
            | const_flag(header.constness)
            | safety_flag(&header.safety)
            | coroutine_flags(header.coroutine_marker.as_ref().map(|marker| marker.kind));
        self.node(NodeKind::Fn, self.exact(function.ident.span.lo()), flags, |this| {
            before(this);
            this.external(&header.ext);
            this.generics(&function.generics);
            this.signature(&function.sig.decl);
            this.where_clause(&function.generics.where_clause);
            if let Some(body) = &function.body {
                this.block(body, attributes);
            }
        });
    }

    fn external(&mut self, external: &ast::Extern) {
        match external {
            ast::Extern::None => {}
            ast::Extern::Implicit(span) => self.abi(self.exact(span.lo()), None),
            ast::Extern::Explicit(name, span) => self.abi(self.exact(span.lo()), Some(name)),
        }
    }

    fn abi(&mut self, word: At, name: Option<&ast::StrLit>) {
        self.leaf(NodeKind::Abi, name.map_or(word, |name| self.exact(name.span.lo())), 0);
    }

    fn implementation(
        &mut self,
        definition: &ast::Impl,
        attributes: &[ast::Attribute],
        head: u32,
        before: impl FnOnce(&mut Self),
    ) {
        let mut flags = const_flag(definition.constness);
        if let Some(header) = &definition.of_trait {
            flags |= tree::OF_TRAIT
                | default_flag(&header.defaultness)
                | safety_flag(&header.safety)
                | when(matches!(header.polarity, ast::ImplPolarity::Negative(_)), tree::NEGATIVE);
        }
        self.node(NodeKind::Impl, (self.find(head, Word::Impl), 0), flags, |this| {
            before(this);
            this.generics(&definition.generics);
            if let Some(header) = &definition.of_trait {
                this.path(&header.trait_ref.path);
            }
            this.ty(&definition.self_ty);
            this.where_clause(&definition.generics.where_clause);
            this.inner(attributes);
            definition.items.iter().for_each(|item| this.member(item));
        });
    }

    fn variant(&mut self, variant: &ast::Variant) {
        let at = self.exact(variant.ident.span.lo());
        self.node(NodeKind::Variant, at, data_flag(&variant.data), |this| {
            this.outer(&variant.attrs);
            this.visibility(&variant.vis);
            variant.data.fields().iter().for_each(|field| this.field(field));
            if let Some(value) = &variant.disr_expr {
                this.expr(&value.value);
            }
        });
    }

    fn field(&mut self, field: &ast::FieldDef) {
        let at = field.ident.map_or_else(|| self.at(field.ty.span.lo()), |name| self.exact(name.span.lo()));
        let extras = field.extras.as_deref();
        let flags = extras.map_or(0, |extras| safety_flag(&extras.safety));
        self.node(NodeKind::Field, at, flags, |this| {
            this.outer(&field.attrs);
            this.visibility(&field.vis);
            if let Some(extras) = extras {
                this.restriction(&extras.mut_restriction.kind);
            }
            this.ty(&field.ty);
            if let Some(value) = extras.and_then(|extras| extras.default.as_ref()) {
                this.expr(&value.value);
            }
        });
    }

    fn macro_call(&mut self, call: &ast::MacCall, before: impl FnOnce(&mut Self)) -> usize {
        let sign = self.next(call.path.span.hi());
        self.node(NodeKind::MacroCall, (sign, 0), 0, |this| {
            before(this);
            this.path(&call.path);
            this.group(&call.args);
        })
    }

    // Signatures.

    /// The parameters and the output.
    fn signature(&mut self, declaration: &ast::FnDecl) {
        declaration.inputs.iter().for_each(|param| self.param(param));
        self.output(&declaration.output);
    }

    fn output(&mut self, output: &ast::FnRetTy) {
        if let ast::FnRetTy::Ty(ty) = output {
            let sign = self.exact(ty.span.lo()).0 - 1;
            self.node(NodeKind::Output, (sign, 0), 0, |this| this.ty(ty));
        }
    }

    fn param(&mut self, param: &ast::Param) {
        if let Some(how) = param.to_self() {
            let (lifetime, ty, flags) = match &how.node {
                ast::SelfKind::Value(mutability) => (None, None, mut_flag(*mutability)),
                ast::SelfKind::Region(lifetime, mutability) => {
                    (lifetime.as_ref(), None, tree::REF | mut_flag(*mutability))
                }
                ast::SelfKind::Pinned(lifetime, mutability) => {
                    (lifetime.as_ref(), None, tree::REF | tree::PIN | mut_flag(*mutability))
                }
                ast::SelfKind::Explicit(ty, mutability) => (None, Some(ty), tree::TYPED | mut_flag(*mutability)),
            };
            let ast::PatKind::Ident(_, name, _) = &param.pat.kind else { panic!("it is called self") };
            self.node(NodeKind::SelfParam, self.exact(name.span.lo()), flags, |this| {
                this.outer(&param.attrs);
                if let Some(lifetime) = lifetime {
                    this.lifetime(lifetime);
                }
                if let Some(ty) = ty {
                    this.ty(ty);
                }
            });
            return;
        }
        let has_name = !matches!(param.pat.kind, ast::PatKind::Missing);
        let flags = tree::TYPED | when(has_name, tree::NAMED) | when(param.has_const_keyword, tree::CONST);
        self.node(NodeKind::Param, self.at(param.span.lo()), flags, |this| {
            this.outer(&param.attrs);
            if has_name {
                this.pat(&param.pat);
            }
            this.ty(&param.ty);
        });
    }

    /// `<…>` behind the name of an item, also if there is nothing in it.
    fn generics(&mut self, generics: &ast::Generics) {
        if generics.span.lo() == generics.span.hi() {
            assert!(generics.params.is_empty());
            return;
        }
        self.node(NodeKind::Generics, self.exact(generics.span.lo()), 0, |this| this.generic_params(&generics.params));
    }

    fn generic_params(&mut self, params: &[ast::GenericParam]) {
        for param in params {
            let kind = match &param.kind {
                ast::GenericParamKind::Lifetime => NodeKind::LifetimeParam,
                ast::GenericParamKind::Type { .. } => NodeKind::TypeParam,
                ast::GenericParamKind::Const { .. } => NodeKind::ConstParam,
            };
            self.node(kind, self.exact(param.ident.span.lo()), 0, |this| {
                this.outer(&param.attrs);
                match &param.kind {
                    ast::GenericParamKind::Lifetime => this.bound_list(&param.bounds),
                    ast::GenericParamKind::Type { default } => {
                        if let Some(colon) = param.colon_span {
                            this.bounds(&param.bounds, this.next(colon.hi()));
                        }
                        if let Some(default) = default {
                            this.ty(default);
                        }
                    }
                    ast::GenericParamKind::Const { ty, default, .. } => {
                        this.ty(ty);
                        if let Some(default) = default {
                            this.const_argument(default);
                        }
                    }
                }
            });
        }
    }

    /// `for<…>`, if a `for` stands at the token.
    fn binder(&mut self, token: u32, params: &[ast::GenericParam]) {
        if self.is(token, Word::For) {
            self.node(NodeKind::Binder, (token, 0), 0, |this| this.generic_params(params));
        } else {
            assert!(params.is_empty(), "the parameters stand somewhere");
        }
    }

    fn where_clause(&mut self, clause: &ast::WhereClause) {
        if !clause.has_where_token {
            assert!(clause.predicates.is_empty());
            return;
        }
        self.node(NodeKind::Where, self.exact(clause.span.lo()), 0, |this| {
            for predicate in &clause.predicates {
                match &predicate.kind {
                    ast::WherePredicateKind::BoundPredicate(bound) => {
                        let colon = this.next(bound.bounded_ty.span.hi());
                        this.node(NodeKind::WhereType, (colon, 0), 0, |this| {
                            this.outer(&predicate.attrs);
                            // In a `$x:ty`, the `for` is one of the type.
                            let (start, ty) = (this.at(predicate.span.lo()), this.exact(bound.bounded_ty.span.lo()));
                            if start != ty {
                                this.binder(start.0, &bound.bound_generic_params);
                            }
                            this.ty(&bound.bounded_ty);
                            this.bounds(&bound.bounds, colon + 1);
                        });
                    }
                    ast::WherePredicateKind::RegionPredicate(bound) => {
                        let at = this.exact(bound.lifetime.ident.span.lo());
                        this.node(NodeKind::WhereLifetime, at, 0, |this| {
                            this.outer(&predicate.attrs);
                            this.bound_list(&bound.bounds);
                        });
                    }
                }
            }
        });
    }

    fn lifetime(&mut self, lifetime: &ast::Lifetime) {
        self.leaf(NodeKind::Lifetime, self.exact(lifetime.ident.span.lo()), 0);
    }

    /// The bounds of a trait or an associated type, if there is a `:` behind its generics.
    fn bounds_behind(&mut self, generics: &ast::Generics, bounds: &[ast::GenericBound]) {
        let sign = self.next(generics.span.hi());
        if self.kind(sign) == Kind::Colon {
            self.bounds(bounds, sign + 1);
        } else {
            assert!(bounds.is_empty());
        }
    }

    /// Bounds with a node around them, which start at this token.
    fn bounds(&mut self, bounds: &[ast::GenericBound], start: u32) {
        self.node(NodeKind::Bounds, (start, 0), 0, |this| this.bound_list(bounds));
    }

    fn bound_list(&mut self, bounds: &[ast::GenericBound]) {
        for bound in bounds {
            match bound {
                ast::GenericBound::Outlives(lifetime) => self.lifetime(lifetime),
                ast::GenericBound::Use(arguments, span) => {
                    self.node(NodeKind::UseBound, self.exact(span.lo()), 0, |this| {
                        for argument in arguments {
                            match argument {
                                ast::PreciseCapturingArg::Lifetime(lifetime) => this.lifetime(lifetime),
                                ast::PreciseCapturingArg::Arg(path, _) => this.path(path),
                            }
                        }
                    });
                }
                ast::GenericBound::Trait(bound) => self.trait_bound(bound),
            }
        }
    }

    fn trait_bound(&mut self, bound: &ast::PolyTraitRef) {
        let modifiers = &bound.modifiers;
        let flags = match modifiers.constness {
            ast::BoundConstness::Never => 0,
            ast::BoundConstness::Always(_) => tree::CONST,
            ast::BoundConstness::Maybe(_) => tree::MAYBE_CONST,
        } | match modifiers.asyncness {
            ast::BoundAsyncness::Normal => 0,
            ast::BoundAsyncness::Async(_) => tree::ASYNC,
        } | match modifiers.polarity {
            ast::BoundPolarity::Positive => 0,
            ast::BoundPolarity::Negative(_) => tree::NEGATIVE,
            ast::BoundPolarity::Maybe(_) => tree::MAYBE,
        } | when(matches!(bound.parens, ast::Parens::Yes), tree::PAREN);
        let at = self.exact(bound.span.lo());
        self.node(NodeKind::TraitBound, at, flags, |this| {
            // The `for` can stand behind the bracket and the modifiers.
            let mut token = at.0;
            while matches!(
                this.kind(token),
                Kind::OpenParen | Kind::OpenBracket | Kind::CloseBracket | Kind::Tilde | Kind::Question | Kind::Bang
            ) || this.is(token, Word::Const)
                || this.is(token, Word::Async) && flags & tree::ASYNC != 0
            {
                token += 1;
            }
            this.binder(token, &bound.bound_generic_params);
            this.path(&bound.trait_ref.path);
        });
    }

    // Paths.

    fn path(&mut self, path: &ast::Path) {
        self.names(&path.segments);
    }

    fn names(&mut self, segments: &[ast::PathSegment]) {
        let (is_global, names) = match segments {
            [first, names @ ..] if first.ident.name == kw::PathRoot => (true, names),
            names => (false, names),
        };
        let at = self.exact(names[0].ident.span.lo());
        let flags = when(is_global, tree::GLOBAL);
        let (last, others) = names.split_last().unwrap();
        if others.iter().any(|name| name.args.is_some()) {
            self.node(NodeKind::Path, at, flags | tree::SEGMENTS, |this| {
                for name in names {
                    let at = this.exact(name.ident.span.lo());
                    this.node(NodeKind::Segment, at, 0, |this| this.arguments(name.args.as_deref()));
                }
            });
        } else {
            let slot = self.node(NodeKind::Path, at, flags, |this| this.arguments(last.args.as_deref()));
            self.nodes[slot].count = names.len().try_into().unwrap();
        }
    }

    /// A path that may start with `<`, at this byte.
    fn any_path(&mut self, qualified: &Option<Box<ast::QSelf>>, path: &ast::Path, start: BytePos) {
        let Some(own) = qualified else { return self.path(path) };
        let (of_trait, behind) = path.segments.split_at(own.position);
        let flags = when(!of_trait.is_empty(), tree::OF_TRAIT);
        self.node(NodeKind::QPath, self.at(start), flags, |this| {
            this.ty(&own.ty);
            if !of_trait.is_empty() {
                this.names(of_trait);
            }
            this.names(behind);
        });
    }

    fn arguments(&mut self, arguments: Option<&ast::GenericArgs>) {
        match arguments {
            None => {}
            Some(ast::GenericArgs::AngleBracketed(arguments)) => {
                self.node(NodeKind::Args, self.exact(arguments.span.lo()), 0, |this| {
                    for argument in &arguments.args {
                        match argument {
                            ast::AngleBracketedArg::Arg(ast::GenericArg::Lifetime(lifetime)) => this.lifetime(lifetime),
                            ast::AngleBracketedArg::Arg(ast::GenericArg::Type(ty)) => this.ty(ty),
                            ast::AngleBracketedArg::Arg(ast::GenericArg::Const(value)) => this.const_argument(value),
                            ast::AngleBracketedArg::Constraint(constraint) => this.constraint(constraint),
                        }
                    }
                });
            }
            Some(ast::GenericArgs::Parenthesized(arguments)) => {
                self.node(NodeKind::ParenArgs, self.exact(arguments.inputs_span.lo()), 0, |this| {
                    for param in &arguments.inputs {
                        let is_type = matches!(param.pat.kind, ast::PatKind::Missing)
                            && param.attrs.is_empty()
                            && !matches!(param.ty.kind, ast::TyKind::CVarArgs);
                        if is_type {
                            this.ty(&param.ty);
                        } else {
                            this.param(param);
                        }
                    }
                    this.output(&arguments.output);
                });
            }
            Some(ast::GenericArgs::ParenthesizedElided(span)) => {
                self.leaf(NodeKind::ElidedArgs, self.exact(span.lo()), 0);
            }
        }
    }

    fn const_argument(&mut self, value: &ast::AnonConst) {
        // Attributes belong to the expression, and they can stand before it or in its block.
        let start = value.value.span.lo();
        let attribute = value.value.attrs.first().map_or(start, |attribute| attribute.span.lo());
        let at = self.exact(attribute.min(start));
        self.node(NodeKind::ConstArg, at, 0, |this| _ = this.expr(&value.value));
    }

    fn constraint(&mut self, constraint: &ast::AssocItemConstraint) {
        self.node(NodeKind::AssocArg, self.exact(constraint.ident.span.lo()), 0, |this| {
            this.arguments(constraint.gen_args.as_ref());
            match &constraint.kind {
                ast::AssocItemConstraintKind::Equality { term: ast::Term::Ty(ty) } => this.ty(ty),
                ast::AssocItemConstraintKind::Equality { term: ast::Term::Const(value) } => this.const_argument(value),
                ast::AssocItemConstraintKind::Bound { bounds } => {
                    let end = constraint.gen_args.as_ref().map_or(constraint.ident.span, |arguments| arguments.span());
                    this.bounds(bounds, this.next(end.hi()) + 1);
                }
            }
        });
    }

    // Types.

    fn ty(&mut self, ty: &ast::Ty) {
        let at = self.exact(ty.span.lo());
        match &ty.kind {
            ast::TyKind::Slice(inside) => _ = self.node(NodeKind::SliceType, at, 0, |this| this.ty(inside)),
            ast::TyKind::Array(inside, length) => {
                self.node(NodeKind::ArrayType, at, 0, |this| {
                    this.ty(inside);
                    this.expr(&length.value);
                });
            }
            ast::TyKind::Ptr(inside, mutability) => {
                self.node(NodeKind::PtrType, at, mut_flag(*mutability), |this| this.ty(inside));
            }
            ast::TyKind::Ref(lifetime, inside, mutability) | ast::TyKind::PinnedRef(lifetime, inside, mutability) => {
                let is_pinned = matches!(ty.kind, ast::TyKind::PinnedRef(..));
                let flags = mut_flag(*mutability) | when(is_pinned, tree::PIN);
                self.node(NodeKind::RefType, at, flags, |this| {
                    if let Some(lifetime) = lifetime {
                        this.lifetime(lifetime);
                    }
                    this.ty(inside);
                });
            }
            ast::TyKind::FnPtr(function) => {
                self.node(NodeKind::FnType, at, safety_flag(&function.safety), |this| {
                    this.binder(at.0, &function.generic_params);
                    this.external(&function.ext);
                    this.signature(&function.decl);
                });
            }
            ast::TyKind::UnsafeBinder(binder) => {
                self.node(NodeKind::UnsafeBinder, at, 0, |this| {
                    let params = &binder.generic_params;
                    this.node(NodeKind::Binder, (at.0 + 1, 0), 0, |this| this.generic_params(params));
                    this.ty(&binder.inner_ty);
                });
            }
            ast::TyKind::Never => self.leaf(NodeKind::NeverType, at, 0),
            ast::TyKind::Tup(parts) => {
                self.node(NodeKind::TupleType, at, 0, |this| parts.iter().for_each(|ty| this.ty(ty)));
            }
            ast::TyKind::Path(qualified, path) => self.any_path(qualified, path, ty.span.lo()),
            ast::TyKind::TraitObject(bounds, syntax) => {
                let flags = when(*syntax == ast::TraitObjectSyntax::Dyn, tree::DYN);
                self.node(NodeKind::DynType, at, flags, |this| this.bound_list(bounds));
            }
            ast::TyKind::ImplTrait(_, bounds) => {
                self.node(NodeKind::ImplType, at, 0, |this| this.bound_list(bounds));
            }
            ast::TyKind::Paren(inside) => _ = self.node(NodeKind::ParenType, at, 0, |this| this.ty(inside)),
            ast::TyKind::Infer => self.leaf(NodeKind::InferType, at, 0),
            ast::TyKind::MacCall(call) => _ = self.macro_call(call, |_| ()),
            ast::TyKind::CVarArgs => self.leaf(NodeKind::VariadicType, at, 0),
            ast::TyKind::Gca(value) => {
                self.node(NodeKind::Internal, at, 0, |this| _ = this.expr(value));
            }
            ast::TyKind::FieldOf(container, variant, field) => {
                self.node(NodeKind::Internal, at, 0, |this| {
                    this.ty(container);
                    this.fields(&variant.iter().chain([field]).copied().collect::<Vec<_>>());
                });
            }
            ast::TyKind::Pat(ty, pat) => {
                self.node(NodeKind::Internal, at, 0, |this| {
                    this.ty(ty);
                    this.type_pat(pat, this.exact(pat.span.lo()));
                });
            }
            other => panic!("a parser does not make {other:?}"),
        }
    }

    /// The names in a `k#offset_of` or `k#field_of`. Scalpel keeps the expression that they are written as.
    fn fields(&mut self, names: &[Ident]) {
        let (&last, before) = names.split_last().expect("there is a name");
        let at = self.exact(last.span.lo());
        match before {
            [] if matches!(self.kind(at.0), Kind::Ident | Kind::RawIdent) => self.path(&ast::Path::from_ident(last)),
            [] => self.leaf(NodeKind::Literal, at, 0),
            // The first two can be one number, as in `0.1`.
            [first] if self.exact(first.span.lo()).0 == at.0 => self.leaf(NodeKind::Literal, (at.0, 0), 0),
            _ => _ = self.node(NodeKind::FieldAccess, at, 0, |this| this.fields(before)),
        }
    }

    /// The pattern in a `k#pattern_type`, from this token on. rustc drops brackets around it.
    fn type_pat(&mut self, pat: &ast::TyPat, at: At) {
        let has_first = |pats: &[ast::TyPat]| self.exact(pats[0].span.lo()) == at;
        let is_first = matches!(&pat.kind, ast::TyPatKind::Or(pats) if has_first(pats));
        if self.kind(at.0) == Kind::OpenParen && !is_first {
            self.node(NodeKind::ParenPat, at, 0, |this| this.type_pat(pat, (at.0 + 1, 0)));
            return;
        }
        match &pat.kind {
            ast::TyPatKind::Range(low, high, end) => {
                let [low, high] = [low, high].map(|bound| bound.as_ref().map(|bound| &*bound.value));
                self.range_pat(low, high, end);
            }
            // Nothing in it has a node.
            ast::TyPatKind::NotNull => {}
            ast::TyPatKind::Or(pats) => {
                self.node(NodeKind::OrPat, at, 0, |this| {
                    pats.iter().for_each(|pat| this.type_pat(pat, this.exact(pat.span.lo())));
                });
            }
            ast::TyPatKind::Err(_) => panic!("a parser does not make {:?}", pat.kind),
        }
    }

    // Patterns.

    fn pat(&mut self, pat: &ast::Pat) {
        // Attributes in a `$x:expr` are none of the pattern around it.
        let start = pat.span.lo();
        let at = self.exact(start);
        let all = |pats: &[ast::Pat], this: &mut Self| pats.iter().for_each(|pat| this.pat(pat));
        match &pat.kind {
            ast::PatKind::Wild => self.leaf(NodeKind::WildPat, at, 0),
            ast::PatKind::Rest => self.leaf(NodeKind::RestPat, at, 0),
            ast::PatKind::Never => self.leaf(NodeKind::NeverPat, at, 0),
            ast::PatKind::Ident(mode, name, inside) => {
                self.node(NodeKind::IdentPat, self.exact(name.span.lo()), binding_flags(*mode), |this| {
                    if let Some(inside) = inside {
                        this.pat(inside);
                    }
                });
            }
            ast::PatKind::Struct(qualified, path, fields, rest) => {
                let flags = when(matches!(rest, ast::PatFieldsRest::Rest(_)), tree::REST);
                self.node(NodeKind::StructPat, at, flags, |this| {
                    this.any_path(qualified, path, start);
                    fields.iter().for_each(|field| this.field_pat(field));
                });
            }
            ast::PatKind::TupleStruct(qualified, path, pats) => {
                self.node(NodeKind::TupleStructPat, at, 0, |this| {
                    this.any_path(qualified, path, start);
                    all(pats, this);
                });
            }
            ast::PatKind::Or(pats) => _ = self.node(NodeKind::OrPat, at, 0, |this| all(pats, this)),
            ast::PatKind::Tuple(pats) => _ = self.node(NodeKind::TuplePat, at, 0, |this| all(pats, this)),
            ast::PatKind::Slice(pats) => _ = self.node(NodeKind::SlicePat, at, 0, |this| all(pats, this)),
            ast::PatKind::Paren(inside) => _ = self.node(NodeKind::ParenPat, at, 0, |this| this.pat(inside)),
            ast::PatKind::Path(qualified, path) => self.any_path(qualified, path, start),
            ast::PatKind::Ref(inside, pinned, mutability) => {
                let flags = mut_flag(*mutability) | when(pinned.is_pinned(), tree::PIN);
                self.node(NodeKind::RefPat, at, flags, |this| this.pat(inside));
            }
            ast::PatKind::Expr(value) => _ = self.expr(value),
            ast::PatKind::Range(low, high, end) => self.range_pat(low.as_deref(), high.as_deref(), end),
            ast::PatKind::Guard(inside, guard) => {
                self.node(NodeKind::GuardPat, at, 0, |this| {
                    this.pat(inside);
                    this.expr(&guard.cond);
                });
            }
            ast::PatKind::MacCall(call) => _ = self.macro_call(call, |_| ()),
            ast::PatKind::Deref(inside) => _ = self.node(NodeKind::Internal, at, 0, |this| this.pat(inside)),
            ast::PatKind::Missing | ast::PatKind::Err(_) => panic!("a parser does not make {:?}", pat.kind),
        }
    }

    fn range_pat(&mut self, low: Option<&ast::Expr>, high: Option<&ast::Expr>, end: &Spanned<ast::RangeEnd>) {
        let flags = when(low.is_some(), tree::LOW)
            | when(high.is_some(), tree::HIGH)
            | match end.node {
                ast::RangeEnd::Excluded => 0,
                ast::RangeEnd::Included(ast::RangeSyntax::DotDotEq) => tree::CLOSED,
                ast::RangeEnd::Included(ast::RangeSyntax::DotDotDot) => tree::CLOSED | tree::DOTS,
            };
        self.node(NodeKind::RangePat, self.exact(end.span.lo()), flags, |this| {
            low.into_iter().chain(high).for_each(|bound| _ = this.expr(bound));
        });
    }

    fn field_pat(&mut self, field: &ast::PatField) {
        let mut flags = 0;
        if field.is_shorthand {
            let ast::PatKind::Ident(mode, _, None) = &field.pat.kind else { panic!("it binds a name") };
            flags = tree::SHORT | binding_flags(*mode);
        }
        self.node(NodeKind::FieldPat, self.exact(field.ident.span.lo()), flags, |this| {
            this.outer(&field.attrs);
            if !field.is_shorthand {
                this.pat(&field.pat);
            }
        });
    }

    // Expressions.

    fn exprs(&mut self, expr: &Option<Box<ast::Expr>>) {
        if let Some(expr) = expr {
            self.expr(expr);
        }
    }

    /// Returns the place of the node.
    fn expr(&mut self, expr: &ast::Expr) -> usize {
        use ast::ExprKind as Theirs;
        let start = expr.span.lo();
        let at = self.at(start);
        // A node with one or two expressions in it.
        macro_rules! node {
            ($kind:ident, $at:expr, $flags:expr $(, $part:expr)*) => {{
                let at = $at;
                self.node(NodeKind::$kind, at, $flags, |this| {
                    this.outer(&expr.attrs);
                    $(this.expr($part);)*
                })
            }};
        }
        let behind = |before: &ast::Expr| (self.next(before.span.hi()), 0);
        match &expr.kind {
            Theirs::Lit(_) => node!(Literal, at, 0),
            Theirs::Underscore => node!(Underscore, at, 0),
            Theirs::Paren(inside) => node!(Paren, at, 0, inside),
            Theirs::Unary(ast::UnOp::Not, inside) => node!(Not, at, 0, inside),
            Theirs::Unary(ast::UnOp::Neg, inside) => node!(Neg, at, 0, inside),
            Theirs::Unary(ast::UnOp::Deref, inside) => node!(Deref, at, 0, inside),
            Theirs::AddrOf(kind, mutability, inside) => {
                let kind = match kind {
                    ast::BorrowKind::Ref => 0,
                    ast::BorrowKind::Raw => tree::RAW,
                    ast::BorrowKind::Pin => tree::PIN,
                };
                node!(AddrOf, at, kind | mut_flag(*mutability), inside)
            }
            Theirs::Binary(sign, left, right) => node!(Binary, self.exact(sign.span.lo()), 0, left, right),
            Theirs::Assign(left, right, sign) => node!(Assign, self.exact(sign.lo()), 0, left, right),
            Theirs::AssignOp(sign, left, right) => node!(AssignOp, self.exact(sign.span.lo()), 0, left, right),
            Theirs::Index(base, index, _) => node!(Index, behind(base), 0, base, index),
            Theirs::Repeat(value, length) => node!(Repeat, at, 0, value, &length.value),
            Theirs::Gca(value) | Theirs::RawHandle(value) => node!(Internal, at, 0, value),
            Theirs::OffsetOf(container, fields) => self.node(NodeKind::Internal, at, 0, |this| {
                this.outer(&expr.attrs);
                this.ty(container);
                this.fields(fields);
            }),
            Theirs::Type(value, ty) => self.node(NodeKind::Internal, at, 0, |this| {
                this.outer(&expr.attrs);
                this.expr(value);
                this.ty(ty);
            }),
            Theirs::UnsafeBinderCast(_, value, ty) => self.node(NodeKind::Internal, at, 0, |this| {
                this.outer(&expr.attrs);
                this.expr(value);
                if let Some(ty) = ty {
                    this.ty(ty);
                }
            }),
            Theirs::Field(base, name) => node!(FieldAccess, self.exact(name.span.lo()), 0, base),
            Theirs::Await(base, word) => node!(Await, self.exact(word.lo()), 0, base),
            Theirs::Use(base, word) => node!(UseValue, self.exact(word.lo()), 0, base),
            Theirs::Try(base) => node!(Try, behind(base), 0, base),
            Theirs::Become(value) => node!(Become, at, 0, value),
            Theirs::Yield(ast::YieldKind::Prefix(None)) => node!(Yield, at, 0),
            Theirs::Yield(ast::YieldKind::Prefix(Some(value))) => node!(Yield, at, 0, value),
            Theirs::Yield(ast::YieldKind::Postfix(base)) => {
                // The dot before it can belong to a number, as in `a.1.yield`.
                node!(Yield, (self.find(self.next(base.span.hi()), Word::Yield), 0), tree::POSTFIX, base)
            }
            Theirs::Ret(value) => self.jump(NodeKind::Return, expr, None, value),
            Theirs::Yeet(value) => self.jump(NodeKind::Yeet, expr, None, value),
            Theirs::Break(label, value) => self.jump(NodeKind::Break, expr, label.as_ref(), value),
            Theirs::Continue(label) => self.jump(NodeKind::Continue, expr, label.as_ref(), &None),
            Theirs::Tup(parts) => self.node(NodeKind::Tuple, at, 0, |this| {
                this.outer(&expr.attrs);
                parts.iter().for_each(|part| _ = this.expr(part));
            }),
            Theirs::Array(parts) => self.node(NodeKind::Array, at, 0, |this| {
                this.outer(&expr.attrs);
                parts.iter().for_each(|part| _ = this.expr(part));
            }),
            Theirs::Call(function, arguments) => self.node(NodeKind::Call, behind(function), 0, |this| {
                this.outer(&expr.attrs);
                this.expr(function);
                arguments.iter().for_each(|argument| _ = this.expr(argument));
            }),
            Theirs::MethodCall(call) => {
                let flags = when(call.seg.args.is_some(), tree::TURBOFISH);
                self.node(NodeKind::MethodCall, self.exact(call.seg.ident.span.lo()), flags, |this| {
                    this.outer(&expr.attrs);
                    this.expr(&call.receiver);
                    this.arguments(call.seg.args.as_deref());
                    call.args.iter().for_each(|argument| _ = this.expr(argument));
                })
            }
            Theirs::Cast(value, ty) => self.node(NodeKind::Cast, behind(value), 0, |this| {
                this.outer(&expr.attrs);
                this.expr(value);
                this.ty(ty);
            }),
            Theirs::Range(low, high, limits) => {
                let flags = when(low.is_some(), tree::LOW)
                    | when(high.is_some(), tree::HIGH)
                    | when(*limits == ast::RangeLimits::Closed, tree::CLOSED);
                let at = low.as_ref().map_or(at, |low| behind(low));
                self.node(NodeKind::Range, at, flags, |this| {
                    this.outer(&expr.attrs);
                    this.exprs(low);
                    this.exprs(high);
                })
            }
            Theirs::Let(pat, value, ..) => self.node(NodeKind::Let, at, 0, |this| {
                this.outer(&expr.attrs);
                this.pat(pat);
                this.expr(value);
            }),
            Theirs::If(condition, then, otherwise) => self.node(NodeKind::If, at, 0, |this| {
                this.outer(&expr.attrs);
                this.expr(condition);
                this.block(then, &[]);
                this.exprs(otherwise);
            }),
            Theirs::While(condition, body, label) => {
                self.node(NodeKind::While, behind_label(at, label.as_ref()), 0, |this| {
                    this.outer(&expr.attrs);
                    this.label(label.as_ref());
                    this.expr(condition);
                    this.block(body, &expr.attrs);
                })
            }
            Theirs::Loop(body, label, _) => self.node(NodeKind::Loop, behind_label(at, label.as_ref()), 0, |this| {
                this.outer(&expr.attrs);
                this.label(label.as_ref());
                this.block(body, &expr.attrs);
            }),
            Theirs::ForLoop(parts) => {
                let flags = when(matches!(parts.kind, ast::ForLoopKind::ForAwait), tree::ASYNC);
                self.node(NodeKind::For, behind_label(at, parts.label.as_ref()), flags, |this| {
                    this.outer(&expr.attrs);
                    this.label(parts.label.as_ref());
                    this.pat(&parts.pat);
                    this.expr(&parts.iter);
                    this.block(&parts.body, &expr.attrs);
                })
            }
            Theirs::Match(value, arms, kind) => {
                // In `a.1.match`, the second `.` belongs to `1.`.
                let behind = self.next(value.span.hi());
                let behind = behind + u32::from(self.kind(behind) == Kind::Dot);
                let (at, flags) = match kind {
                    ast::MatchKind::Prefix => (at, 0),
                    ast::MatchKind::Postfix => ((behind, 0), tree::POSTFIX),
                };
                self.node(NodeKind::Match, at, flags, |this| {
                    this.outer(&expr.attrs);
                    this.expr(value);
                    this.inner(&expr.attrs);
                    arms.iter().for_each(|arm| this.arm(arm));
                })
            }
            Theirs::Closure(closure) => self.closure(expr, closure),
            Theirs::Block(block, label) => {
                let is_unsafe = matches!(block.rules, ast::BlockCheckMode::Unsafe(_));
                let at = behind_label(at, label.as_ref());
                self.node(NodeKind::Block, at, when(is_unsafe, tree::UNSAFE), |this| {
                    this.outer(&expr.attrs);
                    this.label(label.as_ref());
                    this.inside(block, &expr.attrs);
                })
            }
            Theirs::ConstBlock(value) => {
                let Theirs::Block(block, None) = &value.value.kind else { panic!("it has a block") };
                self.node(NodeKind::Block, at, tree::CONST, |this| {
                    this.outer(&expr.attrs);
                    this.inside(block, &expr.attrs);
                })
            }
            Theirs::Gen(captures, block, kind, _) => {
                self.node(NodeKind::Block, at, coroutine_flags(Some(*kind)) | capture_flag(captures), |this| {
                    this.outer(&expr.attrs);
                    this.inside(block, &expr.attrs);
                })
            }
            Theirs::TryBlock(block, ty) => {
                self.node(NodeKind::Block, at, tree::TRY | when(ty.is_some(), tree::TYPED), |this| {
                    this.outer(&expr.attrs);
                    if let Some(ty) = ty {
                        this.ty(ty);
                    }
                    this.inside(block, &expr.attrs);
                })
            }
            Theirs::Path(qualified, path) => {
                let slot = self.nodes.len();
                self.any_path(qualified, path, start);
                self.add_attributes(slot, &expr.attrs);
                slot
            }
            Theirs::MacCall(call) => self.macro_call(call, |this| this.outer(&expr.attrs)),
            Theirs::Struct(literal) => {
                let names = &literal.path.segments;
                let is_root = names[0].ident.name == kw::PathRoot;
                let at =
                    if literal.qself.is_some() { at } else { self.exact(names[usize::from(is_root)].ident.span.lo()) };
                let flags = match &literal.rest {
                    ast::StructRest::None => 0,
                    ast::StructRest::Rest(_) => tree::REST,
                    ast::StructRest::Base(_) => tree::BASE,
                    ast::StructRest::NoneWithError(_) => panic!("rustc has reported it"),
                };
                self.node(NodeKind::StructLiteral, at, flags, |this| {
                    this.outer(&expr.attrs);
                    this.any_path(&literal.qself, &literal.path, start);
                    for field in &literal.fields {
                        let at = this.exact(field.ident.span.lo());
                        this.node(NodeKind::FieldValue, at, when(field.is_shorthand, tree::SHORT), |this| {
                            this.outer(&field.attrs);
                            if !field.is_shorthand {
                                this.expr(&field.expr);
                            }
                        });
                    }
                    if let ast::StructRest::Base(base) = &literal.rest {
                        this.expr(base);
                    }
                })
            }
            other => panic!("a parser does not make {other:?}"),
        }
    }

    /// Puts the attributes of an expression into its node, which is the last one.
    fn add_attributes(&mut self, slot: usize, attributes: &[ast::Attribute]) {
        if !attributes.is_empty() {
            let inside = self.nodes.split_off(slot + 1);
            self.outer(attributes);
            self.nodes.extend(inside);
            self.nodes[slot].size = (self.nodes.len() - slot) as u32;
        }
    }

    fn jump(
        &mut self,
        kind: NodeKind,
        expr: &ast::Expr,
        label: Option<&ast::Label>,
        value: &Option<Box<ast::Expr>>,
    ) -> usize {
        self.node(kind, self.at(expr.span.lo()), 0, |this| {
            this.outer(&expr.attrs);
            this.label(label);
            this.exprs(value);
        })
    }

    fn label(&mut self, label: Option<&ast::Label>) {
        if let Some(label) = label {
            self.leaf(NodeKind::Label, self.exact(label.ident.span.lo()), 0);
        }
    }

    fn arm(&mut self, arm: &ast::Arm) {
        let at = self.exact(arm.pat.span.lo());
        self.node(NodeKind::Arm, at, when(arm.guard.is_some(), tree::GUARD), |this| {
            this.outer(&arm.attrs);
            this.pat(&arm.pat);
            if let Some(guard) = &arm.guard {
                this.expr(&guard.cond);
            }
            this.exprs(&arm.body);
        });
    }

    fn closure(&mut self, expr: &ast::Expr, closure: &ast::Closure) -> usize {
        let at = self.at(expr.span.lo());
        let flags = const_flag(closure.constness)
            | coroutine_flags(closure.coroutine_marker.as_ref().map(|marker| marker.kind))
            | capture_flag(&closure.capture_clause)
            | when(closure.movability == ast::Movability::Static, tree::STATIC);
        self.node(NodeKind::Closure, at, flags, |this| {
            this.outer(&expr.attrs);
            if let ast::ClosureBinder::For { generic_params, .. } = &closure.binder {
                this.binder(at.0, generic_params);
            }
            for param in &closure.fn_decl.inputs {
                // Without a type, rustc puts one in the place of the pattern.
                let has_type = param.ty.span.lo() != param.pat.span.lo();
                let flags = tree::NAMED | when(has_type, tree::TYPED);
                // Attributes in a `$x:expr` are none of the parameter.
                this.node(NodeKind::Param, this.exact(param.pat.span.lo()), flags, |this| {
                    this.outer(&param.attrs);
                    this.pat(&param.pat);
                    if has_type {
                        this.ty(&param.ty);
                    }
                });
            }
            this.output(&closure.fn_decl.output);
            this.expr(&closure.body);
        })
    }

    // Statements.

    /// A block that is no expression for rustc. Its inner attributes are among those of what it belongs to.
    fn block(&mut self, block: &ast::Block, attributes: &[ast::Attribute]) {
        assert!(matches!(block.rules, ast::BlockCheckMode::Default));
        self.node(NodeKind::Block, self.exact(block.span.lo()), 0, |this| this.inside(block, attributes));
    }

    fn inside(&mut self, block: &ast::Block, attributes: &[ast::Attribute]) {
        self.inner(attributes);
        self.statements(&block.stmts);
    }

    fn statements(&mut self, statements: &[ast::Stmt]) {
        for statement in statements {
            match &statement.kind {
                ast::StmtKind::Let(local) => self.local(local),
                ast::StmtKind::Item(item) => {
                    let slot = self.nodes.len();
                    self.module_item(item);
                    self.nodes[slot].flags |=
                        when(matches!(item.kind, ast::ItemKind::MacCall(_)), tree::MACRO_STATEMENT);
                }
                ast::StmtKind::Expr(expr) => _ = self.expr(expr),
                ast::StmtKind::Semi(expr) => {
                    let slot = self.expr(expr);
                    self.nodes[slot].flags |= tree::SEMI;
                }
                ast::StmtKind::Empty => self.leaf(NodeKind::Empty, self.exact(statement.span.lo()), 0),
                ast::StmtKind::MacCall(call) => {
                    let slot = self.macro_call(&call.mac, |this| this.outer(&call.attrs));
                    let has_semicolon = matches!(call.style, ast::MacStmtStyle::Semicolon);
                    self.nodes[slot].flags |= tree::MACRO_STATEMENT | when(has_semicolon, tree::SEMI);
                }
            }
        }
    }

    fn local(&mut self, local: &ast::Local) {
        let (value, otherwise) = match &local.kind {
            ast::LocalKind::Decl => (None, None),
            ast::LocalKind::Init(value) => (Some(value), None),
            ast::LocalKind::InitElse(value, otherwise) => (Some(value), Some(otherwise)),
        };
        let flags = when(local.ty.is_some(), tree::TYPED)
            | when(value.is_some(), tree::INIT)
            | when(otherwise.is_some(), tree::ELSE)
            | when(local.super_.is_some(), tree::SUPER);
        let start = local.super_.map_or(local.span.lo(), |word| word.lo());
        self.node(NodeKind::LetStatement, self.at(start), flags, |this| {
            this.outer(&local.attrs);
            this.pat(&local.pat);
            if let Some(ty) = &local.ty {
                this.ty(ty);
            }
            if let Some(value) = value {
                this.expr(value);
            }
            if let Some(otherwise) = otherwise {
                this.block(otherwise, &[]);
            }
        });
    }
}

/// `while` in `'a: while`.
fn behind_label(at: At, label: Option<&ast::Label>) -> At {
    (at.0 + if label.is_some() { 2 } else { 0 }, at.1)
}

fn mut_flag(mutability: ast::Mutability) -> u16 {
    when(mutability == ast::Mutability::Mut, tree::MUT)
}

fn const_flag(constness: ast::Const) -> u16 {
    when(matches!(constness, ast::Const::Yes(_)), tree::CONST)
}

fn safety_flag(safety: &ast::Safety) -> u16 {
    match safety {
        ast::Safety::Unsafe(_) => tree::UNSAFE,
        ast::Safety::Safe(_) => tree::SAFE,
        ast::Safety::Default => 0,
    }
}

fn default_flag(defaultness: &ast::Defaultness) -> u16 {
    match defaultness {
        ast::Defaultness::Implicit => 0,
        ast::Defaultness::Default(_) => tree::DEFAULT,
        ast::Defaultness::Final(_) => tree::FINAL,
    }
}

fn data_flag(data: &ast::VariantData) -> u16 {
    match data {
        ast::VariantData::Struct { .. } => tree::NAMED,
        ast::VariantData::Tuple(..) => tree::TUPLE,
        ast::VariantData::Unit(_) => 0,
    }
}

fn coroutine_flags(kind: Option<ast::CoroutineKind>) -> u16 {
    match kind {
        None => 0,
        Some(ast::CoroutineKind::Async) => tree::ASYNC,
        Some(ast::CoroutineKind::Gen) => tree::GEN,
        Some(ast::CoroutineKind::AsyncGen) => tree::ASYNC | tree::GEN,
    }
}

fn capture_flag(captures: &ast::CaptureBy) -> u16 {
    match captures {
        ast::CaptureBy::Ref => 0,
        ast::CaptureBy::Value { .. } => tree::MOVE,
        ast::CaptureBy::Use { .. } => tree::USE,
    }
}

fn binding_flags(ast::BindingMode(by_ref, mutability): ast::BindingMode) -> u16 {
    let by_ref = match by_ref {
        ast::ByRef::No => 0,
        ast::ByRef::Yes(pinned, mutability) => {
            tree::REF | when(pinned.is_pinned(), tree::PIN) | when(mutability == ast::Mutability::Mut, tree::REF_MUT)
        }
    };
    by_ref | mut_flag(mutability)
}

/// The names of the features whose syntax a session has seen.
pub fn gates(session: &ParseSess) -> Vec<String> {
    let spans = session.gated_spans.spans.borrow();
    #[allow(rustc::potential_query_instability)]
    let mut names: Vec<String> =
        spans.iter().filter(|(_, spans)| !spans.is_empty()).map(|(name, _)| name.to_string()).collect();
    names.sort();
    names
}

/// The names of the features that we have seen, as rustc writes them.
pub fn our_gates(tree: &Tree, tokens: &Tokens) -> Vec<String> {
    let mut names: Vec<String> = tree.gates.iter().map(|(gate, _)| gate.feature()).collect();
    // rustc's lexer notes this one. For us, the token says it.
    if tokens.list.iter().any(|token| token.kind == Kind::ForcedKeyword) {
        names.push("forced_keywords".into());
    }
    names.sort();
    names.dedup();
    names
}
