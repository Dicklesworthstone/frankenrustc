//! Items, their attributes and the parameters of functions. After `rustc_parse/src/parser/item.rs`,
//! `rustc_parse/src/parser/function.rs` and `rustc_parse/src/parser/attr.rs` at 6f5af70d5 (MIT or Apache-2.0).

use super::path::{Style, is_any_name};
use super::{Gate, Parsed, Parser};
use crate::lex::{Edition, hash_of};
use crate::token::{Fragment, IS_STRING, Kind, Word};
use crate::tree::{
    AUTO, CONST, DEFAULT, FINAL, GLOB, GLOBAL, IN, INNER, LOADED, MACRO_STATEMENT, MUT, NAMED, NEGATIVE, NESTED,
    NodeKind, OF_TRAIT, PIN, REF, SAFE, TUPLE, TYPED, UNSAFE,
};

const MACRO_RULES: u32 = hash_of("macro_rules");

/// Where an item or a parameter stands, which decides what it can be.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Place {
    Module,
    Statement,
    Trait,
    Impl,
    Foreign,
    /// Parameters of a function pointer or of `Fn(…)`.
    Type,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum What {
    Use,
    Fn,
    ExternCrate,
    ForeignMod,
    Static,
    Trait,
    Impl,
    ConstBlock,
    Const,
    Reuse,
    Mod,
    Type,
    Enum,
    Struct,
    Union,
    Macro,
    MacroRules,
    MacroCall,
}

impl Parser<'_> {
    // Attributes.

    /// `#[…]` and documentation before something.
    #[inline]
    pub(super) fn outer_attributes(&mut self) -> Parsed {
        while matches!(self.kind, Kind::Pound | Kind::OuterLineDoc | Kind::OuterBlockDoc) {
            if self.kind == Kind::Pound {
                self.attribute(0)?;
            } else {
                self.leaf(NodeKind::Doc, self.at, 0);
                self.bump();
            }
        }
        Ok(())
    }

    /// `#![…]` and documentation at the start of what they belong to.
    pub(super) fn inner_attributes(&mut self) -> Parsed {
        loop {
            match self.kind {
                Kind::Pound if self.ahead(1).kind == Kind::Bang => self.attribute(INNER)?,
                Kind::InnerLineDoc | Kind::InnerBlockDoc => {
                    self.leaf(NodeKind::Doc, self.at, INNER);
                    self.bump();
                }
                _ => return Ok(()),
            }
        }
    }

    fn attribute(&mut self, flags: u16) -> Parsed {
        let node = self.open(NodeKind::Attr, self.at);
        self.flag(node, flags);
        self.bump();
        if flags & INNER != 0 {
            self.expect(Kind::Bang)?;
        }
        self.expect(Kind::OpenBracket)?;
        self.attribute_content(node)?;
        self.expect(Kind::CloseBracket)?;
        self.close(node);
        Ok(())
    }

    /// What stands between the brackets of the attribute that this node is.
    pub(super) fn attribute_content(&mut self, node: usize) -> Parsed {
        if self.opens(|fragment| fragment == Fragment::Meta) {
            return self.inside(|this| this.attribute_content(node));
        }
        if !self.eat_word(Word::Unsafe) {
            return self.attribute_inside();
        }
        self.flag(node, UNSAFE);
        self.expect(Kind::OpenParen)?;
        self.attribute_inside()?;
        self.expect(Kind::CloseParen)
    }

    fn attribute_inside(&mut self) -> Parsed {
        self.path(Style::Plain)?;
        if self.kind.is_open() {
            self.group()
        } else if self.eat(Kind::Eq) {
            self.expr()
        } else {
            Ok(())
        }
    }

    // Items.

    pub(super) fn item(&mut self, place: Place) -> Parsed {
        let start = self.here();
        self.outer_attributes()?;
        self.item_behind(start, place)
    }

    /// An item whose attributes are there already, from `start` on.
    pub(super) fn item_behind(&mut self, start: usize, place: Place) -> Parsed {
        if self.opens(|fragment| fragment == Fragment::Item) {
            return self.pasted_item(start, place);
        }
        self.enter()?;
        let node = self.open(NodeKind::Use, self.at);
        let has_group = self.opens(|fragment| fragment == Fragment::Vis);
        let is_public = self.visibility(false)?;
        if has_group && !is_public && !self.starts_item() {
            // An empty `$x:vis` is nothing at all, so that rustc goes on with whatever can come here.
            return self.unknown();
        }
        let is_all_public = is_public && self.tree.nodes[node + 1].size == 1;
        let mut how = 0;
        if self.word() == Word::Default && self.ahead(1).kind == Kind::Ident && !self.ahead(1).is(Word::As) {
            self.bump();
            how = DEFAULT;
        } else if self.word() == Word::Final {
            self.gate(Gate::FinalAssociatedFunctions);
            self.bump();
            how = FINAL;
        }
        let Some(what) = self.what() else { return self.fail() };
        let is_here = match place {
            Place::Module => true,
            Place::Statement => !matches!(what, What::MacroCall | What::ConstBlock),
            Place::Trait | Place::Impl => {
                matches!(what, What::Fn | What::Const | What::Type | What::MacroCall | What::Reuse)
            }
            Place::Foreign => matches!(what, What::Fn | What::Static | What::Type | What::MacroCall),
            Place::Type => false,
        };
        let can_be_default = matches!(what, What::Fn | What::Impl | What::Const | What::Type | What::Reuse);
        if !is_here
            || how != 0 && !can_be_default
            || is_public && matches!(what, What::MacroCall | What::MacroRules | What::ConstBlock)
            || is_all_public && what == What::Fn && !self.starts_fn()
        {
            return self.fail();
        }
        if how == DEFAULT {
            let gate = if what == What::Fn { Gate::MinSpecialization } else { Gate::Specialization };
            self.tree.gates.push((gate, self.at - 1));
        }
        self.flag(node, how);
        self.tree.nodes[node].token = self.at;
        match what {
            What::Use => {
                self.bump();
                self.use_tree()?;
                self.expect(Kind::Semi)?;
            }
            What::Fn => self.function(node, place)?,
            What::ExternCrate => self.extern_crate(node)?,
            What::ForeignMod => self.foreign_mod(node)?,
            What::Static => self.static_item(node)?,
            What::Trait => self.trait_item(node)?,
            What::Impl => self.impl_item(node)?,
            What::ConstBlock => {
                self.gate(Gate::ConstBlockItems);
                self.tree.nodes[node].kind = NodeKind::ConstItem;
                self.bump();
                self.block()?;
            }
            What::Const => self.const_item(node)?,
            What::Reuse => return self.unknown(),
            What::Mod => self.mod_item(node)?,
            What::Type => self.type_alias(node)?,
            What::Enum => {
                self.bump();
                self.named(node, NodeKind::Enum)?;
                self.generics()?;
                self.where_clause()?;
                self.list(Kind::OpenBrace, Self::variant)?;
            }
            What::Struct => self.struct_item(node)?,
            What::Union => {
                self.bump();
                self.named(node, NodeKind::Union)?;
                self.generics()?;
                self.where_clause()?;
                self.list(Kind::OpenBrace, Self::named_field)?;
            }
            What::Macro => {
                self.gate(Gate::DeclMacro);
                self.bump();
                self.named(node, NodeKind::MacroDef)?;
                if self.kind == Kind::OpenParen {
                    self.group()?;
                }
                if self.kind != Kind::OpenBrace {
                    return self.fail();
                }
                self.group()?;
            }
            What::MacroRules => {
                self.bump();
                self.expect(Kind::Bang)?;
                self.named(node, NodeKind::MacroRules)?;
                self.group_of_item()?;
            }
            What::MacroCall => {
                self.path(Style::Plain)?;
                self.tree.nodes[node].kind = NodeKind::MacroCall;
                self.tree.nodes[node].token = self.at;
                self.expect(Kind::Bang)?;
                self.group_of_item()?;
            }
        }
        self.close(node);
        self.adopt(start, node);
        self.leave();
        Ok(())
    }

    /// An item that a macro had `$x` for. It was parsed as one of a module, whatever this place is.
    fn pasted_item(&mut self, start: usize, place: Place) -> Parsed {
        let node = self.here();
        self.inside(|this| this.item(Place::Module))?;
        let kind = self.kind_of(node);
        let is_here = match place {
            Place::Module => true,
            Place::Statement => kind != NodeKind::ConstItem,
            Place::Trait | Place::Impl => {
                matches!(kind, NodeKind::Fn | NodeKind::Const | NodeKind::TypeAlias | NodeKind::MacroCall)
            }
            Place::Foreign => {
                matches!(kind, NodeKind::Fn | NodeKind::Static | NodeKind::TypeAlias | NodeKind::MacroCall)
            }
            Place::Type => false,
        };
        if place == Place::Statement && kind == NodeKind::MacroCall {
            self.flag(node, MACRO_STATEMENT);
        }
        self.adopt(start, node);
        if is_here { Ok(()) } else { self.fail() }
    }

    /// Whether an item starts here. A macro call is none, because it could be an expression too.
    pub(super) fn starts_item(&self) -> bool {
        matches!(self.word(), Word::Pub | Word::Final)
            || !matches!(self.what(), None | Some(What::MacroCall | What::ConstBlock))
    }

    /// Whether it does, although the word that comes next could be a name.
    pub(super) fn is_item_with_free_word(&self) -> bool {
        let next = self.ahead(1);
        match self.word() {
            Word::Union => self.is_name(1),
            Word::Auto => next.is(Word::Trait),
            Word::Async => next.is(Word::Fn),
            Word::Reuse => self.is_reuse(),
            Word::None => self.is_macro_rules(),
            _ => false,
        }
    }

    fn is_macro_rules(&self) -> bool {
        let token = self.tokens.list[self.at as usize];
        token.hash() == Some(MACRO_RULES)
            && token.kind == Kind::Ident
            && (is_any_name(self.ahead(1)) || self.ahead(1).kind == Kind::Bang && is_any_name(self.ahead(2)))
    }

    fn is_reuse(&self) -> bool {
        self.ahead(1).kind != Kind::PathSep && self.starts_path(1) || self.is_impl(1)
    }

    fn is_impl(&self, distance: u32) -> bool {
        let mut at = distance;
        while at < distance + 2 && matches!(self.ahead(at).word(), Word::Const | Word::Unsafe) {
            at += 1;
        }
        self.ahead(at).is(Word::Impl)
    }

    /// `const unsafe auto trait`, or less.
    fn is_trait(&self, distance: u32) -> bool {
        let mut at = distance;
        for word in [Word::Const, Word::Unsafe, Word::Auto] {
            at += u32::from(self.ahead(at).is(word));
        }
        self.ahead(at).is(Word::Trait)
    }

    /// `impl(crate) trait`.
    fn is_restricted_trait(&self) -> bool {
        self.word() == Word::Impl
            && self.ahead(1).kind == Kind::OpenParen
            && (self.ahead(2).is(Word::In) || self.is_trait(self.tokens.partner(self.at + 1) + 1 - self.at))
    }

    fn what(&self) -> Option<What> {
        let next = self.ahead(1);
        Some(match self.word() {
            Word::Fn => What::Fn,
            Word::Use => {
                let distance = 1 + u32::from(matches!(next.word(), Word::Move | Word::Async));
                if matches!(self.ahead(distance).kind, Kind::Or | Kind::OrOr) {
                    return None;
                }
                What::Use
            }
            Word::Struct => What::Struct,
            Word::Enum => What::Enum,
            Word::Mod => What::Mod,
            Word::Type => What::Type,
            Word::Macro => What::Macro,
            Word::Trait => What::Trait,
            Word::Impl if self.is_restricted_trait() => What::Trait,
            Word::Impl => What::Impl,
            Word::Union if self.is_name(1) => What::Union,
            Word::Reuse if self.is_reuse() => What::Reuse,
            Word::Auto if next.is(Word::Trait) => What::Trait,
            Word::Static => {
                if matches!(next.kind, Kind::Or | Kind::OrOr) || matches!(next.word(), Word::Move | Word::Use) {
                    return None;
                }
                What::Static
            }
            Word::Const | Word::Async | Word::Unsafe | Word::Safe | Word::Gen | Word::Extern if self.starts_fn() => {
                What::Fn
            }
            // rustc does not expect this, but when it looks for keywords in capitals, it finds a function.
            Word::Async | Word::Gen if next.is(Word::Safe) => What::Fn,
            Word::Extern if next.is(Word::Crate) => What::ExternCrate,
            Word::Extern => What::ForeignMod,
            Word::Unsafe | Word::Safe if next.is(Word::Static) => What::Static,
            Word::Unsafe if self.is_unsafe_foreign_mod() => What::ForeignMod,
            Word::Unsafe if next.is(Word::Mod) => What::Mod,
            Word::Unsafe | Word::Const if self.is_trait(0) => What::Trait,
            Word::Unsafe | Word::Const if self.is_impl(0) => What::Impl,
            Word::Const => {
                if self.is_block(1) {
                    What::ConstBlock
                } else if super::expr::starts_closure_behind_const(next) {
                    return None;
                } else {
                    What::Const
                }
            }
            Word::None if self.is_macro_rules() => What::MacroRules,
            _ if self.kind != Kind::Lt && self.kind != Kind::Shl && self.at_path() => What::MacroCall,
            _ => return None,
        })
    }

    /// Whether what starts here is a function, as an item or a type.
    pub(super) fn starts_fn(&self) -> bool {
        let next = self.ahead(1);
        let is_first =
            |word| matches!(word, Word::Const | Word::Async | Word::Unsafe | Word::Safe | Word::Gen | Word::Extern);
        let word = self.word();
        if word == Word::Fn {
            return true;
        }
        if !is_first(word) {
            return false;
        }
        next.is(Word::Fn)
            || is_first(next.word())
                && self.is_reserved(next.word(), self.index(1))
                && !self.is_unsafe_foreign_mod()
                && !self.is_async_gen_block()
                && !matches!(self.ahead(2).word(), Word::Auto | Word::Trait | Word::Impl)
            || word == Word::Extern && self.abi_size(1) != 0 && self.ahead(1 + self.abi_size(1)).is(Word::Fn)
    }

    fn is_async_gen_block(&self) -> bool {
        self.word() == Word::Async
            && self.ahead(1).is(Word::Gen)
            && (self.is_block(2) || matches!(self.ahead(2).word(), Word::Move | Word::Use) && self.is_block(3))
    }

    fn is_unsafe_foreign_mod(&self) -> bool {
        self.word() == Word::Unsafe
            && self.ahead(1).is(Word::Extern)
            && self.ahead(2 + self.abi_size(2)).kind == Kind::OpenBrace
    }

    /// How many tokens so far on are the string behind `extern`.
    fn abi_size(&self, distance: u32) -> u32 {
        let token = self.ahead(distance);
        let is_literal =
            |fragment: Fragment| fragment == Fragment::Literal || fragment.is_expr() && token.detail & IS_STRING != 0;
        if matches!(token.kind, Kind::Str | Kind::RawStr) {
            1
        } else if token.opens(is_literal) {
            self.tokens.partner(self.at + distance) + 1 - (self.at + distance)
        } else {
            0
        }
    }

    /// Takes the name of an item for its node.
    fn named(&mut self, node: usize, kind: NodeKind) -> Parsed {
        self.tree.nodes[node].kind = kind;
        self.tree.nodes[node].token = self.name()?;
        Ok(())
    }

    /// Brackets, and `;` unless they are braces.
    fn group_of_item(&mut self) -> Parsed {
        let has_braces = self.kind == Kind::OpenBrace;
        self.group()?;
        if has_braces { Ok(()) } else { self.expect(Kind::Semi) }
    }

    /// `pub`, `pub(crate)` or `pub(in path)`, if it is there.
    pub(super) fn visibility(&mut self, before_type: bool) -> Parsed<bool> {
        if self.opens(|fragment| fragment == Fragment::Vis) {
            return self.inside(|this| this.visibility(true));
        }
        if self.word() != Word::Pub {
            return Ok(false);
        }
        let node = self.open(NodeKind::Visibility, self.at);
        self.bump();
        if self.kind == Kind::OpenParen {
            if self.is_restriction() {
                self.restriction_inside(node)?;
            } else if !before_type {
                return self.fail();
            }
        }
        Ok(true)
    }

    /// Whether `(crate)`, `(self)`, `(super)` or `(in path)` comes next.
    fn is_restriction(&self) -> bool {
        let word = self.ahead(1).word();
        word == Word::In
            || matches!(word, Word::Crate | Word::SelfLower | Word::Super) && self.ahead(2).kind == Kind::CloseParen
    }

    fn restriction_inside(&mut self, node: usize) -> Parsed {
        self.expect(Kind::OpenParen)?;
        if self.eat_word(Word::In) {
            self.flag(node, IN);
        }
        self.path(Style::Plain)?;
        self.expect(Kind::CloseParen)?;
        self.close(node);
        Ok(())
    }

    /// `impl(…)` before a trait and `mut(…)` before a field.
    fn restriction(&mut self, word: Word, gate: Gate) -> Parsed {
        if self.word() != word || self.ahead(1).kind != Kind::OpenParen {
            return Ok(());
        }
        self.gate(gate);
        let node = self.open(NodeKind::Restriction, self.at);
        self.bump();
        if self.is_restriction() { self.restriction_inside(node) } else { self.fail() }
    }

    fn rename(&mut self) -> Parsed {
        if self.eat_word(Word::As) {
            let name = self.name_or_underscore()?;
            self.leaf(NodeKind::Rename, name, 0);
        }
        Ok(())
    }

    fn use_tree(&mut self) -> Parsed {
        self.enter()?;
        let node = self.open(NodeKind::UseTree, self.at);
        let is_tail = |kind| matches!(kind, Kind::OpenBrace | Kind::Star);
        let has_path = !is_tail(self.kind) && !(self.kind == Kind::PathSep && is_tail(self.ahead(1).kind));
        if has_path {
            self.path(Style::Plain)?;
        }
        let has_sep = self.eat(Kind::PathSep);
        if has_sep && !has_path {
            self.flag(node, GLOBAL);
        }
        match self.kind {
            _ if has_path && !has_sep => self.rename()?,
            Kind::Star => {
                self.bump();
                self.flag(node, GLOB);
            }
            Kind::OpenBrace => {
                self.flag(node, NESTED);
                self.list(Kind::OpenBrace, Self::use_tree)?;
            }
            _ => return self.fail(),
        }
        self.close(node);
        self.leave();
        Ok(())
    }

    fn extern_crate(&mut self, node: usize) -> Parsed {
        self.bump();
        self.bump();
        self.tree.nodes[node].kind = NodeKind::ExternCrate;
        self.tree.nodes[node].token = self.at;
        if !self.eat_word(Word::SelfLower) {
            self.name()?;
        }
        self.rename()?;
        self.expect(Kind::Semi)
    }

    fn foreign_mod(&mut self, node: usize) -> Parsed {
        self.tree.nodes[node].kind = NodeKind::ForeignMod;
        if self.eat_word(Word::Unsafe) {
            self.flag(node, UNSAFE);
        }
        self.abi()?;
        self.item_list(Place::Foreign)
    }

    /// `extern "C"` or `extern`.
    fn abi(&mut self) -> Parsed {
        let at = self.at;
        self.expect_word(Word::Extern)?;
        if self.kind == Kind::OpenGroup && self.abi_size(0) != 0 {
            return self.inside(Self::abi_name);
        }
        if self.kind.is_literal() {
            return self.abi_name();
        }
        self.leaf(NodeKind::Abi, at, 0);
        Ok(())
    }

    fn abi_name(&mut self) -> Parsed {
        if self.kind == Kind::OpenGroup && self.abi_size(0) != 0 {
            return self.inside(Self::abi_name);
        }
        let token = self.tokens.list[self.at as usize];
        if !matches!(token.kind, Kind::Str | Kind::RawStr) || token.suffix() != 0 {
            return self.fail();
        }
        self.leaf(NodeKind::Abi, self.at, 0);
        self.bump();
        Ok(())
    }

    fn item_list(&mut self, place: Place) -> Parsed {
        self.expect(Kind::OpenBrace)?;
        self.inner_attributes()?;
        while !self.eat(Kind::CloseBrace) {
            self.item(place)?;
        }
        Ok(())
    }

    fn safety(&mut self) -> u16 {
        if self.eat_word(Word::Unsafe) {
            UNSAFE
        } else if self.eat_word(Word::Safe) {
            SAFE
        } else {
            0
        }
    }

    fn static_item(&mut self, node: usize) -> Parsed {
        let how = self.safety();
        self.bump();
        let how = how | if self.eat_word(Word::Mut) { MUT } else { 0 };
        self.flag(node, how);
        self.named(node, NodeKind::Static)?;
        self.expect(Kind::Colon)?;
        self.ty()?;
        if self.eat(Kind::Eq) {
            self.expr()?;
        }
        self.expect(Kind::Semi)
    }

    fn const_item(&mut self, node: usize) -> Parsed {
        self.bump();
        self.tree.nodes[node].kind = NodeKind::Const;
        self.tree.nodes[node].token = self.name_or_underscore()?;
        if self.kind == Kind::Lt {
            self.gate(Gate::GenericConstItems);
        }
        self.generics()?;
        self.expect(Kind::Colon)?;
        self.ty()?;
        let has_where = self.word() == Word::Where;
        if has_where {
            self.gate(Gate::GenericConstItems);
        }
        self.where_clause()?;
        if self.kind == Kind::Eq {
            if has_where {
                return self.fail();
            }
            self.bump();
            self.expr()?;
            if self.word() == Word::Where {
                self.gate(Gate::GenericConstItems);
            }
            self.where_clause()?;
        }
        self.expect(Kind::Semi)
    }

    fn type_alias(&mut self, node: usize) -> Parsed {
        self.bump();
        self.named(node, NodeKind::TypeAlias)?;
        self.generics()?;
        if self.eat(Kind::Colon) {
            self.bounds()?;
        }
        self.where_clause()?;
        if self.eat(Kind::Eq) {
            self.ty()?;
            self.where_clause()?;
        }
        self.expect(Kind::Semi)
    }

    fn mod_item(&mut self, node: usize) -> Parsed {
        let how = self.safety();
        self.flag(node, how);
        self.expect_word(Word::Mod)?;
        self.named(node, NodeKind::Mod)?;
        if self.eat(Kind::Semi) {
            return Ok(());
        }
        self.flag(node, LOADED);
        self.item_list(Place::Module)
    }

    fn trait_item(&mut self, node: usize) -> Parsed {
        let start = self.here();
        self.restriction(Word::Impl, Gate::ImplRestriction)?;
        let has_restriction = self.here() != start;
        let mut how = 0;
        if self.word() == Word::Const {
            self.gate(Gate::ConstTraitImpl);
            self.bump();
            how |= CONST;
        }
        how |= self.safety();
        if self.word() == Word::Auto {
            self.gate(Gate::AutoTraits);
            self.bump();
            how |= AUTO;
        }
        self.flag(node, how);
        self.expect_word(Word::Trait)?;
        self.named(node, NodeKind::Trait)?;
        self.generics()?;
        let has_bounds = self.eat(Kind::Colon);
        if has_bounds {
            self.bounds()?;
        }
        if self.kind == Kind::Eq {
            if has_bounds || has_restriction || how & !CONST != 0 {
                return self.fail();
            }
            self.gate(Gate::TraitAlias);
            self.bump();
            self.tree.nodes[node].kind = NodeKind::TraitAlias;
            self.bounds()?;
            self.where_clause()?;
            return self.expect(Kind::Semi);
        }
        self.where_clause()?;
        self.item_list(Place::Trait)
    }

    fn impl_item(&mut self, node: usize) -> Parsed {
        self.tree.nodes[node].kind = NodeKind::Impl;
        let mut how = 0;
        if self.word() == Word::Const {
            self.gate(Gate::ConstTraitImpl);
            self.bump();
            how |= CONST;
        }
        how |= self.safety();
        self.expect_word(Word::Impl)?;
        self.tree.nodes[node].token = self.at - 1;
        if self.starts_generics(0) {
            self.generics()?;
        }
        // `impl async A` is no syntax, but `async` could start a bound.
        if self.word() == Word::Async && (self.edition() >= Edition::E2018 || self.is_name(1)) {
            return self.fail();
        }
        if self.kind == Kind::Bang && self.type_ahead(1) {
            self.gate(Gate::NegativeImpls);
            self.bump();
            how |= NEGATIVE;
        }
        let first = self.here();
        if self.word() == Word::For && self.ahead(1).kind != Kind::Lt {
            return self.fail();
        }
        self.ty()?;
        if self.eat_word(Word::For) {
            if self.kind_of(first) != NodeKind::Path {
                return self.fail();
            }
            how |= OF_TRAIT;
            // `impl A for .. {}` is no syntax any more, but rustc's parser takes it.
            if self.kind == Kind::DotDot {
                return self.unknown();
            }
            self.ty()?;
        } else if how & !CONST != 0 || self.tree.nodes[node].has(DEFAULT) {
            return self.fail();
        } else {
            // rustc says nothing about `final` here, and forgets it.
            self.tree.nodes[node].flags &= !FINAL;
        }
        self.flag(node, how);
        self.where_clause()?;
        self.item_list(Place::Impl)
    }

    fn struct_item(&mut self, node: usize) -> Parsed {
        self.bump();
        self.named(node, NodeKind::Struct)?;
        self.generics()?;
        let has_where = self.word() == Word::Where;
        self.where_clause()?;
        match self.kind {
            Kind::OpenBrace => {
                self.flag(node, NAMED);
                self.list(Kind::OpenBrace, Self::named_field)?;
                Ok(())
            }
            Kind::OpenParen if !has_where => {
                self.flag(node, TUPLE);
                self.list(Kind::OpenParen, Self::tuple_field)?;
                self.where_clause()?;
                self.expect(Kind::Semi)
            }
            _ => self.expect(Kind::Semi),
        }
    }

    fn variant(&mut self) -> Parsed {
        let start = self.here();
        self.outer_attributes()?;
        let node = self.open(NodeKind::Variant, self.at);
        self.visibility(false)?;
        if self.word() == Word::Underscore {
            self.gate(Gate::UnnamedEnumVariants);
        }
        self.tree.nodes[node].token = self.name_or_underscore()?;
        if self.kind == Kind::OpenBrace {
            self.flag(node, NAMED);
            self.list(Kind::OpenBrace, Self::named_field)?;
        } else if self.kind == Kind::OpenParen {
            self.flag(node, TUPLE);
            self.list(Kind::OpenParen, Self::tuple_field)?;
        }
        if self.eat(Kind::Eq) {
            self.expr()?;
        }
        self.close(node);
        self.adopt(start, node);
        Ok(())
    }

    fn named_field(&mut self) -> Parsed {
        let start = self.here();
        self.outer_attributes()?;
        let node = self.open(NodeKind::Field, self.at);
        self.visibility(false)?;
        self.restriction(Word::Mut, Gate::MutRestriction)?;
        if self.word() == Word::Unsafe {
            self.gate(Gate::UnsafeFields);
            self.bump();
            self.flag(node, UNSAFE);
        }
        self.named(node, NodeKind::Field)?;
        self.expect(Kind::Colon)?;
        self.ty()?;
        if self.kind == Kind::Eq {
            self.gate(Gate::DefaultFieldValues);
            self.bump();
            self.expr()?;
        }
        self.close(node);
        self.adopt(start, node);
        Ok(())
    }

    fn tuple_field(&mut self) -> Parsed {
        let start = self.here();
        self.outer_attributes()?;
        let node = self.open(NodeKind::Field, self.at);
        self.visibility(true)?;
        self.restriction(Word::Mut, Gate::MutRestriction)?;
        self.tree.nodes[node].token = self.at;
        self.ty()?;
        if self.kind == Kind::Eq {
            return self.unknown();
        }
        self.close(node);
        self.adopt(start, node);
        Ok(())
    }

    // Functions.

    /// `const async unsafe extern "C" fn`. Returns the flags, and adds them to the node.
    pub(super) fn fn_header(&mut self, node: usize) -> Parsed<u16> {
        let mut how = if self.eat_word(Word::Const) { CONST } else { 0 };
        how |= self.coroutine_words();
        how |= self.safety();
        if self.word() == Word::Extern {
            self.abi()?;
        }
        self.expect_word(Word::Fn)?;
        self.flag(node, how);
        Ok(how)
    }

    fn function(&mut self, node: usize, place: Place) -> Parsed {
        self.fn_header(node)?;
        self.named(node, NodeKind::Fn)?;
        self.generics()?;
        self.params(place)?;
        self.output(true)?;
        self.where_clause()?;
        if !self.is_block(0) {
            // `contract_requires { … }` and the like, which only macros of the library write.
            return if self.kind == Kind::Ident { self.unknown() } else { self.expect(Kind::Semi) };
        }
        if self.bodies {
            return self.block_expr();
        }
        self.leaf(NodeKind::Unread, self.at, 0);
        self.go_to(self.tokens.partner(self.at) + 1);
        Ok(())
    }

    pub(super) fn params(&mut self, place: Place) -> Parsed {
        let mut is_first = true;
        self.list(Kind::OpenParen, |this| this.param(place, std::mem::take(&mut is_first)))?;
        Ok(())
    }

    /// One parameter: `name: type`, a type alone where that is allowed, or `self`.
    pub(super) fn param(&mut self, place: Place, is_first: bool) -> Parsed {
        let start = self.here();
        self.outer_attributes()?;
        let node = self.open(NodeKind::Param, self.at);
        if self.self_param(node)? {
            if !is_first {
                return self.fail();
            }
            self.close(node);
            self.adopt(start, node);
            return Ok(());
        }
        let needs_name = self.kind != Kind::DotDotDot
            && match place {
                Place::Type => false,
                Place::Trait => self.edition() >= Edition::E2018,
                _ => true,
            };
        let is_const = !matches!(place, Place::Type | Place::Foreign)
            && self.word() == Word::Const
            && self.is_name(1)
            && self.ahead(2).kind == Kind::Colon;
        if is_const {
            self.gate(Gate::FunctionArgConstGenerics);
            self.bump();
            self.flag(node, CONST);
        }
        self.flag(node, TYPED);
        if needs_name || self.has_name() {
            self.flag(node, NAMED);
            self.simple_pattern()?;
            self.expect(Kind::Colon)?;
            self.ty_with(true, !is_const)?;
        } else {
            self.ty_with(true, true)?;
            if !matches!(self.kind, Kind::Comma | Kind::CloseParen) {
                return self.fail();
            }
        }
        self.close(node);
        self.adopt(start, node);
        Ok(())
    }

    /// Whether what comes looks like `name:`, `mut name:` or `&name:`.
    fn has_name(&self) -> bool {
        if self.opens(Fragment::is_pat) {
            return self.tokens.list[self.tokens.partner(self.at) as usize + 1].kind == Kind::Colon;
        }
        let distance = u32::from(matches!(self.kind, Kind::And | Kind::AndAnd) || self.word() == Word::Mut);
        is_any_name(self.ahead(distance)) && self.ahead(distance + 1).kind == Kind::Colon
    }

    /// `self`, `mut self: T`, `&'a mut self`, if it is there.
    fn self_param(&mut self, node: usize) -> Parsed<bool> {
        let is_self = |this: &Self, distance: u32| {
            this.ahead(distance).is(Word::SelfLower) && this.ahead(distance + 1).kind != Kind::PathSep
        };
        match self.kind {
            Kind::Ident => {
                let is_mut = self.word() == Word::Mut;
                if !is_self(self, u32::from(is_mut)) {
                    return Ok(false);
                }
                if is_mut {
                    self.bump();
                    self.flag(node, MUT);
                }
                self.tree.nodes[node].token = self.at;
                self.bump();
                if self.eat(Kind::Colon) {
                    self.flag(node, TYPED);
                    self.ty()?;
                }
            }
            Kind::And => {
                let mut distance = 1;
                let has_lifetime = matches!(self.ahead(1).kind, Kind::Lifetime | Kind::RawLifetime);
                distance += u32::from(has_lifetime);
                let is_pinned = self.is_pinned(distance);
                distance += u32::from(is_pinned);
                let word = self.ahead(distance).word();
                distance += u32::from(word == Word::Mut || is_pinned);
                if !is_self(self, distance) {
                    return Ok(false);
                }
                self.bump();
                if has_lifetime {
                    self.lifetime()?;
                }
                if is_pinned {
                    self.gate(Gate::PinErgonomics);
                }
                let how = REF | if is_pinned { PIN } else { 0 } | if word == Word::Mut { MUT } else { 0 };
                self.flag(node, how);
                self.go_to(self.at + distance - 1 - u32::from(has_lifetime));
                self.tree.nodes[node].token = self.at;
                self.bump();
                // A type is wrong here, but rustc says nothing if there is none behind the `:`.
                let has_colon = self.recovers && self.eat(Kind::Colon);
                if has_colon && !matches!(self.kind, Kind::Comma | Kind::CloseParen) {
                    return self.fail();
                }
            }
            Kind::Star => {
                let word = self.ahead(1).word();
                let distance = 1 + u32::from(matches!(word, Word::Const | Word::Mut));
                return if is_self(self, distance) { self.fail() } else { Ok(false) };
            }
            _ => return Ok(false),
        }
        self.tree.nodes[node].kind = NodeKind::SelfParam;
        Ok(true)
    }
}

const _: () = assert!(DEFAULT & (CONST | UNSAFE | SAFE | OF_TRAIT | NEGATIVE) == 0);
