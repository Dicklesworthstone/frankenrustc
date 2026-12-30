//! Paths, their arguments, and the generics of items. After `rustc_parse/src/parser/path.rs` and
//! `rustc_parse/src/parser/generics.rs` at 6f5af70d5 (MIT or Apache-2.0).

use super::{GENERIC, Gate, Parsed, Parser};
use crate::token::{Fragment, IS_PATH, Kind, Token, Word};
use crate::tree::{CONST, GLOBAL, NAMED, NodeKind, OF_TRAIT, SEGMENTS};

/// Where a path stands, which decides what may follow a name.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Style {
    /// `a<T>`, `a(T) -> U` and `a::<T>`.
    Type,
    /// `a::<T>` only, because `a < b` compares. So also in patterns.
    Expr,
    /// No arguments.
    Plain,
}

impl Parser<'_> {
    /// A path that does not start with `<`.
    pub(super) fn path(&mut self, style: Style) -> Parsed {
        let start = self.here();
        if self.kind == Kind::OpenGroup {
            return self.pasted_path(start, style);
        }
        let is_global = self.eat(Kind::PathSep);
        let path = self.open(NodeKind::Path, self.at);
        debug_assert_eq!(path, start);
        if is_global {
            self.flag(path, GLOBAL);
        }
        // Names without arguments need no node of their own.
        let mut has_segments = false;
        loop {
            let token = self.at;
            if self.kind == Kind::Ident && super::is_in_paths(self.word()) {
                self.bump();
            } else {
                self.name()?;
            }
            let has_arguments = match self.kind {
                Kind::Lt | Kind::Shl | Kind::OpenParen | Kind::LArrow => style == Style::Type,
                Kind::PathSep if style != Style::Plain && starts_arguments(self.ahead(1).kind) => {
                    self.bump();
                    true
                }
                _ => false,
            };
            let has_angles = has_arguments && self.kind != Kind::OpenParen;
            if has_segments {
                let segment = self.open(NodeKind::Segment, token);
                if has_arguments {
                    self.arguments()?;
                    self.close(segment);
                }
            } else {
                match self.tree.nodes[path].count.checked_add(1) {
                    Some(count) => self.tree.nodes[path].count = count,
                    // So many names are possible, and need a node each.
                    None => return self.unknown(),
                }
                if has_arguments {
                    self.arguments()?;
                }
            }
            if self.kind != Kind::PathSep || matches!(self.ahead(1).kind, Kind::OpenBrace | Kind::Star) {
                if has_angles && style == Style::Expr && self.recovers && self.has_angles_too_many() {
                    return self.fail();
                }
                break;
            }
            self.bump();
            if has_arguments && !has_segments {
                has_segments = true;
                self.split_path(path);
            }
        }
        self.close(path);
        Ok(())
    }

    /// `a::<b>> ::c` could be a comparison, but rustc takes the second `>` for a mistake.
    fn has_angles_too_many(&self) -> bool {
        let is_angle = |kind| matches!(kind, Kind::Gt | Kind::Shr);
        if !is_angle(self.kind) {
            return false;
        }
        let mut distance = 1;
        while is_angle(self.ahead(distance).kind) {
            distance += 1;
        }
        self.ahead(distance).kind == Kind::PathSep
    }

    /// A path that a macro had `$x` for. It cannot go on behind that.
    fn pasted_path(&mut self, start: usize, style: Style) -> Parsed {
        let token = self.tokens.list[self.at as usize];
        let is_path = |fragment| fragment == Fragment::Path || fragment == Fragment::Ty && token.detail & IS_PATH != 0;
        if !self.opens(is_path) {
            return self.fail();
        }
        self.inside(|this| this.path(Style::Type))?;
        let has_arguments = self.here() != start + 1;
        if style == Style::Plain && has_arguments { self.fail() } else { Ok(()) }
    }

    /// Gives each name of a path a node, because one that is not the last has arguments.
    #[cold]
    fn split_path(&mut self, path: usize) {
        let node = self.tree.nodes[path];
        let names = usize::from(node.count);
        let arguments = (self.here() - path - 1) as u32;
        let segments = (0..node.count).map(|name| {
            let size = if name + 1 == node.count { arguments + 1 } else { 1 };
            let token = node.token + 2 * u32::from(name);
            crate::tree::Node { kind: NodeKind::Segment, count: 0, flags: 0, token, size }
        });
        self.tree.nodes.splice(path + 1..path + 1, segments);
        debug_assert_eq!(self.here(), path + 1 + names + arguments as usize);
        let node = &mut self.tree.nodes[path];
        node.count = 0;
        node.flags |= SEGMENTS;
    }

    /// `<type as path>::path`.
    pub(super) fn qualified_path(&mut self, style: Style) -> Parsed {
        let node = self.open(NodeKind::QPath, self.at);
        let half = self.half();
        self.flag(node, half);
        self.expect_sign(Kind::Lt)?;
        self.ty()?;
        if self.eat_word(Word::As) {
            self.flag(node, OF_TRAIT);
            self.path(Style::Type)?;
        }
        self.expect(Kind::Gt)?;
        if matches!(self.ahead(1).kind, Kind::OpenBrace | Kind::Star) {
            return self.unknown();
        }
        self.expect(Kind::PathSep)?;
        // The names behind it have no second `::` before them.
        if self.kind == Kind::PathSep {
            return self.fail();
        }
        self.path(style)?;
        self.close(node);
        Ok(())
    }

    /// Either of them.
    pub(super) fn any_path(&mut self, style: Style) -> Parsed {
        if matches!(self.kind, Kind::Lt | Kind::Shl) { self.qualified_path(style) } else { self.path(style) }
    }

    /// `<…>` or `(…) -> type` behind a name.
    pub(super) fn arguments(&mut self) -> Parsed {
        if self.kind != Kind::OpenParen {
            let node = self.open(NodeKind::Args, self.at);
            self.expect_sign(Kind::Lt)?;
            while self.argument()? {
                if !self.eat(Kind::Comma) {
                    break;
                }
            }
            self.expect_sign(Kind::Gt)?;
            self.close(node);
            return Ok(());
        }
        if self.ahead(1).kind == Kind::DotDot {
            self.gate(Gate::ReturnTypeNotation);
            self.leaf(NodeKind::ElidedArgs, self.at, 0);
            self.bump();
            self.bump();
            self.expect(Kind::CloseParen)?;
            return if self.kind == Kind::RArrow { self.fail() } else { Ok(()) };
        }
        let node = self.open(NodeKind::ParenArgs, self.at);
        let mut is_first = true;
        self.list(Kind::OpenParen, |this| {
            let start = this.here();
            let at = this.at;
            this.param(super::item::Place::Type, std::mem::take(&mut is_first))?;
            // Only types are stable here, and they need no node around them.
            let param = this.tree.nodes[start];
            let is_plain = param.kind == NodeKind::Param
                && !param.has(NAMED)
                && !matches!(this.kind_of(start + 1), NodeKind::Attr | NodeKind::Doc | NodeKind::VariadicType);
            if is_plain {
                this.tree.nodes.remove(start);
            } else {
                this.tree.gates.push((Gate::NamedFnTraitParameters, at));
            }
            Ok(())
        })?;
        if self.kind == Kind::RArrow {
            let output = self.open(NodeKind::Output, self.at);
            self.bump();
            self.ty_before_path(false, false)?;
            self.close(output);
        }
        self.close(node);
        Ok(())
    }

    /// One argument between `<` and `>`, if there is one.
    fn argument(&mut self) -> Parsed<bool> {
        let start = self.here();
        if !self.plain_argument()? {
            return Ok(false);
        }
        if !matches!(self.kind, Kind::Colon | Kind::Eq) {
            return Ok(true);
        }
        // `Item = u8`: what was taken for a type is a name.
        let node = self.tree.nodes[start];
        if node.kind != NodeKind::Path || node.count != 1 || node.flags != 0 {
            return self.fail();
        }
        self.tree.nodes[start].kind = NodeKind::AssocArg;
        self.tree.nodes[start].count = 0;
        if self.eat(Kind::Colon) {
            self.bounds()?;
        } else {
            let at = self.at;
            self.bump();
            let value = self.here();
            if !self.plain_argument()? || self.kind_of(value) == NodeKind::Lifetime {
                return self.fail();
            }
            if self.kind_of(value) == NodeKind::ConstArg {
                self.tree.gates.push((Gate::AssociatedConstEquality, at));
            }
        }
        self.close(start);
        Ok(true)
    }

    fn plain_argument(&mut self) -> Parsed<bool> {
        if self.kind == Kind::Lifetime || self.kind == Kind::RawLifetime {
            if !matches!(self.ahead(1).kind, Kind::Plus | Kind::PlusEq) {
                self.lifetime()?;
                return Ok(true);
            }
        } else if self.starts_const_argument() {
            self.const_argument()?;
            return Ok(true);
        }
        let is_type = self.starts_type();
        if is_type {
            self.ty()?;
        }
        Ok(is_type)
    }

    /// A block, a literal, or `true` and `false`. Anything else needs a block around it.
    fn starts_const_argument(&self) -> bool {
        match self.kind {
            Kind::OpenBrace | Kind::Minus => true,
            Kind::Ident => match self.word() {
                Word::True | Word::False => !self.is_from_fragment(),
                Word::Const => self.ahead(1).kind == Kind::OpenBrace,
                _ => false,
            },
            Kind::OpenGroup => {
                self.opens(|fragment| fragment.is_expr() || matches!(fragment, Fragment::Block | Fragment::Literal))
            }
            kind => kind.is_literal(),
        }
    }

    /// The value of a constant, as an argument or as what a parameter is without one.
    pub(super) fn const_argument(&mut self) -> Parsed {
        let node = self.open(NodeKind::ConstArg, self.at);
        // In `A<-1>`, the first token is `<-`.
        let half = self.half();
        self.flag(node, half);
        if self.kind == Kind::OpenBrace {
            self.block_expr()?;
        } else {
            let start = self.here();
            self.with_rules(GENERIC, |this| this.expr_from(0))?;
            let root = self.tree.nodes[start];
            // The default of a parameter can have attributes.
            let first_part = crate::tree::parts(&self.tree.nodes, start).next();
            let is_simple = match root.kind {
                NodeKind::Block => {
                    if root.has(CONST) {
                        self.gate(Gate::GcaMinConstItems);
                    }
                    !root.has(crate::tree::ASYNC | crate::tree::GEN | crate::tree::TRY)
                }
                NodeKind::Literal => true,
                NodeKind::Neg => first_part.is_some_and(|part| self.kind_of(part) == NodeKind::Literal),
                NodeKind::Path => root.count == 1 && first_part.is_none() && !root.has(GLOBAL),
                _ => false,
            };
            if !is_simple {
                return self.fail();
            }
        }
        self.close(node);
        Ok(())
    }

    /// A lifetime. Its name can be `_` or `static`, but no other keyword.
    pub(super) fn lifetime(&mut self) -> Parsed {
        if !matches!(self.kind, Kind::Lifetime | Kind::RawLifetime) {
            return self.fail();
        }
        let word = self.tokens.list[self.at as usize].word_of_lifetime();
        if !matches!(word, Word::Static | Word::Underscore) && self.is_reserved(word, self.at as usize) {
            return self.fail();
        }
        self.leaf(NodeKind::Lifetime, self.at, 0);
        self.bump();
        Ok(())
    }

    /// Whether there are generics between `<` and `>` here and not a path that starts with `<`, after `impl` or `for`.
    pub(super) fn starts_generics(&self, distance: u32) -> bool {
        if self.ahead(distance).kind != Kind::Lt {
            return false;
        }
        let first = self.ahead(distance + 1);
        match first.kind {
            Kind::Pound | Kind::Gt => true,
            Kind::Lifetime | Kind::RawLifetime | Kind::Ident | Kind::RawIdent => {
                first.is(Word::Const)
                    || matches!(
                        self.ahead(distance + 2).kind,
                        Kind::Gt | Kind::Comma | Kind::Colon | Kind::Eq | Kind::Question
                    )
            }
            _ => false,
        }
    }

    /// `<'a, T: Copy, const N: usize>`, if it is there.
    pub(super) fn generics(&mut self) -> Parsed {
        if !matches!(self.kind, Kind::Lt | Kind::Shl | Kind::Le | Kind::ShlEq | Kind::LArrow) {
            return Ok(());
        }
        let node = self.open(NodeKind::Generics, self.at);
        self.generic_params()?;
        self.close(node);
        Ok(())
    }

    /// `for<'a>`, if it is there.
    pub(super) fn binder(&mut self) -> Parsed<bool> {
        if self.word() != Word::For {
            return Ok(false);
        }
        let node = self.open(NodeKind::Binder, self.at);
        self.bump();
        self.generic_params()?;
        self.close(node);
        Ok(true)
    }

    pub(super) fn generic_params(&mut self) -> Parsed {
        self.expect_sign(Kind::Lt)?;
        loop {
            let start = self.here();
            self.outer_attributes()?;
            let param = self.here();
            match self.kind {
                Kind::Lifetime | Kind::RawLifetime => {
                    self.lifetime()?;
                    self.tree.nodes[param].kind = NodeKind::LifetimeParam;
                    if self.eat(Kind::Colon) {
                        self.lifetimes()?;
                    }
                    self.close(param);
                }
                Kind::Ident if self.word() == Word::Const => {
                    self.bump();
                    self.open(NodeKind::ConstParam, self.at);
                    self.name()?;
                    self.expect(Kind::Colon)?;
                    self.ty()?;
                    if self.eat(Kind::Eq) {
                        self.const_argument()?;
                    }
                    self.close(param);
                }
                _ if self.at_name() => {
                    self.open(NodeKind::TypeParam, self.at);
                    self.bump();
                    if self.eat(Kind::Colon) {
                        self.bounds()?;
                    }
                    if self.eat(Kind::Eq) {
                        self.ty()?;
                    }
                    self.close(param);
                }
                _ if start == param => break,
                _ => return self.fail(),
            }
            self.adopt(start, param);
            if !self.eat(Kind::Comma) {
                break;
            }
        }
        self.expect_sign(Kind::Gt)
    }

    /// `'a + 'b`.
    fn lifetimes(&mut self) -> Parsed {
        while matches!(self.kind, Kind::Lifetime | Kind::RawLifetime) {
            self.lifetime()?;
            if !self.eat_sign(Kind::Plus) {
                break;
            }
        }
        Ok(())
    }

    /// `where 'a: 'b, T: Copy`, if it is there.
    pub(super) fn where_clause(&mut self) -> Parsed {
        if self.word() != Word::Where {
            return Ok(());
        }
        let node = self.open(NodeKind::Where, self.at);
        self.bump();
        if self.starts_generics(0) {
            return self.fail();
        }
        loop {
            let start = self.here();
            let at = self.at;
            self.outer_attributes()?;
            let predicate = self.here();
            let is_lifetime = matches!(self.kind, Kind::Lifetime | Kind::RawLifetime);
            if is_lifetime && !matches!(self.ahead(1).kind, Kind::Plus | Kind::PlusEq) {
                self.lifetime()?;
                self.tree.nodes[predicate].kind = NodeKind::WhereLifetime;
                self.expect(Kind::Colon)?;
                self.lifetimes()?;
            } else if self.starts_type() {
                self.open(NodeKind::WhereType, at);
                self.binder()?;
                let ty = self.here();
                self.ty()?;
                if self.wants_arrow(ty, false) {
                    return self.fail();
                }
                self.tree.nodes[predicate].token = self.at;
                self.expect(Kind::Colon)?;
                self.bounds()?;
            } else if start != predicate {
                return self.fail();
            } else {
                break;
            }
            self.close(predicate);
            if start != predicate {
                self.tree.gates.push((Gate::WhereClauseAttrs, at));
                self.adopt(start, predicate);
            }
            if !self.eat(Kind::Comma) {
                break;
            }
        }
        self.close(node);
        Ok(())
    }

    /// `-> type`, if it is there.
    pub(super) fn output(&mut self, plus: bool) -> Parsed {
        if self.kind == Kind::RArrow {
            let node = self.open(NodeKind::Output, self.at);
            self.bump();
            self.ty_with(plus, false)?;
            self.close(node);
        }
        Ok(())
    }
}

#[inline]
fn starts_arguments(kind: Kind) -> bool {
    matches!(kind, Kind::Lt | Kind::Shl | Kind::OpenParen | Kind::LArrow)
}

/// Whether a token may stand before `:` as the name of a parameter.
pub(super) fn is_any_name(token: Token) -> bool {
    matches!(token.kind, Kind::Ident | Kind::RawIdent | Kind::ForcedKeyword)
}
