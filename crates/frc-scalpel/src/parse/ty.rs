//! Types and bounds. After `rustc_parse/src/parser/ty.rs` at 6f5af70d5 (MIT or Apache-2.0).

use super::item::Place;
use super::path::Style;
use super::{Gate, Parsed, Parser, begins_type};
use crate::lex::Edition;
use crate::macros::bare;
use crate::token::{Fragment, Kind, Token, Word};
use crate::tree::{
    ASYNC, CONST, DYN, GEN, MAYBE, MAYBE_CONST, MUT, NEGATIVE, NodeKind, OF_TRAIT, PAREN, PIN, children,
};

impl Parser<'_> {
    /// A type. `A + B` can be one.
    pub(super) fn ty(&mut self) -> Parsed {
        self.ty_with(true, false)
    }

    /// A type that ends before a `+`.
    pub(super) fn ty_no_plus(&mut self) -> Parsed {
        self.ty_with(false, false)
    }

    /// `variadic` says whether `...` is one.
    pub(super) fn ty_with(&mut self, plus: bool, variadic: bool) -> Parsed {
        self.ty_before_path(plus, variadic)?;
        // `[a]::b` has to be `<[a]>::b`.
        if self.kind == Kind::PathSep && self.recovers { self.fail() } else { Ok(()) }
    }

    /// A type that a path can go on behind, as in `Fn() -> [a]::b`.
    pub(super) fn ty_before_path(&mut self, plus: bool, variadic: bool) -> Parsed {
        self.enter()?;
        let start = self.here();
        let at = self.at;
        let half = self.half();
        match self.kind {
            Kind::Ident | Kind::RawIdent | Kind::PathSep => self.ty_of_words(start, plus)?,
            Kind::Lt | Kind::Shl => self.qualified_path(Style::Type)?,
            Kind::And | Kind::AndAnd => {
                self.eat_sign(Kind::And);
                let node = self.open(NodeKind::RefType, at);
                self.flag(node, half);
                if matches!(self.kind, Kind::Lifetime | Kind::RawLifetime) {
                    self.lifetime()?;
                }
                let how = self.pin_and_mut();
                self.flag(node, how);
                self.ty_no_plus()?;
                self.close(node);
            }
            Kind::OpenParen => self.ty_in_parens(start, plus)?,
            Kind::OpenBracket => {
                self.bump();
                let node = self.open(NodeKind::SliceType, at);
                self.ty()?;
                if self.eat(Kind::Semi) {
                    self.tree.nodes[node].kind = NodeKind::ArrayType;
                    self.expr()?;
                }
                self.expect(Kind::CloseBracket)?;
                self.close(node);
            }
            Kind::Star => {
                self.bump();
                let node = self.open(NodeKind::PtrType, at);
                if self.eat_word(Word::Mut) {
                    self.flag(node, MUT);
                } else {
                    self.expect_word(Word::Const)?;
                }
                self.ty_no_plus()?;
                self.close(node);
            }
            Kind::Bang => {
                self.bump();
                self.leaf(NodeKind::NeverType, at, half);
            }
            Kind::DotDotDot if variadic => {
                self.bump();
                self.leaf(NodeKind::VariadicType, at, 0);
            }
            Kind::Lifetime | Kind::RawLifetime | Kind::Question | Kind::Tilde => self.bare_bounds(plus)?,
            Kind::OpenGroup if self.opens(|fragment| fragment == Fragment::Ty) => self.inside(Self::ty)?,
            Kind::OpenGroup => self.ty_of_words(start, plus)?,
            Kind::ForcedKeyword => self.internal_type()?,
            _ => return self.fail(),
        }
        self.leave();
        Ok(())
    }

    /// `k#name(…)`.
    ///
    /// After `parse_ty_internal_syntax` in `rustc_parse/src/parser/ty.rs` at 6f5af70d5 (MIT or Apache-2.0).
    fn internal_type(&mut self) -> Parsed {
        let name = bare(self.tokens.text(self.at));
        if !matches!(name, "field_of" | "gca" | "pattern_type") {
            return self.unknown();
        }
        self.gate(Gate::InternalSyntax);
        let node = self.open(NodeKind::Internal, self.at);
        self.bump();
        self.expect(Kind::OpenParen)?;
        match name {
            "field_of" => {
                self.ty()?;
                self.expect(Kind::Comma)?;
                let fields = self.here();
                self.names_of_fields()?;
                // At most a variant and a field of it, and `0.1` is both.
                let nodes = &self.tree.nodes[fields..];
                let has_dot = nodes.last().is_some_and(|node| self.tokens.text(node.token).contains('.'));
                if nodes.len() + usize::from(has_dot) > 2 {
                    return self.unknown();
                }
            }
            "gca" => self.expr()?,
            _ => {
                self.ty()?;
                self.pattern_of_type()?;
            }
        }
        self.expect(Kind::CloseParen)?;
        self.close(node);
        Ok(())
    }

    /// `is` and a pattern, which can only be a range, more of them, or `!null`.
    fn pattern_of_type(&mut self) -> Parsed {
        if self.kind != Kind::Ident || self.tokens.text(self.at) != "is" {
            return self.fail();
        }
        self.bump();
        if self.eat(Kind::Bang) {
            if self.kind != Kind::Ident || self.tokens.text(self.at) != "null" {
                return self.fail();
            }
            self.bump();
            return Ok(());
        }
        let pattern = self.here();
        self.pattern()?;
        if self.is_range(pattern) { Ok(()) } else { self.unknown() }
    }

    /// Whether a pattern is made of ranges alone.
    fn is_range(&self, pattern: usize) -> bool {
        let nodes = &self.tree.nodes;
        match nodes[pattern].kind {
            NodeKind::RangePat => true,
            NodeKind::OrPat | NodeKind::ParenPat => children(nodes, pattern).all(|part| self.is_range(part)),
            _ => false,
        }
    }

    /// A type that starts with a name, a keyword or `::`.
    fn ty_of_words(&mut self, start: usize, plus: bool) -> Parsed {
        let at = self.at;
        match self.word() {
            Word::Underscore => {
                self.bump();
                self.leaf(NodeKind::InferType, at, 0);
                return Ok(());
            }
            Word::Fn | Word::Unsafe | Word::Extern | Word::Const | Word::Async | Word::Safe | Word::Gen
                if self.starts_fn() =>
            {
                self.open(NodeKind::FnType, at);
                return self.fn_type(start);
            }
            Word::Unsafe if self.ahead(1).kind == Kind::Lt => {
                self.gate(Gate::UnsafeBinders);
                let node = self.open(NodeKind::UnsafeBinder, at);
                self.bump();
                let binder = self.open(NodeKind::Binder, self.at);
                self.generic_params()?;
                self.close(binder);
                self.ty()?;
                self.close(node);
                return if self.at_plus() { self.fail() } else { Ok(()) };
            }
            Word::For => {
                self.binder()?;
                if self.starts_fn() {
                    self.wrap(start, NodeKind::FnType, at, 0);
                    return self.fn_type(start);
                }
                if self.recovers && self.word() == Word::Dyn && self.starts_dyn() {
                    return self.fail();
                }
                self.path(Style::Type)?;
                self.wrap(start, NodeKind::TraitBound, at, 0);
                return self.bounds_type(start, plus && self.at_plus());
            }
            Word::Impl => {
                self.bump();
                // Behind a type, `is` can be a word: `k#pattern_type(impl 'a is 1..)`.
                if matches!(self.kind, Kind::Lifetime | Kind::RawLifetime) && self.is_name(1) {
                    return self.fail();
                }
                let node = self.open(NodeKind::ImplType, at);
                return self.bounds_of_type(node, plus);
            }
            Word::Dyn if self.starts_dyn() => {
                self.bump();
                let node = self.open(NodeKind::DynType, at);
                self.flag(node, DYN);
                return self.bounds_of_type(node, plus);
            }
            Word::Const | Word::Use => return self.bare_bounds(plus),
            Word::Async if self.edition() >= Edition::E2018 => return self.bare_bounds(plus),
            _ => {}
        }
        self.path(Style::Type)?;
        if self.kind == Kind::Bang {
            self.wrap(start, NodeKind::MacroCall, self.at, 0);
            self.bump();
            self.group()?;
            self.close(start);
        } else if plus && self.at_plus() {
            self.wrap(start, NodeKind::TraitBound, at, 0);
            return self.bounds_type(start, true);
        }
        Ok(())
    }

    /// Whether `dyn` is a keyword here. In the edition of 2015 it can be a name.
    fn starts_dyn(&self) -> bool {
        if self.edition() >= Edition::E2018 {
            return true;
        }
        let next = self.ahead(1);
        matches!(next.kind, Kind::OpenParen | Kind::Question | Kind::Lifetime | Kind::RawLifetime)
            || next.is(Word::For)
            || !matches!(next.kind, Kind::PathSep | Kind::Lt | Kind::Shl) && self.starts_path(1)
    }

    /// The bounds of a type with `impl` or `dyn`. Where no `+` is allowed, there can only be one.
    fn bounds_of_type(&mut self, node: usize, plus: bool) -> Parsed {
        let count = self.bound_list()?;
        if !plus && (count > 1 || self.is_after_plus()) {
            return self.fail();
        }
        self.close(node);
        Ok(())
    }

    /// A trait object without `dyn`, whose first bound is the node at `start`. With `more`, a `+` follows.
    fn bounds_type(&mut self, start: usize, more: bool) -> Parsed {
        let token = self.tree.nodes[start].token;
        self.wrap(start, NodeKind::DynType, token, 0);
        if more {
            self.eat_sign(Kind::Plus);
            self.bound_list()?;
        }
        self.close(start);
        Ok(())
    }

    /// A trait object without `dyn` that does not start with a path.
    fn bare_bounds(&mut self, plus: bool) -> Parsed {
        // A lifetime alone is no type.
        if matches!(self.kind, Kind::Lifetime | Kind::RawLifetime)
            && !matches!(self.ahead(1).kind, Kind::Plus | Kind::PlusEq)
        {
            return self.fail();
        }
        let node = self.open(NodeKind::DynType, self.at);
        self.bound()?;
        if plus && self.eat_sign(Kind::Plus) {
            self.bound_list()?;
        }
        self.close(node);
        Ok(())
    }

    /// `(A, B)`, `(A)`, or `(A) + B`.
    fn ty_in_parens(&mut self, start: usize, plus: bool) -> Parsed {
        let at = self.at;
        self.open(NodeKind::TupleType, at);
        let mut is_after_plus = false;
        let (count, comma) = self.list(Kind::OpenParen, |this| {
            this.ty()?;
            is_after_plus = this.is_after_plus();
            Ok(())
        })?;
        self.close(start);
        if count != 1 || comma {
            return Ok(());
        }
        if plus && self.at_plus() {
            let inside = self.tree.nodes[start + 1];
            match inside.kind {
                NodeKind::Path => {
                    self.tree.nodes[start].kind = NodeKind::TraitBound;
                    self.flag(start, PAREN);
                    return self.bounds_type(start, true);
                }
                // The brackets in `(for<'a> A<'a>) + B` belong to the first bound.
                NodeKind::DynType
                    if !inside.has(DYN)
                        && !is_after_plus
                        && self.kind_of(start + 2) == NodeKind::TraitBound
                        && crate::tree::children(&self.tree.nodes, start + 1).count() == 1 =>
                {
                    self.tree.nodes.remove(start);
                    self.tree.nodes[start].token = at;
                    self.eat_sign(Kind::Plus);
                    self.bound_list()?;
                    self.close(start);
                    return Ok(());
                }
                _ => {}
            }
        }
        self.tree.nodes[start].kind = NodeKind::ParenType;
        Ok(())
    }

    /// `unsafe extern "C" fn(u8) -> u8`, in a node that is there.
    fn fn_type(&mut self, node: usize) -> Parsed {
        let how = self.fn_header(node)?;
        // rustc does not say yet that `gen` is wrong here, and forgets it.
        if how & CONST != 0 || how & (ASYNC | GEN) == ASYNC {
            return self.fail();
        }
        self.tree.nodes[node].flags &= !(ASYNC | GEN);
        self.params(Place::Type)?;
        self.output(false)?;
        self.close(node);
        Ok(())
    }

    /// Whether a type ends with a function pointer without a result, so that rustc takes the `:` or `=>` behind it for a
    /// wrong `->`. It does not everywhere: `is_wrong` says whether it does in the type itself.
    pub(super) fn wants_arrow(&self, mut node: usize, mut is_wrong: bool) -> bool {
        loop {
            let last = crate::tree::children(&self.tree.nodes, node).last();
            let has_output = last.is_some_and(|last| self.kind_of(last) == NodeKind::Output);
            match self.kind_of(node) {
                NodeKind::FnType if !has_output => return is_wrong,
                NodeKind::FnType | NodeKind::Output => {}
                NodeKind::RefType | NodeKind::PtrType | NodeKind::UnsafeBinder => is_wrong = true,
                NodeKind::DynType | NodeKind::ImplType | NodeKind::TraitBound | NodeKind::Path | NodeKind::Segment => {}
                NodeKind::ParenArgs if has_output => is_wrong = false,
                _ => return false,
            }
            match last {
                Some(last) => node = last,
                None => return false,
            }
        }
    }

    /// What can stand after `&`.
    pub(super) fn pin_and_mut(&mut self) -> u16 {
        if self.is_pinned(0) {
            self.gate(Gate::PinErgonomics);
            self.bump();
            let is_mut = self.word() == Word::Mut;
            self.bump();
            return if is_mut { PIN | MUT } else { PIN };
        }
        if self.eat_word(Word::Mut) { MUT } else { 0 }
    }

    /// Bounds with a node around them, also if there are none.
    pub(super) fn bounds(&mut self) -> Parsed {
        let node = self.open(NodeKind::Bounds, self.at);
        self.bound_list()?;
        self.close(node);
        Ok(())
    }

    /// Bounds with `+` between them. Returns how many.
    fn bound_list(&mut self) -> Parsed<u32> {
        let mut count = 0;
        loop {
            if !self.starts_bound() {
                // Behind bounds, rustc takes types and all keywords but `where` for wrong bounds.
                let is_keyword = self.kind == Kind::Ident && self.word() != Word::Where && !self.at_name();
                if self.recovers && (is_keyword || self.starts_type()) {
                    return self.fail();
                }
                break;
            }
            if self.word() == Word::Dyn && self.starts_dyn() {
                return self.fail();
            }
            self.bound()?;
            count += 1;
            if !self.eat_sign(Kind::Plus) {
                break;
            }
        }
        Ok(count)
    }

    fn starts_bound(&self) -> bool {
        match self.kind {
            Kind::Lifetime
            | Kind::RawLifetime
            | Kind::Bang
            | Kind::Question
            | Kind::Tilde
            | Kind::OpenParen
            | Kind::PathSep
            | Kind::Lt
            | Kind::Shl => true,
            Kind::OpenBracket => self.ahead(1).is(Word::Const) && self.ahead(2).kind == Kind::CloseBracket,
            Kind::Ident | Kind::RawIdent => {
                matches!(self.word(), Word::For | Word::Const | Word::Async | Word::Use) || self.at_path()
            }
            Kind::OpenGroup => self.at_path(),
            _ => false,
        }
    }

    /// One bound: a trait, a lifetime or `use<…>`.
    fn bound(&mut self) -> Parsed {
        let start = self.here();
        let at = self.at;
        let is_paren = self.eat(Kind::OpenParen);
        if matches!(self.kind, Kind::Lifetime | Kind::RawLifetime) {
            return if is_paren { self.fail() } else { self.lifetime() };
        }
        if self.word() == Word::Use {
            if is_paren {
                return self.fail();
            }
            self.open(NodeKind::UseBound, at);
            self.bump();
            self.list_of_uses()?;
            self.close(start);
            return Ok(());
        }
        self.open(NodeKind::TraitBound, at);
        let mut flags = if is_paren { PAREN } else { 0 };
        let has_binder = self.binder()?;
        flags |= self.bound_modifiers()?;
        if flags & (MAYBE | NEGATIVE) != 0 && has_binder {
            return self.fail();
        }
        // The binder stands before the modifiers, not behind them.
        if self.word() == Word::For || self.kind == Kind::Lt || self.kind == Kind::Shl {
            return self.fail();
        }
        // A `$x:ty` is no trait, even if it is a path.
        if !self.at_path() {
            return self.fail();
        }
        self.path(Style::Type)?;
        if is_paren {
            self.expect(Kind::CloseParen)?;
        }
        self.flag(start, flags);
        self.close(start);
        Ok(())
    }

    fn bound_modifiers(&mut self) -> Parsed<u16> {
        let mut flags = 0;
        if self.kind == Kind::Tilde {
            self.gate(Gate::ConstTraitImpl);
            self.bump();
            self.expect_word(Word::Const)?;
            flags |= MAYBE_CONST;
        } else if self.kind == Kind::OpenBracket {
            self.gate(Gate::ConstTraitImpl);
            self.bump();
            self.expect_word(Word::Const)?;
            self.expect(Kind::CloseBracket)?;
            flags |= MAYBE_CONST;
        } else if self.word() == Word::Const {
            self.gate(Gate::ConstTraitImpl);
            self.bump();
            flags |= CONST;
        }
        if self.word() == Word::Async && self.edition() >= Edition::E2018 {
            self.gate(Gate::AsyncTraitBounds);
            self.bump();
            flags |= ASYNC;
        }
        let polarity = match self.kind {
            Kind::Question => MAYBE,
            Kind::Bang => {
                self.gate(Gate::NegativeBounds);
                NEGATIVE
            }
            _ => return Ok(flags),
        };
        self.bump();
        if flags != 0 { self.fail() } else { Ok(polarity) }
    }

    /// `<'a, T, Self>` behind `use`.
    fn list_of_uses(&mut self) -> Parsed {
        self.expect_sign(Kind::Lt)?;
        // rustc sees no end of the list in `>>=`, though it sees one in `>>` and `>=`.
        while !matches!(self.kind, Kind::Gt | Kind::Ge | Kind::Shr) {
            if matches!(self.kind, Kind::Lifetime | Kind::RawLifetime) {
                self.lifetime()?;
            } else {
                let node = self.open(NodeKind::Path, self.at);
                self.tree.nodes[node].count = 1;
                if !self.eat_word(Word::SelfUpper) {
                    self.name()?;
                }
            }
            if !self.eat(Kind::Comma) {
                break;
            }
        }
        if self.kind == Kind::ShrEq { self.fail() } else { self.expect_sign(Kind::Gt) }
    }

    /// Whether a type can start with the next token.
    pub(super) fn starts_type(&self) -> bool {
        begins_type(Token { kind: self.kind, ..self.tokens.list[self.at as usize] }, self.edition())
            || matches!(self.word(), Word::Const | Word::Async) && self.starts_fn()
    }

    /// Whether a type can start with a token further on.
    pub(super) fn type_ahead(&self, distance: u32) -> bool {
        begins_type(self.ahead(distance), self.edition_at(self.index(distance)))
    }
}

const _: () = assert!(DYN & (OF_TRAIT | PAREN) == 0);
