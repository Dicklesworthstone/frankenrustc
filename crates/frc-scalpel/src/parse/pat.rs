//! Patterns. After `rustc_parse/src/parser/pat.rs` at 6f5af70d5 (MIT or Apache-2.0).

use super::path::Style;
use super::{Gate, Parsed, Parser};
use crate::macros::bare;
use crate::token::{Fragment, IS_LITERAL, Kind, Word};
use crate::tree::{CLOSED, DOTS, HIGH, LOW, MUT, NodeKind, PIN, REF, REF_MUT, REST, SHORT};

impl Parser<'_> {
    /// A pattern with `|` between alternatives.
    pub(super) fn pattern(&mut self) -> Parsed {
        let start = self.here();
        let at = self.at;
        let has_first = self.eat(Kind::Or);
        self.simple_pattern()?;
        if !has_first && self.kind != Kind::Or {
            return Ok(());
        }
        while self.eat(Kind::Or) {
            self.simple_pattern()?;
        }
        self.wrap(start, NodeKind::OrPat, at, 0);
        Ok(())
    }

    /// The same, and maybe `if` behind it, which is not stable.
    pub(super) fn guarded_pattern(&mut self) -> Parsed {
        let start = self.here();
        let at = self.at;
        self.pattern()?;
        if self.word() == Word::If {
            self.gate(Gate::GuardPatterns);
            self.bump();
            if self.opens(|fragment| fragment == Fragment::Guard) {
                self.guard()?
            } else {
                self.expr()?
            }
            self.wrap(start, NodeKind::GuardPat, at, 0);
        }
        Ok(())
    }

    /// A pattern without `|`, unless that is in brackets.
    pub(super) fn simple_pattern(&mut self) -> Parsed {
        self.enter()?;
        let start = self.here();
        let at = self.at;
        match self.kind {
            Kind::Ident | Kind::RawIdent => self.pattern_of_words(start)?,
            Kind::And | Kind::AndAnd => {
                let node = self.open(NodeKind::RefPat, at);
                let half = self.half();
                self.eat_sign(Kind::And);
                let how = self.pin_and_mut();
                self.flag(node, half | how);
                let inside = self.here();
                self.simple_pattern()?;
                // `&0..=9` could mean two things.
                if self.kind_of(inside) == NodeKind::RangePat && !self.tree.nodes[inside].has(DOTS) {
                    return self.fail();
                }
                self.close(node);
            }
            Kind::OpenParen => {
                let node = self.open(NodeKind::TuplePat, at);
                let (count, comma) = self.list(Kind::OpenParen, Self::guarded_pattern)?;
                if count == 1 && !comma && self.kind_of(node + 1) != NodeKind::RestPat {
                    self.tree.nodes[node].kind = NodeKind::ParenPat;
                }
                self.close(node);
            }
            Kind::OpenBracket => {
                let node = self.open(NodeKind::SlicePat, at);
                self.list(Kind::OpenBracket, Self::guarded_pattern)?;
                self.close(node);
            }
            Kind::DotDot if !self.starts_range_end(1) => {
                self.bump();
                self.leaf(NodeKind::RestPat, at, 0);
            }
            Kind::DotDot | Kind::DotDotEq => {
                let node = self.open(NodeKind::RangePat, at);
                self.flag(node, if self.kind == Kind::DotDotEq { HIGH | CLOSED } else { HIGH });
                self.bump();
                self.range_end()?;
                self.close(node);
            }
            Kind::Bang => {
                self.gate(Gate::NeverPatterns);
                self.bump();
                self.leaf(NodeKind::NeverPat, at, 0);
            }
            Kind::Lt | Kind::Shl | Kind::PathSep => self.pattern_with_path(start)?,
            Kind::Minus => {
                self.literal_with_sign()?;
                self.range_behind(start)?;
            }
            kind if kind.is_literal() => {
                if self.recovers && self.is_name_with_digits() {
                    return self.fail();
                }
                self.literal_with_sign()?;
                self.range_behind(start)?;
            }
            Kind::OpenGroup => self.pasted_pattern(start)?,
            Kind::ForcedKeyword => {
                if bare(self.tokens.text(at)) != "deref" {
                    return self.unknown();
                }
                self.gate(Gate::InternalSyntax);
                let node = self.open(NodeKind::Internal, at);
                self.bump();
                self.expect(Kind::OpenParen)?;
                self.guarded_pattern()?;
                self.expect(Kind::CloseParen)?;
                self.close(node);
            }
            _ => return self.fail(),
        }
        self.leave();
        Ok(())
    }

    /// Whether a number is none because of its suffix, or is too large. rustc takes `1x` for a name that starts wrongly,
    /// although `-1x` is a pattern.
    fn is_name_with_digits(&self) -> bool {
        let token = self.tokens.list[self.at as usize];
        if !matches!(token.kind, Kind::Int | Kind::Float) || token.suffix() == 0 {
            return false;
        }
        let text = self.tokens.text(self.at);
        let (number, suffix) = text.split_at(text.len() - token.suffix());
        let (base, digits) = match number.as_bytes() {
            [b'0', b'x', digits @ ..] => (16, digits),
            [b'0', b'o', digits @ ..] => (8, digits),
            [b'0', b'b', digits @ ..] => (2, digits),
            digits => (10, digits),
        };
        if token.kind == Kind::Float || suffix.starts_with('f') {
            return base != 10 || !matches!(suffix, "f16" | "f32" | "f64" | "f128");
        }
        let is_type = matches!(
            suffix,
            "u8" | "u16" | "u32" | "u64" | "u128" | "usize" | "i8" | "i16" | "i32" | "i64" | "i128" | "isize"
        );
        let mut digits = digits.iter().filter(|&&digit| digit != b'_');
        let value = digits.try_fold(0_u128, |value, &digit| {
            value.checked_mul(base.into())?.checked_add(char::from(digit).to_digit(base)?.into())
        });
        !is_type || value.is_none()
    }

    /// What a macro had `$x` for, and what can follow it.
    fn pasted_pattern(&mut self, start: usize) -> Parsed {
        match self.tokens.list[self.at as usize].fragment() {
            Some(Fragment::Pat) => self.inside(Self::pattern),
            Some(Fragment::PatParam | Fragment::PatInferred) => self.inside(Self::simple_pattern),
            Some(Fragment::Path) => self.pattern_with_path(start),
            _ => {
                self.literal_with_sign()?;
                self.range_behind(start)
            }
        }
    }

    fn pattern_of_words(&mut self, start: usize) -> Parsed {
        let at = self.at;
        match self.word() {
            Word::Underscore => {
                self.bump();
                self.leaf(NodeKind::WildPat, at, 0);
                Ok(())
            }
            Word::True | Word::False => {
                self.literal_with_sign()?;
                self.range_behind(start)
            }
            Word::Mut | Word::Ref => {
                let how = self.binding_mode();
                if how & MUT != 0 && !self.names_itself() {
                    return self.fail();
                }
                self.binding(how)
            }
            _ if self.names_itself() => self.binding(0),
            _ => self.pattern_with_path(start),
        }
    }

    /// `mut`, `ref`, `ref mut` and what else can stand before a name.
    fn binding_mode(&mut self) -> u16 {
        let at = self.at;
        let mut how = if self.eat_word(Word::Mut) { MUT } else { 0 };
        if self.eat_word(Word::Ref) {
            if how != 0 {
                self.tree.gates.push((Gate::MutRef, at));
            }
            let inside = self.pin_and_mut();
            how |= REF | (inside & PIN);
            if inside & MUT != 0 {
                how |= REF_MUT;
            }
        }
        how
    }

    /// Whether the next token is a name, and nothing that follows makes something else of it.
    fn names_itself(&self) -> bool {
        self.at_name()
            && !matches!(
                self.ahead(1).kind,
                Kind::OpenParen
                    | Kind::OpenBrace
                    | Kind::DotDotDot
                    | Kind::DotDotEq
                    | Kind::DotDot
                    | Kind::PathSep
                    | Kind::Bang
            )
    }

    /// `name` or `name @ pattern`.
    fn binding(&mut self, how: u16) -> Parsed {
        let node = self.open(NodeKind::IdentPat, self.at);
        self.flag(node, how);
        self.name()?;
        if self.eat(Kind::At) {
            self.simple_pattern()?;
            self.close(node);
        }
        if self.kind == Kind::OpenParen { self.fail() } else { Ok(()) }
    }

    /// A pattern that starts with a path, which can also be a constant.
    fn pattern_with_path(&mut self, start: usize) -> Parsed {
        let at = self.at;
        if !self.at_path() {
            return self.fail();
        }
        self.any_path(Style::Expr)?;
        let is_qualified = self.kind_of(start) == NodeKind::QPath;
        match self.kind {
            Kind::Bang if !is_qualified => {
                self.wrap(start, NodeKind::MacroCall, self.at, 0);
                self.bump();
                self.group()?;
                self.close(start);
            }
            Kind::OpenBrace => {
                if is_qualified {
                    self.gate(Gate::MoreQualifiedPaths);
                }
                self.wrap(start, NodeKind::StructPat, at, 0);
                self.field_patterns(start)?;
                self.close(start);
            }
            Kind::OpenParen => {
                if is_qualified {
                    self.gate(Gate::MoreQualifiedPaths);
                }
                self.wrap(start, NodeKind::TupleStructPat, at, 0);
                self.list(Kind::OpenParen, Self::guarded_pattern)?;
                self.close(start);
            }
            _ => self.range_behind(start)?,
        }
        Ok(())
    }

    /// `{ a, ref b, c: pattern, .. }`.
    fn field_patterns(&mut self, node: usize) -> Parsed {
        self.expect(Kind::OpenBrace)?;
        loop {
            if self.eat(Kind::CloseBrace) {
                return Ok(());
            }
            if self.eat(Kind::DotDot) {
                self.flag(node, REST);
                return self.expect(Kind::CloseBrace);
            }
            let start = self.here();
            self.outer_attributes()?;
            let field = self.open(NodeKind::FieldPat, self.at);
            if self.ahead(1).kind == Kind::Colon {
                self.field_name()?;
                self.bump();
                self.guarded_pattern()?;
            } else {
                let how = self.binding_mode();
                self.flag(field, how | SHORT);
                self.tree.nodes[field].token = self.at;
                self.name()?;
            }
            self.close(field);
            self.adopt(start, field);
            if !self.eat(Kind::Comma) {
                return self.expect(Kind::CloseBrace);
            }
        }
    }

    /// The name of a field, or its number.
    pub(super) fn field_name(&mut self) -> Parsed<u32> {
        let token = self.tokens.list[self.at as usize];
        if token.kind != Kind::Int {
            return self.name();
        }
        if token.suffix() != 0 {
            return self.fail();
        }
        self.bump();
        Ok(self.at - 1)
    }

    /// `1`, `-1`, `"a"` or `true`.
    pub(super) fn literal_with_sign(&mut self) -> Parsed {
        // rustc takes any expression where a macro had `$x:expr`, and finds out later whether it can be a pattern.
        if self.opens(Fragment::is_expr) {
            return self.inside(Self::expr);
        }
        if self.opens(|fragment| fragment == Fragment::Literal) {
            return self.inside(Self::literal_with_sign);
        }
        if self.kind == Kind::Minus {
            let node = self.open(NodeKind::Neg, self.at);
            self.bump();
            self.literal()?;
            self.close(node);
            return Ok(());
        }
        self.literal()
    }

    /// A literal without a sign, which can come out of a macro.
    pub(super) fn literal(&mut self) -> Parsed {
        if self.kind.is_literal() || matches!(self.word(), Word::True | Word::False) {
            self.leaf(NodeKind::Literal, self.at, 0);
            self.bump();
            return Ok(());
        }
        let token = self.tokens.list[self.at as usize];
        let is_group = token
            .opens(|fragment| fragment == Fragment::Literal || fragment.is_expr() && token.detail & IS_LITERAL != 0);
        if !is_group {
            return self.fail();
        }
        let node = self.here();
        self.literal_with_sign()?;
        if self.kind_of(node) != NodeKind::Literal {
            return self.fail();
        }
        // rustc takes only the literal out of the group, and forgets attributes before it.
        self.tree.nodes.truncate(node + 1);
        self.tree.nodes[node].size = 1;
        Ok(())
    }

    /// Makes a range of the literal or path at `start` if `..` or the like follows.
    fn range_behind(&mut self, start: usize) -> Parsed {
        let flags = match self.kind {
            Kind::DotDot => LOW,
            Kind::DotDotEq => LOW | CLOSED,
            Kind::DotDotDot => LOW | CLOSED | DOTS,
            _ => return Ok(()),
        };
        self.wrap(start, NodeKind::RangePat, self.at, flags);
        self.bump();
        if self.starts_range_end(0) {
            self.flag(start, HIGH);
            self.range_end()?;
            self.close(start);
        } else if flags & CLOSED != 0 {
            return self.fail();
        }
        Ok(())
    }

    fn starts_range_end(&self, distance: u32) -> bool {
        let token = self.ahead(distance);
        token.kind == Kind::Minus
            || token.kind.is_literal()
            || matches!(token.word(), Word::True | Word::False)
            || self.starts_path(distance)
            || token.opens(|fragment| fragment.is_expr() || matches!(fragment, Fragment::Literal | Fragment::Block))
    }

    fn range_end(&mut self) -> Parsed {
        if self.at_path() { self.any_path(Style::Expr) } else { self.literal_with_sign() }
    }
}
