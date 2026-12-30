//! Expressions and statements. After `rustc_parse/src/parser/expr.rs`, `rustc_parse/src/parser/stmt.rs` and
//! `rustc_ast/src/classify.rs` at 6f5af70d5 (MIT or Apache-2.0).

use super::item::Place;
use super::path::Style;
use super::{GENERIC, Gate, LET, NO_STRUCT, Parsed, Parser, Rules, STATEMENT};
use crate::lex::{Edition, hash_of};
use crate::token::{Kind, Token, Word};
use crate::tree::{
    ASYNC, BASE, CLOSED, CONST, ELSE, GEN, GUARD, HIGH, INIT, LOW, MOVE, MUT, NodeKind, POSTFIX, RAW, REST, SECOND,
    SEMI, SHORT, STATIC, SUPER, TRY, TURBOFISH, TYPED, UNSAFE, USE, parts,
};

// How strongly operators bind. What is between two of them belongs to the stronger one.
const ASSIGN: u8 = 1;
const RANGE: u8 = 2;
const AND: u8 = 4;
const COMPARE: u8 = 5;
const CAST: u8 = 12;

const YEET: u32 = hash_of("yeet");
const BIKESHED: u32 = hash_of("bikeshed");

enum Operator {
    Binary,
    Assign,
    AssignOp,
    Cast,
    Range(bool),
}

impl Parser<'_> {
    /// Does something under other rules.
    #[inline]
    pub(super) fn with_rules<T>(&mut self, rules: Rules, part: impl FnOnce(&mut Self) -> Parsed<T>) -> Parsed<T> {
        let before = std::mem::replace(&mut self.rules, rules);
        let result = part(self);
        self.rules = before;
        result
    }

    /// An expression that brackets or the like keep apart from what is around it.
    pub(super) fn expr(&mut self) -> Parsed {
        self.with_rules(0, |this| this.expr_from(0))
    }

    /// An expression without operators that bind more weakly than `least`.
    pub(super) fn expr_from(&mut self, least: u8) -> Parsed {
        let start = self.here();
        self.outer_attributes()?;
        self.expr_behind(start, least)
    }

    /// The same, if its attributes are there already, from `start` on. The expression will be the node at `start`.
    fn expr_behind(&mut self, start: usize, least: u8) -> Parsed {
        self.enter()?;
        if matches!(self.kind, Kind::DotDot | Kind::DotDotEq) {
            if self.here() != start {
                return self.fail();
            }
            self.range_to()?;
        } else {
            self.prefix(start)?;
            self.operators(start, least)?;
        }
        self.leave();
        Ok(())
    }

    /// `..`, `..b` or `..=b`.
    fn range_to(&mut self) -> Parsed {
        let node = self.open(NodeKind::Range, self.at);
        let is_closed = self.kind == Kind::DotDotEq;
        self.bump();
        self.range_operand(node, 0, is_closed)
    }

    /// What follows `..`, if it is there.
    fn range_operand(&mut self, node: usize, flags: u16, is_closed: bool) -> Parsed {
        let is_there = self.starts_expr() && (self.kind != Kind::OpenBrace || self.rules & NO_STRUCT == 0);
        if is_there {
            self.expr_from(RANGE + 1)?;
        } else if is_closed {
            return self.fail();
        }
        let flags = flags | if is_there { HIGH } else { 0 } | if is_closed { CLOSED } else { 0 };
        self.flag(node, flags);
        self.close(node);
        Ok(())
    }

    /// The operator that comes next, and how strongly it binds.
    #[inline]
    fn operator(&self) -> Option<(u8, Operator)> {
        Some(match self.kind {
            Kind::Star | Kind::Slash | Kind::Percent => (11, Operator::Binary),
            Kind::Plus | Kind::Minus => (10, Operator::Binary),
            Kind::Shl => (9, Operator::Binary),
            Kind::Shr if self.rules & GENERIC == 0 => (9, Operator::Binary),
            Kind::And => (8, Operator::Binary),
            Kind::Caret => (7, Operator::Binary),
            Kind::Or => (6, Operator::Binary),
            Kind::EqEq | Kind::Ne | Kind::Lt | Kind::Le => (COMPARE, Operator::Binary),
            Kind::Gt | Kind::Ge if self.rules & GENERIC == 0 => (COMPARE, Operator::Binary),
            Kind::AndAnd => (AND, Operator::Binary),
            Kind::OrOr => (3, Operator::Binary),
            Kind::DotDot => (RANGE, Operator::Range(false)),
            Kind::DotDotEq => (RANGE, Operator::Range(true)),
            Kind::Eq => (ASSIGN, Operator::Assign),
            Kind::ShrEq if self.rules & GENERIC != 0 => return None,
            Kind::PlusEq
            | Kind::MinusEq
            | Kind::StarEq
            | Kind::SlashEq
            | Kind::PercentEq
            | Kind::CaretEq
            | Kind::AndEq
            | Kind::OrEq
            | Kind::ShlEq
            | Kind::ShrEq => (ASSIGN, Operator::AssignOp),
            Kind::Ident if self.word() == Word::As => (CAST, Operator::Cast),
            _ => return None,
        })
    }

    /// The operators behind the expression at `start`, and what belongs to them.
    fn operators(&mut self, start: usize, least: u8) -> Parsed {
        if self.ends_statement(start) {
            // These can only go on with the statement, and rustc says so even where something around it could take them, as
            // in `!..{} as u8`.
            let is_wrong = match self.operator() {
                Some((_, Operator::Assign | Operator::AssignOp | Operator::Cast)) => true,
                _ => matches!(
                    self.kind,
                    Kind::Caret | Kind::Slash | Kind::Percent | Kind::Shr | Kind::Gt | Kind::Ge | Kind::Le
                ),
            };
            return if is_wrong { self.fail() } else { Ok(()) };
        }
        while let Some((strength, operator)) = self.operator() {
            if strength < least {
                break;
            }
            let at = self.at;
            let half = self.half();
            match operator {
                Operator::Binary => {
                    // `a < b < c` is not an expression.
                    let is_compared = strength == COMPARE && self.kind_of(start) == NodeKind::Binary;
                    if is_compared && self.is_comparison(start) {
                        return self.fail();
                    }
                    self.wrap(start, NodeKind::Binary, at, half);
                    self.bump();
                    // `a--` is not an expression either. That goes for these words behind it too, though they are ones.
                    let is_twice = self.kind == Kind::Minus && self.tokens.list[at as usize].kind == Kind::Minus;
                    let is_odd = is_twice && matches!(self.ahead(1).word(), Word::Become | Word::Underscore);
                    if is_odd && self.tokens.touches_next(at) {
                        return self.fail();
                    }
                    self.with_rules(self.rules & !STATEMENT, |this| this.expr_from(strength + 1))?;
                }
                Operator::Assign | Operator::AssignOp => {
                    let is_plain = matches!(operator, Operator::Assign);
                    self.wrap(start, if is_plain { NodeKind::Assign } else { NodeKind::AssignOp }, at, half);
                    self.bump();
                    self.with_rules(self.rules & NO_STRUCT, |this| this.expr_from(ASSIGN))?;
                }
                Operator::Cast => {
                    self.wrap(start, NodeKind::Cast, at, 0);
                    self.bump();
                    let ty = self.here();
                    self.ty_no_plus()?;
                    if self.kind == Kind::FatArrow && self.wants_arrow(ty, true) {
                        return self.fail();
                    }
                    if matches!(self.kind, Kind::Question | Kind::Dot | Kind::OpenParen | Kind::OpenBracket) {
                        return self.fail();
                    }
                }
                Operator::Range(is_closed) => {
                    self.wrap(start, NodeKind::Range, at, 0);
                    self.bump();
                    return self.range_operand(start, LOW, is_closed);
                }
            }
            self.close(start);
        }
        Ok(())
    }

    fn is_comparison(&self, node: usize) -> bool {
        let node = self.tree.nodes[node];
        // The second half of a token is one only if the first one was `<` or `>`.
        node.has(SECOND)
            || matches!(
                self.tokens.list[node.token as usize].kind,
                Kind::EqEq | Kind::Ne | Kind::Lt | Kind::Le | Kind::Gt | Kind::Ge
            )
    }

    /// Whether the expression at `start` needs no `;`, and nothing but `.` or `?` can continue it as a statement.
    fn ends_statement(&self, start: usize) -> bool {
        self.rules & STATEMENT != 0 && self.is_complete(start)
    }

    fn is_complete(&self, node: usize) -> bool {
        match self.kind_of(node) {
            NodeKind::If | NodeKind::Match | NodeKind::While | NodeKind::Loop | NodeKind::For => true,
            NodeKind::Block => !self.tree.nodes[node].has(ASYNC | GEN),
            _ => false,
        }
    }

    /// Signs and what they belong to. The attributes from `start` on belong to it too.
    fn prefix(&mut self, start: usize) -> Parsed {
        let node = self.here();
        let kind = match self.kind {
            Kind::Bang => NodeKind::Not,
            Kind::Minus => NodeKind::Neg,
            Kind::Star => NodeKind::Deref,
            Kind::And | Kind::AndAnd => NodeKind::AddrOf,
            _ => {
                self.bottom()?;
                self.suffixes(node)?;
                self.adopt(start, node);
                return Ok(());
            }
        };
        self.open(kind, self.at);
        let half = self.half();
        self.flag(node, half);
        if kind == NodeKind::AddrOf {
            self.eat_sign(Kind::And);
            if matches!(self.kind, Kind::Lifetime | Kind::RawLifetime) && self.ahead(1).kind != Kind::Colon {
                return self.fail();
            }
            let how = if self.word() == Word::Raw && matches!(self.ahead(1).word(), Word::Const | Word::Mut) {
                self.bump();
                let is_mut = self.word() == Word::Mut;
                self.bump();
                if is_mut { RAW | MUT } else { RAW }
            } else {
                self.pin_and_mut()
            };
            self.flag(node, how);
        } else {
            self.bump();
        }
        self.enter()?;
        let operand = self.here();
        self.outer_attributes()?;
        if matches!(self.kind, Kind::DotDot | Kind::DotDotEq) {
            if self.here() != operand {
                return self.fail();
            }
            self.range_to()?;
        } else {
            self.prefix(operand)?;
        }
        self.leave();
        self.close(node);
        self.adopt(start, node);
        Ok(())
    }

    /// Calls, fields and the like behind the expression at `start`.
    fn suffixes(&mut self, start: usize) -> Parsed {
        loop {
            let at = self.at;
            match self.kind {
                Kind::Dot => {
                    self.bump();
                    self.dot_suffix(start)?;
                }
                Kind::Question => {
                    self.bump();
                    self.wrap(start, NodeKind::Try, at, 0);
                }
                Kind::OpenParen if !self.ends_statement(start) => {
                    self.wrap(start, NodeKind::Call, at, 0);
                    self.call_arguments()?;
                    self.close(start);
                }
                Kind::OpenBracket if !self.ends_statement(start) => {
                    self.wrap(start, NodeKind::Index, at, 0);
                    self.bump();
                    self.expr()?;
                    self.expect(Kind::CloseBracket)?;
                    self.close(start);
                }
                _ => return Ok(()),
            }
        }
    }

    fn call_arguments(&mut self) -> Parsed {
        self.with_rules(0, |this| this.list(Kind::OpenParen, |this| this.expr_from(0)))?;
        Ok(())
    }

    /// What follows a `.`.
    fn dot_suffix(&mut self, start: usize) -> Parsed {
        let at = self.at;
        match self.kind {
            Kind::Ident | Kind::RawIdent => {}
            Kind::Int | Kind::Float => return self.numbered_fields(start),
            Kind::ForcedKeyword => return self.unknown(),
            _ => return self.fail(),
        }
        match self.word() {
            Word::Await if self.edition >= Edition::E2018 => {
                self.bump();
                self.wrap(start, NodeKind::Await, at, 0);
                return self.not_called();
            }
            Word::Use => {
                self.gate(Gate::ErgonomicClones);
                self.bump();
                self.wrap(start, NodeKind::UseValue, at, 0);
                return self.not_called();
            }
            // rustc does not find a wrong `let` in what stands before these.
            Word::Match | Word::Yield
                if self.lets != 0 && self.tree.nodes[start..].iter().any(|node| node.kind == NodeKind::Let) =>
            {
                return self.unknown();
            }
            Word::Match => {
                self.gate(Gate::PostfixMatch);
                self.bump();
                self.wrap(start, NodeKind::Match, at, POSTFIX);
                self.arms()?;
                self.close(start);
                return Ok(());
            }
            Word::Yield => {
                self.gate(Gate::YieldExpr);
                self.bump();
                self.wrap(start, NodeKind::Yield, at, POSTFIX);
                return Ok(());
            }
            word if super::is_in_paths(word) => self.bump(),
            _ => _ = self.name()?,
        }
        let has_arguments = self.kind == Kind::PathSep
            && matches!(self.ahead(1).kind, Kind::Lt | Kind::Shl | Kind::OpenParen | Kind::LArrow);
        if self.kind == Kind::OpenParen || has_arguments {
            self.wrap(start, NodeKind::MethodCall, at, 0);
            if has_arguments {
                self.flag(start, TURBOFISH);
                self.bump();
                self.arguments()?;
            }
            self.call_arguments()?;
            self.close(start);
        } else {
            self.wrap(start, NodeKind::FieldAccess, at, 0);
        }
        Ok(())
    }

    /// `x.await()` and `x.use()` are refused by rustc, although they could be calls of what comes out.
    fn not_called(&self) -> Parsed {
        let is_called = self.kind == Kind::OpenParen && self.ahead(1).kind == Kind::CloseParen;
        if is_called { self.fail() } else { Ok(()) }
    }

    /// `0`, or `0.1` and `0.`, which the lexer takes for numbers.
    fn numbered_fields(&mut self, start: usize) -> Parsed {
        let at = self.at;
        let token = self.tokens.list[at as usize];
        if token.suffix() != 0 {
            return self.fail();
        }
        self.bump();
        self.wrap(start, NodeKind::FieldAccess, at, 0);
        if token.kind == Kind::Int {
            return Ok(());
        }
        let text = self.tokens.text(self.text, at);
        if text.contains(['+', '-']) {
            return self.fail();
        }
        match text.split_once('.') {
            Some((_, "")) => self.dot_suffix(start),
            Some(_) => {
                self.wrap(start, NodeKind::FieldAccess, at, SECOND);
                Ok(())
            }
            None => Ok(()),
        }
    }

    /// Whether an expression can start with the next token.
    pub(super) fn starts_expr(&self) -> bool {
        match self.kind {
            Kind::Ident | Kind::RawIdent => {
                self.at_path()
                    || matches!(
                        self.word(),
                        Word::Async
                            | Word::Box
                            | Word::Break
                            | Word::Const
                            | Word::Continue
                            | Word::Do
                            | Word::False
                            | Word::For
                            | Word::Gen
                            | Word::If
                            | Word::Let
                            | Word::Loop
                            | Word::Match
                            | Word::Move
                            | Word::Return
                            | Word::Safe
                            | Word::Static
                            | Word::True
                            | Word::Try
                            | Word::Unsafe
                            | Word::While
                            | Word::Yield
                    )
            }
            Kind::OpenParen
            | Kind::OpenBrace
            | Kind::OpenBracket
            | Kind::Bang
            | Kind::Minus
            | Kind::Star
            | Kind::Or
            | Kind::OrOr
            | Kind::And
            | Kind::AndAnd
            | Kind::DotDot
            | Kind::DotDotDot
            | Kind::DotDotEq
            | Kind::Lt
            | Kind::Shl
            | Kind::PathSep
            | Kind::Lifetime
            | Kind::RawLifetime
            | Kind::Pound => true,
            kind => kind.is_literal(),
        }
    }

    /// What needs no operator.
    fn bottom(&mut self) -> Parsed {
        let rules = self.rules;
        self.rules &= !LET;
        let at = self.at;
        match self.kind {
            Kind::Ident | Kind::RawIdent => {
                if self.at_path() {
                    self.path_expr()?;
                } else {
                    self.keyword_expr(rules)?;
                }
            }
            Kind::PathSep | Kind::Lt | Kind::Shl => self.path_expr()?,
            Kind::OpenParen => {
                let node = self.open(NodeKind::Tuple, at);
                let inside = rules & LET;
                let (count, comma) =
                    self.with_rules(inside, |this| this.list(Kind::OpenParen, |this| this.expr_from(0)))?;
                if count == 1 && !comma {
                    self.tree.nodes[node].kind = NodeKind::Paren;
                }
                self.close(node);
            }
            Kind::OpenBrace => self.block_expr()?,
            Kind::OpenBracket => self.array()?,
            Kind::Or | Kind::OrOr => self.closure()?,
            Kind::Lifetime | Kind::RawLifetime => {
                self.label()?;
                self.expect(Kind::Colon)?;
                match self.word() {
                    Word::While => self.while_loop(Some(at))?,
                    Word::For => self.for_loop(Some(at))?,
                    Word::Loop => self.endless_loop(Some(at))?,
                    _ => self.block_with(self.at, 0, Some(at))?,
                }
            }
            Kind::ForcedKeyword => return self.unknown(),
            kind if kind.is_literal() => {
                self.leaf(NodeKind::Literal, at, 0);
                self.bump();
            }
            _ => return self.fail(),
        }
        self.rules = rules;
        Ok(())
    }

    fn keyword_expr(&mut self, rules: Rules) -> Parsed {
        let at = self.at;
        let next = self.ahead(1);
        match self.word() {
            Word::True | Word::False => {
                self.leaf(NodeKind::Literal, at, 0);
                self.bump();
                Ok(())
            }
            Word::If => self.if_expr(),
            Word::Match => {
                let node = self.open(NodeKind::Match, at);
                self.bump();
                self.with_rules(NO_STRUCT, |this| this.expr_from(0))?;
                self.arms()?;
                self.close(node);
                Ok(())
            }
            Word::Move if next.kind == Kind::OpenParen => self.unknown(),
            Word::Move | Word::Use | Word::Static => self.closure(),
            Word::For if self.starts_generics(1) => self.closure(),
            Word::For => self.for_loop(None),
            Word::While => self.while_loop(None),
            Word::Loop => self.endless_loop(None),
            Word::Unsafe => {
                self.bump();
                self.block_with(at, UNSAFE, None)
            }
            Word::Const if next.kind == Kind::OpenBrace => {
                self.bump();
                self.block_with(at, CONST, None)
            }
            Word::Const if starts_closure_behind_const(next) => self.closure(),
            Word::Return => self.jump(NodeKind::Return, 1, true),
            Word::Break => {
                let node = self.open(NodeKind::Break, at);
                self.bump();
                self.optional_label()?;
                if self.starts_expr() && (self.kind != Kind::OpenBrace || self.rules & NO_STRUCT == 0) {
                    self.expr()?;
                }
                self.close(node);
                Ok(())
            }
            Word::Continue => {
                let node = self.open(NodeKind::Continue, at);
                self.bump();
                let has_label = self.optional_label()?;
                self.close(node);
                // rustc takes any word here for a label without its quote.
                if !has_label && matches!(self.kind, Kind::Ident | Kind::RawIdent) { self.fail() } else { Ok(()) }
            }
            Word::Yield => {
                self.gate(Gate::YieldExpr);
                self.jump(NodeKind::Yield, 1, true)
            }
            Word::Do if next.hash() == Some(YEET) => {
                self.gate(Gate::YeetExpr);
                self.jump(NodeKind::Yeet, 2, true)
            }
            Word::Become => {
                self.gate(Gate::ExplicitTailCalls);
                self.jump(NodeKind::Become, 1, false)
            }
            Word::Let => {
                if rules & LET == 0 {
                    return self.fail();
                }
                self.lets += 1;
                let node = self.open(NodeKind::Let, at);
                self.bump();
                self.pattern()?;
                self.expect(Kind::Eq)?;
                self.expr_from(AND + 1)?;
                self.close(node);
                Ok(())
            }
            Word::Underscore => {
                self.leaf(NodeKind::Underscore, at, 0);
                self.bump();
                Ok(())
            }
            Word::Try if self.edition >= Edition::E2018 => {
                if next.kind != Kind::OpenBrace && next.hash() != Some(BIKESHED) {
                    return self.fail();
                }
                self.try_block()
            }
            Word::Async if self.edition >= Edition::E2018 => self.async_block_or_closure(),
            Word::Gen if self.edition >= Edition::E2024 => self.async_block_or_closure(),
            _ => self.fail(),
        }
    }

    /// `return` and the like, which are `words` words long, and what follows them.
    fn jump(&mut self, kind: NodeKind, words: u32, is_optional: bool) -> Parsed {
        let node = self.open(kind, self.at);
        self.go_to(self.at + words);
        if !is_optional || self.starts_expr() {
            self.expr()?;
        }
        self.close(node);
        Ok(())
    }

    /// Goes over a label. No keyword can be one.
    fn label(&mut self) -> Parsed {
        if self.has_keyword_name() || self.tokens.text(self.text, self.at) == "'_" {
            return self.fail();
        }
        self.bump();
        Ok(())
    }

    fn optional_label(&mut self) -> Parsed<bool> {
        let is_there = matches!(self.kind, Kind::Lifetime | Kind::RawLifetime);
        if is_there {
            // `break 'a: loop {}` needs brackets.
            if self.ahead(1).kind == Kind::Colon {
                // It has no label of its own then, but one of the loop.
                return self.fail();
            }
            self.leaf(NodeKind::Label, self.at, 0);
            self.label()?;
        }
        Ok(is_there)
    }

    fn array(&mut self) -> Parsed {
        let node = self.open(NodeKind::Array, self.at);
        self.bump();
        while !self.eat(Kind::CloseBracket) {
            self.expr()?;
            if self.eat(Kind::Comma) {
                continue;
            }
            if self.kind == Kind::Semi && !self.has_two_parts(node) {
                self.tree.nodes[node].kind = NodeKind::Repeat;
                self.bump();
                self.expr()?;
            }
            self.expect(Kind::CloseBracket)?;
            break;
        }
        self.close(node);
        Ok(())
    }

    /// Whether more than one child has been added to a node that is not closed yet.
    fn has_two_parts(&self, node: usize) -> bool {
        node + 1 + self.tree.nodes[node + 1].size as usize != self.here()
    }

    /// A path, or a macro call or struct that starts with one.
    fn path_expr(&mut self) -> Parsed {
        let start = self.here();
        self.any_path(Style::Expr)?;
        match self.kind {
            Kind::Bang => self.macro_call(start),
            Kind::OpenBrace if self.rules & NO_STRUCT == 0 => self.struct_literal(start),
            // rustc tries whether this is a struct, for a better message.
            Kind::OpenBrace
                if matches!(self.ahead(1).kind, Kind::Ident | Kind::RawIdent)
                    && matches!(self.ahead(2).kind, Kind::Comma | Kind::Colon) =>
            {
                self.unknown()
            }
            _ => Ok(()),
        }
    }

    /// `!(…)` behind the path at `start`.
    pub(super) fn macro_call(&mut self, start: usize) -> Parsed {
        if self.kind_of(start) != NodeKind::Path {
            return self.fail();
        }
        self.wrap(start, NodeKind::MacroCall, self.at, 0);
        self.bump();
        self.group()?;
        self.close(start);
        Ok(())
    }

    /// `{ a: 1, b, ..c }` behind the path at `start`.
    fn struct_literal(&mut self, start: usize) -> Parsed {
        if self.kind_of(start) == NodeKind::QPath {
            self.gate(Gate::MoreQualifiedPaths);
        }
        let token = self.tree.nodes[start].token;
        self.wrap(start, NodeKind::StructLiteral, token, 0);
        self.bump();
        loop {
            if self.eat(Kind::CloseBrace) {
                break;
            }
            if self.eat(Kind::DotDot) {
                if self.kind == Kind::CloseBrace {
                    self.flag(start, REST);
                } else {
                    self.flag(start, BASE);
                    self.expr()?;
                }
                self.expect(Kind::CloseBrace)?;
                break;
            }
            let attributes = self.here();
            self.outer_attributes()?;
            let field = self.open(NodeKind::FieldValue, self.at);
            if self.ahead(1).kind == Kind::Colon {
                self.field_name()?;
                self.bump();
                self.expr()?;
            } else {
                self.flag(field, SHORT);
                self.name()?;
            }
            self.close(field);
            self.adopt(attributes, field);
            if !self.eat(Kind::Comma) {
                self.expect(Kind::CloseBrace)?;
                break;
            }
        }
        self.close(start);
        Ok(())
    }

    /// The condition of `if`, `while` or a match arm. `let` can only stand between `&&`.
    fn condition(&mut self, rules: Rules, any_edition: bool) -> Parsed {
        let start = self.here();
        let before = std::mem::take(&mut self.lets);
        self.with_rules(rules | LET, |this| this.expr_from(0))?;
        let lets = std::mem::replace(&mut self.lets, before);
        if lets != 0 {
            let is_alone = self.kind_of(start) == NodeKind::Let;
            if self.lets_in_chain(start) != lets || !is_alone && !any_edition && self.edition < Edition::E2024 {
                return self.fail();
            }
        }
        Ok(())
    }

    /// How many `let` there are between the `&&` of an expression.
    fn lets_in_chain(&self, start: usize) -> u32 {
        let nodes = &self.tree.nodes;
        let mut node = start;
        let mut count = 0;
        while nodes[node].kind == NodeKind::Binary
            && self.tokens.list[nodes[node].token as usize].kind == Kind::AndAnd
            && !nodes[node].has(SECOND)
        {
            let mut both = parts(nodes, node);
            let (Some(left), Some(right)) = (both.next(), both.next()) else { return count };
            count += u32::from(nodes[right].kind == NodeKind::Let);
            node = left;
        }
        count + u32::from(nodes[node].kind == NodeKind::Let)
    }

    fn if_expr(&mut self) -> Parsed {
        let node = self.open(NodeKind::If, self.at);
        self.bump();
        self.condition(NO_STRUCT, false)?;
        self.block()?;
        if self.eat_word(Word::Else) {
            if self.word() == Word::If {
                self.enter()?;
                self.if_expr()?;
                self.leave();
            } else {
                self.block()?;
            }
        } else if self.kind == Kind::OpenBrace && self.rules & STATEMENT == 0 {
            // In `match if a == b { c } { … }`, rustc takes `b { c }` for a struct if it can be one.
            return self.unknown();
        }
        self.close(node);
        Ok(())
    }

    fn while_loop(&mut self, label: Option<u32>) -> Parsed {
        let node = self.open_loop(NodeKind::While, label);
        self.condition(NO_STRUCT, false)?;
        self.block_expr()?;
        self.close(node);
        // As for `if`.
        if self.kind == Kind::OpenBrace && self.rules & STATEMENT == 0 { self.unknown() } else { Ok(()) }
    }

    fn endless_loop(&mut self, label: Option<u32>) -> Parsed {
        let node = self.open_loop(NodeKind::Loop, label);
        self.block_expr()?;
        self.close(node);
        Ok(())
    }

    fn for_loop(&mut self, label: Option<u32>) -> Parsed {
        let node = self.open_loop(NodeKind::For, label);
        if self.edition >= Edition::E2018 && self.word() == Word::Await {
            self.gate(Gate::AsyncForLoop);
            self.bump();
            self.flag(node, ASYNC);
        }
        self.guarded_pattern()?;
        self.expect_word(Word::In)?;
        self.with_rules(NO_STRUCT, |this| this.expr_from(0))?;
        self.block_expr()?;
        self.close(node);
        Ok(())
    }

    fn open_loop(&mut self, kind: NodeKind, label: Option<u32>) -> usize {
        let node = self.open(kind, self.at);
        self.bump();
        if let Some(label) = label {
            self.leaf(NodeKind::Label, label, 0);
        }
        node
    }

    /// The `c` in `a | b | c`, or the pattern itself.
    fn last_alternative(&self, pattern: usize) -> usize {
        let is_or = self.kind_of(pattern) == NodeKind::OrPat;
        if is_or { parts(&self.tree.nodes, pattern).last().unwrap_or(pattern) } else { pattern }
    }

    /// Whether no value may fit a pattern because of a `!` in it, for all that can be said before macros are expanded.
    fn can_be_never(&self, pattern: usize) -> bool {
        let mut can_be = false;
        self.look_for_never(pattern, &mut can_be);
        can_be
    }

    fn look_for_never(&self, pattern: usize, can_be: &mut bool) {
        let nodes = &self.tree.nodes;
        match nodes[pattern].kind {
            NodeKind::NeverPat | NodeKind::MacroCall => *can_be = true,
            // As in rustc, this forgets what was found before it.
            NodeKind::OrPat => *can_be = parts(nodes, pattern).all(|one| self.can_be_never(one)),
            NodeKind::GuardPat => self.look_for_never(pattern + 1, can_be),
            NodeKind::IdentPat
            | NodeKind::RefPat
            | NodeKind::ParenPat
            | NodeKind::TuplePat
            | NodeKind::SlicePat
            | NodeKind::StructPat
            | NodeKind::FieldPat
            | NodeKind::TupleStructPat => parts(nodes, pattern).for_each(|part| self.look_for_never(part, can_be)),
            _ => {}
        }
    }

    /// `{ pattern if guard => value, … }`.
    fn arms(&mut self) -> Parsed {
        self.expect(Kind::OpenBrace)?;
        self.inner_attributes()?;
        while !self.eat(Kind::CloseBrace) {
            let start = self.here();
            self.outer_attributes()?;
            let arm = self.open(NodeKind::Arm, self.at);
            self.pattern()?;
            // In `1, 2 => {}`, the brackets are missing.
            if self.kind == Kind::Comma && !self.can_be_never(self.last_alternative(arm + 1)) {
                return self.fail();
            }
            if self.eat_word(Word::If) {
                self.flag(arm, GUARD);
                self.condition(0, true)?;
            }
            if self.eat(Kind::FatArrow) {
                let body = self.here();
                self.with_rules(STATEMENT, |this| this.expr_from(0))?;
                self.close(arm);
                if !self.eat(Kind::Comma) && !self.is_complete(body) && self.kind != Kind::CloseBrace {
                    return self.fail();
                }
            } else {
                self.gate(Gate::NeverPatterns);
                self.close(arm);
                if !self.eat(Kind::Comma) && self.kind != Kind::CloseBrace {
                    return self.fail();
                }
            }
            self.adopt(start, arm);
        }
        Ok(())
    }

    fn closure(&mut self) -> Parsed {
        let node = self.open(NodeKind::Closure, self.at);
        // In `|a||b| c`, the second closure starts with half a token.
        let half = self.half();
        self.flag(node, half);
        if self.word() == Word::For {
            self.gate(Gate::ClosureLifetimeBinder);
            self.binder()?;
        }
        if self.word() == Word::Const {
            self.gate(Gate::ConstClosures);
            self.bump();
            self.flag(node, CONST);
        }
        if self.word() == Word::Static {
            self.gate(Gate::Coroutines);
            self.bump();
            self.flag(node, STATIC);
        }
        let how = self.coroutine_words() | self.captures()?;
        self.flag(node, how);
        if !self.eat(Kind::OrOr) {
            self.expect(Kind::Or)?;
            loop {
                if matches!(self.kind, Kind::Or | Kind::OrOr) {
                    break;
                }
                let start = self.here();
                self.outer_attributes()?;
                let param = self.open(NodeKind::Param, self.at);
                self.flag(param, crate::tree::NAMED);
                self.simple_pattern()?;
                if self.eat(Kind::Colon) {
                    self.flag(param, TYPED);
                    self.ty()?;
                }
                self.close(param);
                self.adopt(start, param);
                if !self.eat(Kind::Comma) {
                    break;
                }
            }
            self.expect_sign(Kind::Or)?;
        }
        if self.kind == Kind::RArrow {
            self.output(true)?;
            self.block_expr()?;
        } else {
            self.with_rules(self.rules & !(STATEMENT | LET), |this| this.expr_from(0))?;
        }
        self.close(node);
        Ok(())
    }

    /// `async`, `gen` or both, if they are keywords.
    pub(super) fn coroutine_words(&mut self) -> u16 {
        let mut how = 0;
        if self.edition >= Edition::E2018 && self.eat_word(Word::Async) {
            how |= ASYNC;
        }
        if self.edition >= Edition::E2024 && self.word() == Word::Gen {
            self.gate(Gate::GenBlocks);
            self.bump();
            how |= GEN;
        }
        how
    }

    fn captures(&mut self) -> Parsed<u16> {
        let how = match self.word() {
            Word::Move => MOVE,
            Word::Use => {
                self.gate(Gate::ErgonomicClones);
                USE
            }
            _ => return Ok(0),
        };
        self.bump();
        if self.word() == Word::Async { self.fail() } else { Ok(how) }
    }

    /// `async { … }`, `gen move { … }` or a closure.
    fn async_block_or_closure(&mut self) -> Parsed {
        let at = self.at;
        let words = 1 + u32::from(self.word() == Word::Async && self.is_gen(self.ahead(1)));
        let has_captures = matches!(self.ahead(words).word(), Word::Move | Word::Use);
        if self.ahead(words + u32::from(has_captures)).kind != Kind::OpenBrace {
            return if self.word() == Word::Async { self.closure() } else { self.fail() };
        }
        let how = self.coroutine_words() | self.captures()?;
        self.block_with(at, how, None)
    }

    fn is_gen(&self, token: Token) -> bool {
        self.edition >= Edition::E2024 && token.is(Word::Gen)
    }

    /// `try { … }` or `try bikeshed type { … }`.
    fn try_block(&mut self) -> Parsed {
        let node = self.open(NodeKind::Block, self.at);
        self.flag(node, TRY);
        if self.ahead(1).kind == Kind::OpenBrace {
            self.gate(Gate::TryBlocks);
            self.bump();
        } else {
            self.gate(Gate::TryBlocksHeterogeneous);
            self.bump();
            self.bump();
            self.flag(node, TYPED);
            self.ty()?;
        }
        self.block_inside(true)?;
        self.close(node);
        Ok(())
    }

    // Blocks and statements.

    /// `{ … }` that can start with inner attributes.
    pub(super) fn block_expr(&mut self) -> Parsed {
        self.block_with(self.at, 0, None)
    }

    /// The same, with words or a label before it.
    fn block_with(&mut self, token: u32, flags: u16, label: Option<u32>) -> Parsed {
        let node = self.open(NodeKind::Block, token);
        self.flag(node, flags);
        if let Some(label) = label {
            self.leaf(NodeKind::Label, label, 0);
        }
        self.block_inside(true)?;
        self.close(node);
        Ok(())
    }

    /// `{ … }` that cannot start with inner attributes.
    pub(super) fn block(&mut self) -> Parsed {
        let node = self.open(NodeKind::Block, self.at);
        self.block_inside(false)?;
        self.close(node);
        Ok(())
    }

    fn block_inside(&mut self, attributes: bool) -> Parsed {
        self.expect(Kind::OpenBrace)?;
        if attributes {
            self.inner_attributes()?;
        }
        while !self.eat(Kind::CloseBrace) {
            self.statement()?;
        }
        Ok(())
    }

    fn statement(&mut self) -> Parsed {
        let start = self.here();
        self.outer_attributes()?;
        let is_word = matches!(self.kind, Kind::Ident | Kind::RawIdent);
        let mut is_whole = false;
        if is_word && (self.word() == Word::Let || self.word() == Word::Super && self.ahead(1).is(Word::Let)) {
            return self.let_statement(start);
        } else if self.kind == Kind::Semi {
            if self.here() != start {
                return self.fail();
            }
            self.leaf(NodeKind::Empty, self.at, 0);
            self.bump();
            return Ok(());
        } else if (is_word || self.kind == Kind::PathSep) && self.at_path() && !self.is_item_with_free_word() {
            is_whole = self.path_statement(start)?;
        } else if is_word && self.starts_item() {
            return self.item_behind(start, Place::Statement);
        } else {
            if self.kind == Kind::CloseBrace {
                return self.fail();
            }
            self.with_rules(STATEMENT, |this| this.expr_behind(start, 0))?;
        }
        if self.eat(Kind::Semi) {
            self.flag(start, SEMI);
        } else if !is_whole && !self.is_complete(start) && self.kind != Kind::CloseBrace {
            return self.fail();
        }
        Ok(())
    }

    /// A statement that starts with a path, but is no item. Returns whether it is a macro call that needs no `;`.
    fn path_statement(&mut self, start: usize) -> Parsed<bool> {
        let node = self.here();
        self.path(Style::Expr)?;
        let mut rules = STATEMENT;
        let is_macro = self.kind == Kind::Bang;
        match self.kind {
            Kind::Bang => {
                self.macro_call(node)?;
                let has_braces = self.tokens.list[self.at as usize - 1].kind == Kind::CloseBrace;
                if has_braces && !matches!(self.kind, Kind::Dot | Kind::Question) {
                    self.adopt(start, node);
                    return Ok(true);
                }
                rules = self.rules;
            }
            Kind::OpenBrace => self.struct_literal(node)?,
            _ => {}
        }
        self.with_rules(rules, |this| {
            this.suffixes(node)?;
            this.adopt(start, node);
            this.operators(start, 0)
        })?;
        // rustc looks for operators twice here, so that `a!()..b..c;` is a statement.
        if is_macro {
            self.with_rules(STATEMENT, |this| this.operators(start, 0))?;
        }
        Ok(false)
    }

    /// `let pattern: type = value else { … };`.
    fn let_statement(&mut self, start: usize) -> Parsed {
        let node = self.open(NodeKind::LetStatement, self.at);
        if self.word() == Word::Super {
            self.gate(Gate::SuperLet);
            self.bump();
            self.flag(node, SUPER);
        }
        self.bump();
        self.simple_pattern()?;
        if self.eat(Kind::Colon) {
            self.flag(node, TYPED);
            self.ty()?;
        }
        if self.eat(Kind::Eq) {
            self.flag(node, INIT);
            let value = self.here();
            self.expr()?;
            if self.word() == Word::Else {
                let is_after_brace = self.tokens.list[self.at as usize - 1].kind == Kind::CloseBrace;
                if self.is_lazy(value) || is_after_brace && self.ends_with_brace(value)? {
                    return self.fail();
                }
                self.bump();
                self.flag(node, ELSE);
                self.block()?;
            }
        }
        self.close(node);
        self.adopt(start, node);
        self.expect(Kind::Semi)
    }

    /// Whether an expression is `a && b` or `a || b`.
    fn is_lazy(&self, node: usize) -> bool {
        let node = self.tree.nodes[node];
        node.kind == NodeKind::Binary && matches!(self.tokens.list[node.token as usize].kind, Kind::AndAnd | Kind::OrOr)
    }

    /// Whether the `}` before `else` is the end of the expression itself, and not of something in brackets inside of it.
    fn ends_with_brace(&self, value: usize) -> Parsed<bool> {
        let mut node = value;
        loop {
            match self.kind_of(node) {
                NodeKind::AddrOf
                | NodeKind::Assign
                | NodeKind::AssignOp
                | NodeKind::Binary
                | NodeKind::Break
                | NodeKind::Let
                | NodeKind::Range
                | NodeKind::Return
                | NodeKind::Not
                | NodeKind::Neg
                | NodeKind::Deref
                | NodeKind::Yeet
                | NodeKind::Yield
                | NodeKind::Become
                | NodeKind::Closure => match parts(&self.tree.nodes, node).last() {
                    Some(last) => node = last,
                    None => return Ok(false),
                },
                NodeKind::Block
                | NodeKind::For
                | NodeKind::If
                | NodeKind::Loop
                | NodeKind::Match
                | NodeKind::StructLiteral
                | NodeKind::While
                | NodeKind::MacroCall => return Ok(true),
                // Only a macro call in the type can end so.
                NodeKind::Cast => return self.unknown(),
                _ => return Ok(false),
            }
        }
    }
}

pub(super) fn starts_closure_behind_const(next: Token) -> bool {
    matches!(next.kind, Kind::Or | Kind::OrOr) || matches!(next.word(), Word::Move | Word::Use | Word::Static)
}
