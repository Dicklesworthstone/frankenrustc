//! Bodies as text, for tests and for people, in both directions.
//!
//! ```text
//! concrete
//! links "panic_index" "place"
//! signature rust(address, i64) -> i32
//! b0:
//!   v0: address = param 0
//!   v1: i64 = param 1
//!   v2: i64 = const 8
//!   check_index.leaves v1 v2 panic(l0 l1 0) -
//!   v4: address = index v0 v1 4 +0
//!   v5: i32 = load v4 +0 a0 -
//!   return v5
//! ```
//!
//! The operands stand in the order of the table in [`ops`](crate::ops). `-` stands for one that is absent, and `@7` at
//! the end of an instruction for its place in the source. A value is called by the number of its instruction. The parser
//! takes other numbers as well, so a text can be changed by hand. Two slashes begin a comment.
//!
//! Variables stand behind the instruction from which on they are there: `variable "x" is v5`, or in memory
//! `variable "y" +8 is s0 {16}`. The `+8` says that it is only about the bytes of `y` from the eighth on.

use std::collections::HashMap;
use std::fmt::{self, Write};

use crate::body::*;
use crate::ops::{FlagSet, Flags, Op, Word};
use crate::types::{PARTS, Scalar, Type};

/// What a body only knows as a number.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Named {
    Link,
    Type,
    Variable,
}

/// The names behind the numbers in [`Body::links`], [`Body::types`] and [`Body::variables`].
pub trait Names {
    fn name(&self, what: Named, number: u32) -> String;
    /// The number for a name, or nothing if there is no such thing.
    fn number(&mut self, what: Named, name: &str) -> Option<u32>;
}

/// Uses the numbers themselves as names.
pub struct Numbered;

impl Names for Numbered {
    fn name(&self, _: Named, number: u32) -> String {
        number.to_string()
    }

    fn number(&mut self, _: Named, name: &str) -> Option<u32> {
        name.parse().ok()
    }
}

/// Writes a sound body.
pub fn print(body: &Body, names: &dyn Names) -> String {
    let mut text = String::new();
    Printer { body, names, out: &mut text }.body().expect("a string takes everything");
    text
}

struct Printer<'a> {
    body: &'a Body,
    names: &'a dyn Names,
    out: &'a mut String,
}

impl Printer<'_> {
    fn body(&mut self) -> fmt::Result {
        let body = self.body;
        self.out.write_str(match body.state {
            State::Generic => "generic",
            State::Concrete => "concrete",
        })?;
        for (title, what, numbers) in [("types", Named::Type, &body.types), ("links", Named::Link, &body.links)] {
            if !numbers.is_empty() {
                write!(self.out, "\n{title}")?;
                for number in numbers {
                    write!(self.out, " {:?}", self.names.name(what, *number))?;
                }
            }
        }
        if let Some(signature) = body.signature {
            self.out.write_str("\nsignature ")?;
            self.signature(&body.signature(signature))?;
            self.out.write_str(if body.located { " located" } else { "" })?;
        }
        for (n, scope) in body.scopes.iter().enumerate().skip(1) {
            let inside = scope.inside.expect("only the first scope has none");
            write!(self.out, "\nscope a{n} in a{}{}", inside.0, if scope.exclusive { " exclusive" } else { "" })?;
        }
        for (n, SlotData { ty, size, align }) in body.slots.iter().enumerate() {
            write!(self.out, "\nslot s{n} {ty} {size} {align}")?;
        }
        // In the order in which the instructions stand, so that reading the text gives them the same numbers.
        let mut order: Vec<_> = (0..body.blocks.len() as u32).map(Block).collect();
        order.sort_by_key(|block| body.blocks[block.index()].first);
        let mut variables = body.variables.iter().peekable();
        for block in order {
            let cleanup = body.blocks[block.index()].cleanup;
            write!(self.out, "\nb{}{}:", block.0, if cleanup { " cleanup" } else { "" })?;
            for (value, inst) in body.block(block) {
                self.out.write_str("\n  ")?;
                if !inst.ty.is_nothing() {
                    write!(self.out, "v{}: {} = ", value.0, inst.ty)?;
                }
                self.inst(inst)?;
                while let Some(variable) = variables.next_if(|variable| variable.from == value) {
                    self.variable(variable)?;
                }
            }
        }
        self.out.write_char('\n')
    }

    fn variable(&mut self, variable: &Variable) -> fmt::Result {
        write!(self.out, "\n  variable {:?}", self.names.name(Named::Variable, variable.of))?;
        if variable.part != 0 {
            write!(self.out, " +{}", variable.part)?;
        }
        match variable.home {
            Home::Slot(slot) => write!(self.out, " is s{}", slot.0)?,
            Home::Value(value) => write!(self.out, " is v{}", value.0)?,
        }
        let path = self.body.numbers(variable.path);
        if path.is_empty() {
            return Ok(());
        }
        self.out.write_char(' ')?;
        self.numbers(path)
    }

    fn numbers(&mut self, numbers: &[u32]) -> fmt::Result {
        self.out.write_char('{')?;
        for (n, number) in numbers.iter().enumerate() {
            write!(self.out, "{}{number}", if n == 0 { "" } else { " " })?;
        }
        self.out.write_char('}')
    }

    fn inst(&mut self, inst: &Inst) -> fmt::Result {
        let row = inst.op.row();
        self.out.write_str(row.name)?;
        for flag in row.flags.names() {
            if inst.flags.only(flag.mask) == flag.is {
                write!(self.out, ".{}", flag.name)?;
            }
        }
        if let (FlagSet::Memory, Some(align)) = (row.flags, inst.flags.aligned()) {
            write!(self.out, ".align{align}")?;
        }
        for (n, what) in row.words.into_iter().enumerate() {
            if !matches!(what, Word::No | Word::Rest) {
                self.out.write_char(' ')?;
                self.word(inst, n, what)?;
            }
        }
        if inst.at != 0 {
            write!(self.out, " @{}", inst.at)?;
        }
        Ok(())
    }

    fn values(&mut self, values: impl Iterator<Item = Value>) -> fmt::Result {
        self.out.write_char('(')?;
        for (n, value) in values.enumerate() {
            write!(self.out, "{}v{}", if n == 0 { "" } else { " " }, value.0)?;
        }
        self.out.write_char(')')
    }

    fn edge(&mut self, edge: Edge) -> fmt::Result {
        let (block, args) = self.body.edge(edge);
        write!(self.out, "b{}", block.0)?;
        self.values(args)
    }

    fn word(&mut self, inst: &Inst, n: usize, what: Word) -> fmt::Result {
        let (body, word) = (self.body, inst.words[n]);
        match what {
            Word::No | Word::Rest => Ok(()),
            Word::Maybe | Word::Cold | Word::Range if word == NONE => self.out.write_char('-'),
            Word::Value | Word::Maybe => write!(self.out, "v{word}"),
            Word::List => self.values(body.list(List(word))),
            Word::Edge | Word::Cold => self.edge(Edge(word)),
            Word::Cases => {
                self.out.write_char('[')?;
                for (n, (number, edge)) in body.cases(Cases(word)).enumerate() {
                    write!(self.out, "{}{number} ", if n == 0 { "" } else { " " })?;
                    self.edge(edge)?;
                }
                self.out.write_char(']')
            }
            Word::Slot => write!(self.out, "s{word}"),
            Word::Link => write!(self.out, "l{word}"),
            Word::Scope => write!(self.out, "a{word}"),
            Word::Panic => {
                let PanicData { function, place, offset } = body.panic(Panic(word));
                write!(self.out, "panic(l{} ", function.0)?;
                match place {
                    Some(place) => write!(self.out, "l{} {offset})", place.0),
                    None => write!(self.out, "- {offset})"),
                }
            }
            Word::Signature => self.signature(&body.signature(Signature(word))),
            Word::Range => {
                let (first, last) = body.range(Range(word));
                write!(self.out, "{first}..{last}")
            }
            Word::Type => write!(self.out, "{}", Type::from_bits(word)),
            Word::Numbers => self.numbers(body.numbers(List(word))),
            Word::Number => write!(self.out, "{word}"),
            Word::Offset => write!(self.out, "{:+}", word as i32),
            Word::Long => write!(self.out, "{:+}", inst.long(n)),
            Word::Bits => write!(self.out, "{}", inst.bits()),
        }
    }

    fn passed(&mut self, (ty, pass): (Type, Pass)) -> fmt::Result {
        write!(self.out, "{ty}")?;
        match pass {
            Pass::Plain => Ok(()),
            Pass::Zeros => self.out.write_str(" zeros"),
            Pass::Sign => self.out.write_str(" sign"),
            Pass::Stack { size, align } => write!(self.out, " stack {size} {align}"),
            Pass::Result => self.out.write_str(" result"),
            Pass::WithNext => self.out.write_str(" with_next"),
        }
    }

    fn signature(&mut self, signature: &SignatureData) -> fmt::Result {
        self.out.write_str(signature.convention.name())?;
        if let Some(named) = signature.variadic {
            write!(self.out, " variadic {named}")?;
        }
        self.out.write_char('(')?;
        for (n, param) in signature.params.iter().enumerate() {
            self.out.write_str(if n == 0 { "" } else { ", " })?;
            self.passed(*param)?;
        }
        self.out.write_str(") -> ")?;
        self.passed(signature.result)
    }
}

/// Why a text is no body. Lines and columns count from 1.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Error {
    pub line: usize,
    pub column: usize,
    pub what: String,
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}:{}: {}", self.line, self.column, self.what)
    }
}

/// Reads a body. It has the form that the text says, but may still be unsound: [`verify`](crate::verify()) finds that.
pub fn parse(text: &str, names: &mut dyn Names) -> Result<Body, Error> {
    let mut parser = Parser {
        text,
        at: 0,
        begun: 0,
        token: Token::End,
        names,
        builder: Builder::new(State::Generic),
        written: Vec::new(),
        values: HashMap::new(),
        open: Vec::new(),
    };
    parser.next()?;
    parser.body()?;
    Ok(parser.builder.finish())
}

#[derive(Clone, PartialEq, Debug)]
enum Token<'t> {
    Word(&'t str),
    Number(u128),
    Text(String),
    Sign(char),
    /// `..`
    To,
    /// `->`
    Arrow,
    End,
}

/// Where the number of a value has to be put as soon as all are known.
enum Hole {
    Inst(usize, usize),
    Word(usize),
    /// The home of a variable.
    Home(usize),
}

struct Parser<'t, 'n> {
    text: &'t str,
    /// Behind the present token, and where that begins.
    at: usize,
    begun: usize,
    token: Token<'t>,
    names: &'n mut dyn Names,
    builder: Builder,
    /// Which blocks the text has.
    written: Vec<bool>,
    /// What the text calls a value.
    values: HashMap<u32, u32>,
    open: Vec<(Hole, u32, usize)>,
}

type Parsed<T = ()> = Result<T, Error>;

impl<'t> Parser<'t, '_> {
    fn error_at<T>(&self, at: usize, what: impl Into<String>) -> Parsed<T> {
        let before = &self.text[..at];
        let line = before.matches('\n').count() + 1;
        let column = before.chars().rev().take_while(|c| *c != '\n').count() + 1;
        Err(Error { line, column, what: what.into() })
    }

    fn error<T>(&self, what: impl Into<String>) -> Parsed<T> {
        self.error_at(self.begun, what)
    }

    /// Goes on to the next token.
    fn next(&mut self) -> Parsed {
        let mut rest = &self.text[self.at..];
        loop {
            rest = rest.trim_start();
            match rest.strip_prefix("//") {
                Some(comment) => rest = &comment[comment.find('\n').unwrap_or(comment.len())..],
                None => break,
            }
        }
        self.begun = self.text.len() - rest.len();
        let len_while = |fits: fn(char) -> bool| rest.find(|c: char| !fits(c)).unwrap_or(rest.len());
        let (token, len) = match rest.chars().next() {
            None => (Token::End, 0),
            Some('a'..='z' | 'A'..='Z' | '_') => {
                let len = len_while(|c| c.is_ascii_alphanumeric() || c == '_');
                (Token::Word(&rest[..len]), len)
            }
            Some('0'..='9') => {
                let len = len_while(|c| c.is_ascii_digit());
                match rest[..len].parse() {
                    Ok(number) => (Token::Number(number), len),
                    Err(_) => return self.error("the number has more than 128 bits"),
                }
            }
            Some('"') => self.quoted(rest)?,
            Some(_) if rest.starts_with("..") => (Token::To, 2),
            Some(_) if rest.starts_with("->") => (Token::Arrow, 2),
            Some(sign) => (Token::Sign(sign), sign.len_utf8()),
        };
        self.at = self.begun + len;
        self.token = token;
        Ok(())
    }

    /// A text with the escapes that Rust writes.
    fn quoted(&self, rest: &str) -> Parsed<(Token<'t>, usize)> {
        let mut text = String::new();
        let mut chars = rest.char_indices().skip(1);
        while let Some((at, c)) = chars.next() {
            match c {
                '"' => return Ok((Token::Text(text), at + 1)),
                '\\' => match chars.next() {
                    Some((_, 'n')) => text.push('\n'),
                    Some((_, 't')) => text.push('\t'),
                    Some((_, 'r')) => text.push('\r'),
                    Some((_, '0')) => text.push('\0'),
                    Some((_, c @ ('"' | '\'' | '\\'))) => text.push(c),
                    Some((at, 'u')) => {
                        let digits = rest[at + 1..].strip_prefix('{').and_then(|rest| rest.split_once('}'));
                        let code = digits.and_then(|(digits, _)| u32::from_str_radix(digits, 16).ok());
                        let Some(c) = code.and_then(char::from_u32) else { return self.error("a wrong escape") };
                        text.push(c);
                        chars.by_ref().find(|(_, c)| *c == '}');
                    }
                    _ => return self.error("a wrong escape"),
                },
                c => text.push(c),
            }
        }
        self.error("the text has no end")
    }

    fn take(&mut self, sign: char) -> Parsed<bool> {
        let found = self.token == Token::Sign(sign);
        if found {
            self.next()?;
        }
        Ok(found)
    }

    fn sign(&mut self, sign: char) -> Parsed {
        if self.take(sign)? { Ok(()) } else { self.error(format!("expected `{sign}`")) }
    }

    fn take_word(&mut self, word: &str) -> Parsed<bool> {
        let found = self.token == Token::Word(word);
        if found {
            self.next()?;
        }
        Ok(found)
    }

    fn wide(&mut self) -> Parsed<u128> {
        let Token::Number(number) = self.token else { return self.error("expected a number") };
        self.next()?;
        Ok(number)
    }

    fn number<T: TryFrom<u128>>(&mut self) -> Parsed<T> {
        let at = self.begun;
        let number = self.wide()?;
        T::try_from(number).or_else(|_| self.error_at(at, "the number is too large"))
    }

    /// A number with a sign in front.
    fn offset(&mut self) -> Parsed<i64> {
        let at = self.begun;
        let minus = self.take('-')?;
        if !minus {
            self.sign('+')?;
        }
        let number = i128::from(self.number::<u64>()?);
        i64::try_from(if minus { -number } else { number })
            .or_else(|_| self.error_at(at, "the number does not fit into 64 bits"))
    }

    /// The number in a word such as `v12`, if the token is one.
    fn label(&self, letter: char) -> Option<u32> {
        let Token::Word(word) = self.token else { return None };
        let digits = word.strip_prefix(letter)?;
        // `v01` would be another name for `v1`.
        if digits.len() > 1 && digits.starts_with('0') { None } else { digits.parse().ok() }
    }

    fn labelled(&mut self, letter: char, count: usize) -> Parsed<u32> {
        match self.label(letter) {
            Some(number) if (number as usize) < count => {
                self.next()?;
                Ok(number)
            }
            Some(number) => self.error(format!("there is no `{letter}{number}`")),
            None => self.error(format!("expected `{letter}` with a number")),
        }
    }

    fn scalar(&mut self) -> Parsed<Scalar> {
        let Token::Word(word) = self.token else { return self.error("expected a type") };
        let Some(scalar) = Scalar::ALL.into_iter().find(|scalar| scalar.name() == word) else {
            return self.error(format!("there is no type `{word}`"));
        };
        self.next()?;
        Ok(scalar)
    }

    fn ty(&mut self) -> Parsed<Type> {
        if self.take_word("nothing")? {
            return Ok(Type::NOTHING);
        }
        if let Some(n) = self.label('t') {
            if n as usize >= self.builder.body().types.len() {
                return self.error(format!("there is no `t{n}`"));
            }
            self.next()?;
            return Ok(Type::generic(n));
        }
        if let Token::Word(word) = self.token
            && let Some((of, lanes)) = word.split_once('x')
            && let Some(of) = Scalar::ALL.into_iter().find(|scalar| scalar.name() == of)
        {
            let lanes = lanes.parse().ok().filter(|lanes| (1..1 << 16).contains(lanes));
            let Some(lanes) = lanes else { return self.error("a vector has from 1 to 65535 lanes") };
            self.next()?;
            return Ok(Type::vector(of, lanes));
        }
        let mut parts = vec![self.scalar()?];
        while parts.len() < PARTS && self.take('+')? {
            parts.push(self.scalar()?);
        }
        Ok(if parts.len() == 1 { Type::scalar(parts[0]) } else { Type::tuple(&parts) })
    }

    fn passed(&mut self) -> Parsed<(Type, Pass)> {
        let ty = self.ty()?;
        let pass = if self.take_word("zeros")? {
            Pass::Zeros
        } else if self.take_word("sign")? {
            Pass::Sign
        } else if self.take_word("result")? {
            Pass::Result
        } else if self.take_word("with_next")? {
            Pass::WithNext
        } else if self.take_word("stack")? {
            let size = self.number()?;
            let align: u32 = self.number()?;
            if !align.is_power_of_two() {
                return self.error("an alignment is a power of two");
            }
            Pass::Stack { size, align }
        } else {
            Pass::Plain
        };
        Ok((ty, pass))
    }

    fn signature(&mut self) -> Parsed<SignatureData> {
        let Token::Word(word) = self.token else { return self.error("expected a signature") };
        let Some(convention) = Convention::ALL.into_iter().find(|convention| convention.name() == word) else {
            return self.error(format!("there is no convention `{word}`"));
        };
        self.next()?;
        let variadic = if self.take_word("variadic")? { Some(self.number()?) } else { None };
        self.sign('(')?;
        let mut params = Vec::new();
        while !self.take(')')? {
            if !params.is_empty() {
                self.sign(',')?;
            }
            params.push(self.passed()?);
        }
        if self.token != Token::Arrow {
            return self.error("expected `->`");
        }
        self.next()?;
        Ok(SignatureData { convention, variadic, params, result: self.passed()? })
    }

    fn body(&mut self) -> Parsed {
        let state = if self.take_word("generic")? {
            State::Generic
        } else if self.take_word("concrete")? {
            State::Concrete
        } else {
            return self.error("expected `generic` or `concrete`");
        };
        self.builder.body.state = state;
        if self.token == Token::Word("types") {
            self.named(Named::Type)?;
        }
        if self.token == Token::Word("links") {
            self.named(Named::Link)?;
        }
        if self.take_word("signature")? {
            let signature = self.signature()?;
            let located = self.take_word("located")?;
            self.builder.called_as(&signature, located);
        }
        while self.take_word("scope")? {
            let count = self.builder.body.scopes.len();
            self.numbered('a', count)?;
            if !self.take_word("in")? {
                return self.error("expected `in`");
            }
            let inside = Scope(self.labelled('a', count)?);
            let exclusive = self.take_word("exclusive")?;
            self.builder.scope(inside, exclusive);
        }
        while self.take_word("slot")? {
            self.numbered('s', self.builder.body.slots.len())?;
            let ty = self.ty()?;
            let (size, align) = (self.number()?, self.number()?);
            self.builder.slot(SlotData { ty, size, align });
        }
        while self.token != Token::End {
            self.block()?;
        }
        if let Some(n) = self.written.iter().position(|written| !written) {
            return self.error(format!("there is no `b{n}`"));
        }
        for (hole, label, at) in std::mem::take(&mut self.open) {
            let Some(value) = self.values.get(&label) else {
                return self.error_at(at, format!("there is no `v{label}`"));
            };
            match hole {
                Hole::Inst(n, word) => self.builder.body.insts[n].words[word] = *value,
                Hole::Word(n) => self.builder.body.words[n] = *value,
                Hole::Home(n) => self.builder.body.variables[n].home = Home::Value(Value(*value)),
            }
        }
        Ok(())
    }

    fn named(&mut self, what: Named) -> Parsed {
        self.next()?;
        while matches!(self.token, Token::Text(_)) {
            let number = self.name(what)?;
            match what {
                Named::Link => self.builder.body.links.push(number),
                Named::Type => self.builder.body.types.push(number),
                Named::Variable => unreachable!("variables have no list of names"),
            }
        }
        Ok(())
    }

    /// The number of something with a name.
    fn name(&mut self, what: Named) -> Parsed<u32> {
        let Token::Text(name) = &self.token else { return self.error("expected a name in quotes") };
        let Some(number) = self.names.number(what, name) else {
            let name = name.clone();
            return self.error(format!("there is no {name:?}"));
        };
        self.next()?;
        Ok(number)
    }

    fn variable(&mut self) -> Parsed {
        let of = self.name(Named::Variable)?;
        let part = if self.take('+')? { self.number()? } else { 0 };
        if !self.take_word("is")? {
            return self.error("expected `is`");
        }
        let home = if self.label('s').is_some() {
            Home::Slot(Slot(self.labelled('s', self.builder.body.slots.len())?))
        } else {
            self.value(Hole::Home(self.builder.body.variables.len()))?;
            Home::Value(Value(NONE))
        };
        let path = if self.token == Token::Sign('{') { self.numbers()? } else { Vec::new() };
        self.builder.variable(of, part, home, &path);
        Ok(())
    }

    fn numbers(&mut self) -> Parsed<Vec<u32>> {
        self.sign('{')?;
        let mut numbers = Vec::new();
        while !self.take('}')? {
            numbers.push(self.number()?);
        }
        Ok(numbers)
    }

    /// Slots and scopes are numbered in a row.
    fn numbered(&mut self, letter: char, next: usize) -> Parsed {
        if self.label(letter).is_none_or(|number| number as usize != next) {
            return self.error(format!("expected `{letter}{next}`"));
        }
        self.next()
    }

    /// The number of a block that the text names, wherever it stands.
    fn target(&mut self) -> Parsed<Block> {
        let Some(number) = self.label('b') else { return self.error("expected `b` with a number") };
        // No text has more blocks than bytes. So a number beyond that is wrong, and cannot take all memory.
        if number as usize > self.text.len() {
            return self.error(format!("there is no `b{number}`"));
        }
        while self.written.len() <= number as usize {
            self.builder.block(false);
            self.written.push(false);
        }
        self.next()?;
        Ok(Block(number))
    }

    fn block(&mut self) -> Parsed {
        let at = self.begun;
        let block = self.target()?;
        if std::mem::replace(&mut self.written[block.index()], true) {
            return self.error_at(at, format!("`b{}` stands here a second time", block.0));
        }
        self.builder.enter(block);
        self.builder.body.blocks[block.index()].cleanup = self.take_word("cleanup")?;
        self.sign(':')?;
        self.inst()?;
        while self.builder.is_open() {
            if self.take_word("variable")? { self.variable()? } else { self.inst()? }
        }
        Ok(())
    }

    fn inst(&mut self) -> Parsed {
        if self.token == Token::End || self.label('b').is_some() {
            return self.error("the block before has no end");
        }
        let mut ty = Type::NOTHING;
        let index = self.builder.body.insts.len();
        if let Some(label) = self.label('v') {
            if self.values.insert(label, index as u32).is_some() {
                return self.error(format!("there are two `v{label}`"));
            }
            self.next()?;
            self.sign(':')?;
            ty = self.ty()?;
            self.sign('=')?;
        }
        let Token::Word(word) = self.token else { return self.error("expected an operation") };
        let Some(op) = Op::named(word) else { return self.error(format!("there is no operation `{word}`")) };
        self.next()?;
        let row = op.row();
        let mut flags = Flags::NONE;
        while self.take('.')? {
            flags = flags | self.flag(row.flags)?;
        }
        let mut words = [0; 4];
        for (n, what) in row.words.into_iter().enumerate() {
            match what {
                Word::No | Word::Rest => {}
                Word::Long => {
                    let long = self.offset()? as u64;
                    (words[n], words[n + 1]) = (long as u32, (long >> 32) as u32);
                }
                Word::Bits => words = narrow(self.wide()?),
                Word::Value => self.value(Hole::Inst(index, n))?,
                Word::Maybe if self.token != Token::Sign('-') => self.value(Hole::Inst(index, n))?,
                _ => words[n] = self.word(what)?,
            }
        }
        self.builder.at = if self.take('@')? { self.number()? } else { 0 };
        self.builder.push(op, flags, ty, words);
        Ok(())
    }

    fn flag(&mut self, set: FlagSet) -> Parsed<Flags> {
        let Token::Word(word) = self.token else { return self.error("expected a flag") };
        let is_align = |bytes: &u64| bytes.is_power_of_two() && *bytes <= Flags::MOST_ALIGN;
        let align = word.strip_prefix("align").and_then(|bytes| bytes.parse().ok()).filter(is_align);
        let flag = match (set, align) {
            (FlagSet::Memory, Some(align)) => Some(Flags::align(align)),
            _ => set.names().iter().find(|flag| flag.name == word).map(|flag| flag.is),
        };
        let Some(flag) = flag else { return self.error(format!("the operation has no flag `{word}`")) };
        self.next()?;
        Ok(flag)
    }

    fn value(&mut self, hole: Hole) -> Parsed {
        let Some(label) = self.label('v') else { return self.error("expected `v` with a number") };
        self.open.push((hole, label, self.begun));
        self.next()
    }

    /// Values in parentheses, as a list at the end of the words.
    fn values(&mut self) -> Parsed<u32> {
        let at = self.builder.body.words.len();
        self.builder.body.words.push(0);
        self.sign('(')?;
        while !self.take(')')? {
            let hole = Hole::Word(self.builder.body.words.len());
            self.builder.body.words.push(NONE);
            self.value(hole)?;
            self.builder.body.words[at] += 1;
        }
        Ok(at as u32)
    }

    fn edge(&mut self) -> Parsed<Edge> {
        let block = self.target()?;
        self.builder.body.words.push(block.0);
        Ok(Edge(self.values()? - 1))
    }

    fn word(&mut self, what: Word) -> Parsed<u32> {
        if matches!(what, Word::Maybe | Word::Cold | Word::Range) && self.take('-')? {
            return Ok(NONE);
        }
        let body = self.builder.body();
        let (slots, links, scopes) = (body.slots.len(), body.links.len(), body.scopes.len());
        Ok(match what {
            Word::No | Word::Rest | Word::Value | Word::Maybe | Word::Long | Word::Bits => {
                unreachable!("`inst` reads these")
            }
            Word::List => self.values()?,
            Word::Edge | Word::Cold => self.edge()?.0,
            Word::Cases => {
                self.sign('[')?;
                let mut cases = Vec::new();
                while !self.take(']')? {
                    cases.push((self.wide()?, self.edge()?));
                }
                self.builder.cases(&cases).0
            }
            Word::Slot => self.labelled('s', slots)?,
            Word::Link => self.labelled('l', links)?,
            Word::Scope => self.labelled('a', scopes)?,
            Word::Panic => {
                if !self.take_word("panic")? {
                    return self.error("expected `panic`");
                }
                self.sign('(')?;
                let function = Link(self.labelled('l', links)?);
                let place = if self.take('-')? { None } else { Some(Link(self.labelled('l', links)?)) };
                let offset = self.number()?;
                self.sign(')')?;
                self.builder.panic(PanicData { function, place, offset }).0
            }
            Word::Signature => {
                let signature = self.signature()?;
                self.builder.signature(&signature).0
            }
            Word::Range => {
                let first = self.wide()?;
                if self.token != Token::To {
                    return self.error("expected `..`");
                }
                self.next()?;
                let last = self.wide()?;
                self.builder.range(first, last).0
            }
            Word::Type => self.ty()?.bits(),
            Word::Numbers => {
                let numbers = self.numbers()?;
                self.builder.numbers(&numbers).0
            }
            Word::Number => self.number()?,
            Word::Offset => {
                let at = self.begun;
                let offset = self.offset()?;
                match i32::try_from(offset) {
                    Ok(offset) => offset as u32,
                    Err(_) => return self.error_at(at, "the number does not fit into 32 bits"),
                }
            }
        })
    }
}

/// Whether two bodies are the same up to where their lists stand in [`Body::words`].
pub fn same(one: &Body, other: &Body) -> bool {
    let signature = |body: &Body| body.signature.map(|signature| body.signature(signature));
    one.state == other.state
        && (signature(one), one.located) == (signature(other), other.located)
        && one.variables.len() == other.variables.len()
        && one.variables.iter().zip(&other.variables).all(|(a, b)| {
            (a.of, a.part, a.from, a.home) == (b.of, b.part, b.from, b.home)
                && one.numbers(a.path) == other.numbers(b.path)
        })
        && (&one.blocks, &one.slots, &one.scopes) == (&other.blocks, &other.slots, &other.scopes)
        && (&one.links, &one.types) == (&other.links, &other.types)
        && one.insts.len() == other.insts.len()
        && one.insts.iter().zip(&other.insts).all(|(a, b)| {
            (a.op, a.flags, a.ty, a.block, a.at) == (b.op, b.flags, b.ty, b.block, b.at)
                && (0..4).all(|n| same_word(a.op.row().words[n], (one, a.words[n]), (other, b.words[n])))
        })
}

fn same_word(what: Word, (one, a): (&Body, u32), (other, b): (&Body, u32)) -> bool {
    match what {
        Word::Maybe | Word::Cold | Word::Range if a == NONE || b == NONE => a == b,
        Word::List | Word::Numbers => one.numbers(List(a)) == other.numbers(List(b)),
        Word::Edge | Word::Cold => same_edge((one, Edge(a)), (other, Edge(b))),
        Word::Cases => {
            let (mut a, mut b) = (one.cases(Cases(a)), other.cases(Cases(b)));
            loop {
                match (a.next(), b.next()) {
                    (None, None) => break true,
                    (Some((x, a)), Some((y, b))) if x == y && same_edge((one, a), (other, b)) => {}
                    _ => break false,
                }
            }
        }
        Word::Panic => one.panic(Panic(a)) == other.panic(Panic(b)),
        Word::Signature => one.signature(Signature(a)) == other.signature(Signature(b)),
        Word::Range => one.range(Range(a)) == other.range(Range(b)),
        Word::No
        | Word::Rest
        | Word::Value
        | Word::Maybe
        | Word::Slot
        | Word::Link
        | Word::Scope
        | Word::Type
        | Word::Number
        | Word::Offset
        | Word::Long
        | Word::Bits => a == b,
    }
}

fn same_edge((one, a): (&Body, Edge), (other, b): (&Body, Edge)) -> bool {
    let ((to, args), (other_to, other_args)) = (one.edge(a), other.edge(b));
    to == other_to && args.eq(other_args)
}
