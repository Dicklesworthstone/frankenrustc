//! The macros that the compiler expands by itself (`SCL.06`).
//!
//! What such a macro makes is seldom made of tokens here. `concat!`, `env!`, `line!` and the like are a [`Value`], and
//! `format_args!` is its arguments and the parts of its text. A built-in derive says nothing that a name could find, so its
//! `impl` is written when all else is done. A panic and an assertion with a message call another macro, and that call is
//! made as rustc makes it.
//!
//! Some macros want to know what their arguments say before they do anything. If one of these is a call, it is expanded
//! first, on the side: no name can be declared in it.
//!
//! After `rustc_builtin_macros/src/alloc_error_handler.rs`, `rustc_builtin_macros/src/assert.rs`,
//! `rustc_builtin_macros/src/concat.rs`, `rustc_builtin_macros/src/concat_bytes.rs`, `rustc_builtin_macros/src/derive.rs`,
//! `rustc_builtin_macros/src/edition_panic.rs`, `rustc_builtin_macros/src/env.rs` and
//! `rustc_builtin_macros/src/source_util.rs`, and for the names of files after `rustc_span/src/source_map.rs`, at 6f5af70d5
//! (MIT or Apache-2.0).

mod derive;
mod harness;

use std::ops::Range;
use std::path::{Path, PathBuf};

use self::derive::Trait;
pub use self::derive::writes;
pub(super) use self::derive::{Derive, Derives};
pub(super) use self::harness::Test;
use super::{Crate, Does, Known, Left, MADE, Made, Open, Tokens, piece_of};
use crate::hygiene::{Context, Expansion, Transparency};
use crate::lex::{Edition, lex};
use crate::literal::Meaning;
use crate::macros::{bare, mark_of};
use crate::names::{Answer, Def, DefKind, Ident, Name, Space, Use};
use crate::parse::{self, Argument, Assembly, Operand, Slot, Tree, meta};
use crate::piece::{Call, Called, Grown, Hint, Input, Piece, Seen, Spot, Step, Value, Wrong};
use crate::text::Text;
use crate::token::{self, Fragment, Kind, Mark, Spacing, Token, Word};
use crate::tree::{Node, NodeKind, children};
use crate::{format, literal, print};

/// What the compiler does for a macro.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(super) enum Native {
    /// A literal made of others.
    Concat,
    ConcatBytes,
    Env,
    OptionEnv,
    IncludeText,
    IncludeBytes,
    /// A literal that says what the tokens are.
    Stringify,
    /// A literal that says where the call stands.
    Place(Place),
    Cfg,
    CfgSelect,
    /// With whether a new line comes at the end.
    Format {
        ends_line: bool,
    },
    Assert,
    /// Calls a macro of this name in the same crate, with the edition of the caller behind it.
    Panic(&'static str),
    Include,
    /// With whether it stands among items.
    Assembly {
        is_global: bool,
    },
    GlobalAllocator,
    AllocErrorHandler,
    /// `#[derive(…)]`, and one of the traits in it. Without a trait, it is one that is not written here.
    Derive,
    Trait(Option<Trait>),
    /// `#[define_opaque(…)]` only says more about a function.
    DefineOpaque,
    /// Puts the body of a function into another block, or something else in its place for `rustdoc`.
    SkipBody,
    CfgEval,
    CfgAccessible,
    /// `#[test]` or `#[bench]`. The function is only there in a test build.
    Test {
        is_bench: bool,
    },
    TestCase,
    /// Tokens of tokens, as for the functions of other crates.
    Function,
    Unknown(Box<str>),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Place {
    Line,
    Column,
    File,
    Module,
}

impl Native {
    pub(super) fn of(name: &str) -> Native {
        match name {
            "concat" => Native::Concat,
            "env" => Native::Env,
            "option_env" => Native::OptionEnv,
            "include_str" => Native::IncludeText,
            "include_bytes" => Native::IncludeBytes,
            "stringify" => Native::Stringify,
            "line" => Native::Place(Place::Line),
            "column" => Native::Place(Place::Column),
            "file" => Native::Place(Place::File),
            "module_path" => Native::Place(Place::Module),
            "cfg" => Native::Cfg,
            "cfg_select" => Native::CfgSelect,
            "format_args" | "const_format_args" => Native::Format { ends_line: false },
            "format_args_nl" => Native::Format { ends_line: true },
            "assert" => Native::Assert,
            "core_panic" | "std_panic" => Native::Panic("panic"),
            "unreachable" => Native::Panic("unreachable"),
            "include" => Native::Include,
            "asm" | "naked_asm" => Native::Assembly { is_global: false },
            "global_asm" => Native::Assembly { is_global: true },
            "global_allocator" => Native::GlobalAllocator,
            "alloc_error_handler" => Native::AllocErrorHandler,
            "derive" | "derive_const" => Native::Derive,
            "define_opaque" => Native::DefineOpaque,
            "rustdoc_skip_body" => Native::SkipBody,
            "From" | "CoercePointee" | "CoerceShared" | "ConstParamTy" | "Reborrow" => Native::Trait(None),
            "concat_bytes" => Native::ConcatBytes,
            "cfg_eval" => Native::CfgEval,
            "cfg_accessible" => Native::CfgAccessible,
            "test" | "bench" => Native::Test { is_bench: name == "bench" },
            "test_case" => Native::TestCase,
            "quote" | "contracts_requires" | "contracts_ensures" => Native::Function,
            other => Trait::of(other).map_or_else(|| Native::Unknown(other.into()), |of| Native::Trait(Some(of))),
        }
    }
}

/// Where the value of a macro stands that makes an expression.
fn expression(spot: Spot) -> Spot {
    if spot == Spot::Statements { Spot::Expr } else { spot }
}

impl<W: super::Others> Crate<'_, W> {
    /// What the compiler makes of a call, or `None` if it has to wait.
    pub(super) fn compile(
        &mut self,
        native: &Native,
        call: &Call,
        open: &Open,
        force: bool,
    ) -> Result<Option<Piece>, Left> {
        let by = open.expansion;
        let group = match &call.what {
            &Called::Bang { group } => group,
            Called::Attribute { .. } => return self.attribute(native, call, open, force),
            Called::Derive { .. } => {
                let &Native::Trait(what) = native else { return Err(unknown(native)) };
                let with = self.derives.get(&self.parts[open.part as usize].expansion).copied().unwrap_or_default();
                // No name waits for it, so its `impl` is written at the end.
                self.impls.extend(what.map(|what| Derive { open: *open, what, with }));
                return Ok(Some(Piece::default()));
            }
        };
        match native {
            Native::Concat
            | Native::ConcatBytes
            | Native::Env
            | Native::IncludeText
            | Native::IncludeBytes
            | Native::Stringify
            | Native::Place(_)
            | Native::Cfg => {
                if !matches!(call.spot.slot(), Some(Slot::Expr | Slot::Statements | Slot::Pattern)) {
                    return Err(Left::Unknown("a literal in this place".to_owned()));
                }
                let value = self.literal(native, call, group, by, force)?;
                Ok(value.map(Piece::of_value))
            }
            Native::OptionEnv => match self.literal(native, call, group, by, force)? {
                None => Ok(None),
                Some(value) => {
                    let text = match value {
                        Value::Text(text) => format!("$crate::option::Option::Some({text:?})"),
                        _ => "$crate::option::Option::None::<&'static str>".to_owned(),
                    };
                    let tokens = self.write(by, call.input, &text);
                    Ok(Some(self.read(tokens, Slot::Expr, expression(call.spot), call, by)?))
                }
            },
            Native::CfgSelect => {
                let held = self.hold(call.input);
                let tokens = self.input(&held, call.input).tokens;
                let said = meta::select(tokens, self.rules.edition, group, &self.rules.config)?;
                let Some((from, to)) = said.found.filter(|_| !said.is_wrong) else {
                    return Err(Left::Wrong(Wrong::Cfg(group)));
                };
                let on = self.input(&held, call.input);
                let gates: Vec<_> = said.gates.iter().map(|&(gate, token)| (gate, on.context(token))).collect();
                let slot = call.spot.slot().ok_or_else(|| unknown(native))?;
                let first = self.output.tokens.len();
                self.copy(call.input, from..to);
                let end = Mark::new(Context::ROOT, self.rules.edition, Spacing::Alone);
                self.output.tokens.push(Token::EOF, 0, end);
                let mut piece = self.read(first..self.output.tokens.len(), slot, call.spot, call, by)?;
                piece.gates.extend(gates);
                Ok(Some(piece))
            }
            &Native::Format { ends_line } => {
                let (text, arguments) = self.arguments(call, group, true)?;
                let Some((&first, others)) = arguments.split_first() else { return Err(unknown(native)) };
                let mut template = match self.value(text, first.node, call, by, force, 0)? {
                    None => return Ok(None),
                    Some(Value::Text(template)) => template,
                    Some(Value::TextOf(path)) => self.text_of_file(&path)?,
                    Some(Value::Unknown) => return Err(Left::Unknown("a format that is not known".to_owned())),
                    Some(_) => return Err(Left::Unknown("a format that is no text".to_owned())),
                };
                let nodes: Vec<usize> = others.iter().map(|argument| argument.node).collect();
                if ends_line {
                    template.push('\n');
                }
                let mut piece = self.walk_all(text, &nodes, call, by)?;
                let (format, variables) = self.format(text, first.node, others, &template, by)?;
                piece.grown.insert(0, Grown::Format(format));
                piece.grown.extend(variables);
                Ok(Some(piece))
            }
            Native::Assert => self.assert(call, group, by).map(Some),
            Native::Panic(name) => {
                let held = self.hold(call.input);
                let to = self.input(&held, call.input).tokens.partner(group);
                let mut tokens = Written::new(self, by, call.input);
                tokens.call(name, group + 1..to);
                let tokens = tokens.end();
                Ok(Some(self.read(tokens, Slot::Expr, expression(call.spot), call, by)?))
            }
            Native::Include => self.include(call, group, by, force),
            &Native::Assembly { is_global } => self.assembly(call, group, by, force, is_global),
            _ => Err(unknown(native)),
        }
    }

    fn attribute(&mut self, native: &Native, call: &Call, open: &Open, force: bool) -> Result<Option<Piece>, Left> {
        let by = open.expansion;
        let &Called::Attribute { text, token, node, .. } = &call.what else { unreachable!("it is one") };
        match native {
            Native::Derive => {
                let held = self.hold(call.input);
                let kind = self.input(&held, call.input).nodes[node].kind;
                if !matches!(kind, NodeKind::Struct | NodeKind::Enum | NodeKind::Union) {
                    return Err(unknown(native));
                }
                let found = self.paths_in(call, open)?;
                let paths: Vec<_> = found.paths.iter().map(|path| found.list(path).to_vec()).collect();
                let Some(meant) = self.names.resolve_derives(by, &paths, force) else { return Ok(None) };
                if let Some(at) = meant.iter().position(Option::is_none) {
                    return Err(Left::NoMacro(super::shown(self.names.world.words(), &paths[at])));
                }
                self.says_derive(open, &meant);
                let mut piece = self.again(call, by)?;
                for (path, &writers) in paths.iter().zip(&found.writers) {
                    piece.add_derive(path, writers, call);
                }
                Ok(Some(piece))
            }
            Native::CfgEval => self.again(call, by).map(Some),
            Native::DefineOpaque => {
                let held = self.hold(call.input);
                let kind = self.input(&held, call.input).nodes[node].kind;
                let is_right = matches!(kind, NodeKind::Fn | NodeKind::Const | NodeKind::Static);
                if !is_right || call.spot == Spot::ForeignItems {
                    return Err(unknown(native));
                }
                self.paths_in(call, open)?;
                let opaque = self.opaque(call, open, by)?;
                let mut piece = self.again(call, by)?;
                piece.grown.insert(0, opaque);
                Ok(Some(piece))
            }
            Native::SkipBody => {
                let held = self.hold(call.input);
                let is_function = self.input(&held, call.input).nodes[node].kind == NodeKind::Fn;
                let held = self.hold(text);
                let has_nothing = self.input(&held, text).tokens.list[token as usize + 1].kind == Kind::CloseBracket;
                if !is_function || !has_nothing || self.rules.config.has("doc", None) {
                    return Err(unknown(native));
                }
                let number = self.input(&self.hold(call.input), call.input).first_node + node as u32;
                let mut piece = self.again(call, by)?;
                piece.hints.insert(0, (number, Hint::InBlock));
                Ok(Some(piece))
            }
            Native::GlobalAllocator => self.global_allocator(call, by).map(Some),
            Native::AllocErrorHandler => {
                let text = "const _: () = { #[rustc_std_internal_symbol] unsafe fn __rust_alloc_error_handler(size: usize, align: usize) \
                    -> ! { $($crate::alloc::Layout::from_size_align_unchecked(size, align)) } };";
                self.with_item(call, by, NodeKind::Fn, native, text).map(Some)
            }
            Native::TestCase if !self.rules.is_test => {
                let held = self.hold(call.input);
                let is_item = self.input(&held, call.input).nodes[node].kind.is_item();
                let is_right = is_item && matches!(call.spot, Spot::Items | Spot::Statements);
                if is_right { Ok(Some(Piece::default())) } else { Err(unknown(native)) }
            }
            &Native::Test { is_bench } => self.test(call, by, is_bench).map(Some),
            _ => Err(unknown(native)),
        }
    }

    /// Writes down what rustc also wants to know when it makes one of these derives.
    fn says_derive(&mut self, open: &Open, derives: &[Option<Def>]) {
        let around = self.parts[open.part as usize].expansion;
        let mut all = self.derives.get(&around).copied().unwrap_or_default();
        let world = &mut self.names.world;
        let mut is = |def: Def, name: &str| world.builtin(def).is_some_and(|found| world.words().text(found) == name);
        all.is_const = open.found.is_some_and(|attribute| is(attribute, "derive_const"));
        for &def in derives.iter().flatten().filter(|def| matches!(def.kind, DefKind::Macro(_))) {
            all.has_copy |= is(def, "Copy");
            all.has_ord |= is(def, "Ord");
        }
        self.derives.insert(open.expansion, all);
    }

    /// The paths in the brackets of an attribute, as [`Piece::paths`].
    fn paths_in(&mut self, call: &Call, open: &Open) -> Result<Piece, Left> {
        let (text, token, group) = self.group_of(call, open);
        self.walk(text, call, false, |walk, on| {
            if on.tokens.list[group as usize].kind != Kind::OpenParen || !walk.derives(on, group)? {
                return Err(parse::Stop { why: parse::Why::Token, token });
            }
            Ok(())
        })
    }

    /// The text of an attribute, its first token, and the one behind its path.
    fn group_of(&self, call: &Call, open: &Open) -> (u32, u32, u32) {
        let &Called::Attribute { text, token, .. } = &call.what else { unreachable!("it is one") };
        let path = piece_of(&self.parts, open).list(&call.path);
        // A `::` in front is no word of it, and stands before the token.
        let words = path.iter().filter(|word| word.name != Name::ROOT).count() as u32;
        (text, token, token + 2 * words - 1)
    }

    /// The paths in the brackets of `#[define_opaque(…)]`, as a text of their own.
    fn opaque(&mut self, call: &Call, open: &Open, by: Expansion) -> Result<Grown, Left> {
        let (text, _, group) = self.group_of(call, open);
        let held = self.hold(text);
        let (tree, nodes) = meta::paths(self.input(&held, text).tokens, self.rules.edition, group)?.found;
        let tokens = if text & MADE == 0 { Tokens::File(text) } else { self.made(text).tokens.clone() };
        let text = self.add(tokens, tree, by, self.file_of(text))?;
        Ok(Grown::Opaque { text, nodes })
    }

    /// Reads a format, and writes the variables that it names.
    fn format(
        &mut self,
        text: u32,
        format: usize,
        arguments: &[Argument],
        template: &str,
        by: Expansion,
    ) -> Result<(Vec<format::Piece>, Option<Grown>), Left> {
        let parts = format::parts(template).ok_or_else(|| Left::Unknown("a format that says nothing".to_owned()))?;
        let held = self.hold(text);
        let on = self.input(&held, text);
        let names = arguments.iter().map(|argument| Some(bare(on.tokens.text(argument.name?))));
        let found = format::resolve(&parts, &names.collect::<Vec<_>>());
        let (pieces, names) = found.ok_or_else(|| Left::Unknown("a format with other arguments".to_owned()))?;
        if names.is_empty() {
            return Ok((pieces, None));
        }
        if on.nodes[format].kind != NodeKind::Literal || !names.iter().all(|name| name.is_ascii()) {
            // Only a text that stands there itself can name variables.
            return Err(Left::Unknown("a format that names something".to_owned()));
        }
        let (_, _, mark) = self.name_of(&on, on.nodes[format].token);
        let first = self.output.tokens.len();
        for name in &names {
            let start = self.output.add(name);
            self.output.tokens.push(Token::name(name), start, mark);
        }
        self.output.tokens.push(Token::EOF, 0, mark);
        let path = |token| Node { kind: NodeKind::Path, count: 1, flags: 0, token, size: 1 };
        let tree = Tree { nodes: (0..names.len() as u32).map(path).collect(), gates: Vec::new() };
        let file = self.file_of(text);
        let text = self.add(Tokens::Made(first..self.output.tokens.len()), tree, by, file)?;
        Ok((pieces, Some(Grown::Nodes { text, nodes: 0..names.len() })))
    }

    /// Parses the arguments of a call. Returns them with the number of the new text.
    fn arguments(&mut self, call: &Call, group: u32, has_names: bool) -> Result<(u32, Vec<Argument>), Left> {
        let held = self.hold(call.input);
        let tokens = self.input(&held, call.input).tokens;
        let (tree, arguments) = parse::arguments(tokens, self.rules.edition, group, has_names)?;
        Ok((self.add_arguments(call, tree)?, arguments))
    }

    /// Adds a tree over the same tokens as those of a call.
    fn add_arguments(&mut self, call: &Call, tree: Tree) -> Result<u32, Left> {
        for &(gate, token) in tree.gates.iter().filter(|(gate, _)| !gate.is_late()) {
            let held = self.hold(call.input);
            let writer = self.input(&held, call.input).tokens.writer(token);
            self.allow(gate, writer)?;
        }
        let (tokens, by) = if call.input & MADE == 0 {
            (Tokens::File(call.input), Expansion::ROOT)
        } else {
            let Made { tokens, by, .. } = self.made(call.input);
            (tokens.clone(), *by)
        };
        let file = self.file_of(call.input);
        self.add(tokens, tree, by, file)
    }

    fn walk_all(&mut self, text: u32, nodes: &[usize], call: &Call, by: Expansion) -> Result<Piece, Left> {
        let in_attribute = self.names.is_in_attribute(by);
        self.walk(text, call, in_attribute, |walk, on| {
            nodes.iter().try_for_each(|&node| walk.one(on, node, Spot::Expr))
        })
    }

    /// What a macro that makes a literal says. `None` if it has to wait.
    fn literal(
        &mut self,
        native: &Native,
        call: &Call,
        group: u32,
        by: Expansion,
        force: bool,
    ) -> Result<Option<Value>, Left> {
        let held = self.hold(call.input);
        let on = self.input(&held, call.input);
        match native {
            Native::Stringify => {
                let inside = group + 1..on.tokens.partner(group);
                return Ok(Some(Value::Text(print::tokens(on.tokens, self.rules.edition, inside))));
            }
            &Native::Place(place) => {
                let is_empty = on.tokens.partner(group) == group + 1;
                return if is_empty { Ok(Some(self.place(place, by))) } else { Err(unknown(native)) };
            }
            Native::Cfg => {
                let said = meta::cfg(on.tokens, self.rules.edition, group, &self.rules.config)?;
                if said.is_wrong {
                    return Err(Left::Wrong(Wrong::Cfg(group)));
                }
                for &(gate, token) in &said.gates {
                    let writer = self.input(&held, call.input).context(token);
                    self.allow(gate, writer)?;
                }
                return Ok(Some(Value::Bool(said.found)));
            }
            _ => {}
        }
        let (text, arguments) = self.arguments(call, group, false)?;
        if *native == Native::ConcatBytes {
            let bytes = self.bytes(text, &arguments, call, by, force)?;
            return Ok(bytes.map(Value::Bytes));
        }
        let mut values = Vec::new();
        for argument in arguments {
            match self.value(text, argument.node, call, by, force, 0)? {
                None => return Ok(None),
                Some(value) => values.push(value),
            }
        }
        if values.iter().any(|value| matches!(value, Value::Other | Value::Bytes(_) | Value::BytesOf(_))) {
            return Err(Left::Unknown("an argument that is no literal".to_owned()));
        }
        Ok(Some(match (native, &values[..]) {
            (Native::Concat, values) => {
                let mut all = String::new();
                for value in values {
                    match value {
                        Value::Text(text) | Value::Literal(text) => all.push_str(text),
                        Value::TextOf(path) => all.push_str(&self.text_of_file(path)?),
                        Value::Number(number) => all += &number.to_string(),
                        Value::Bool(value) => all += &value.to_string(),
                        Value::Unknown | Value::UnknownNumber | Value::Bytes(_) | Value::BytesOf(_) | Value::Other => {
                            return Ok(Some(Value::Unknown));
                        }
                    }
                }
                Value::Text(all)
            }
            (Native::Env, [Value::Text(name)] | [Value::Text(name), _]) => {
                let Some(text) = self.names.world.variable(name) else {
                    return Err(Left::Unknown(format!("there is no {name} in the environment")));
                };
                Value::Text(text)
            }
            (Native::OptionEnv, [Value::Text(name)]) => {
                self.names.world.variable(name).map_or(Value::Other, Value::Text)
            }
            (Native::IncludeText | Native::IncludeBytes, [Value::Text(name)]) => {
                let path = self.beside(call, name);
                if !self.files.exists(&path) {
                    return Err(Left::Unknown("a file that is not there".to_owned()));
                }
                if matches!(native, Native::IncludeText) { Value::TextOf(path) } else { Value::BytesOf(path) }
            }
            _ => return Err(unknown(native)),
        }))
    }

    /// What `concat_bytes!` makes of its arguments. `None` if it has to wait.
    fn bytes(
        &mut self,
        text: u32,
        arguments: &[Argument],
        call: &Call,
        by: Expansion,
        force: bool,
    ) -> Result<Option<Vec<u8>>, Left> {
        let wrong = || Left::Unknown("an argument that is no byte".to_owned());
        let mut all = Vec::new();
        for argument in arguments {
            let held = self.hold(text);
            let on = self.input(&held, text);
            let kind = on.nodes[argument.node].kind;
            if !matches!(kind, NodeKind::Array | NodeKind::Repeat) {
                match self.value(text, argument.node, call, by, force, 0)? {
                    None => return Ok(None),
                    Some(Value::Bytes(bytes)) => all.extend(bytes),
                    Some(_) => return Err(wrong()),
                }
                continue;
            }
            let literal = |node: usize| {
                let is_literal = on.nodes[node].kind == NodeKind::Literal;
                is_literal.then(|| literal::value(on.tokens, on.nodes[node].token)).flatten()
            };
            let byte = |node| match literal(node) {
                Some(Meaning::Byte(byte)) => Ok(byte),
                Some(Meaning::Int(number, "" | "u8")) => u8::try_from(number).map_err(|_| wrong()),
                _ => Err(wrong()),
            };
            let mut parts = children(on.nodes, argument.node);
            if kind == NodeKind::Array {
                for part in parts {
                    all.push(byte(part)?);
                }
            } else {
                let part = byte(parts.next().ok_or_else(wrong)?)?;
                let count = parts.next().and_then(literal);
                let Some(Meaning::Int(count @ 0..=0xff_ffff, _)) = count else { return Err(wrong()) };
                all.resize(all.len() + count as usize, part);
            }
        }
        Ok(Some(all))
    }

    /// What `line!()` and the like say in this call.
    fn place(&self, place: Place, by: Expansion) -> Value {
        if place == Place::Module {
            return Value::Text(self.modules_of(by).join("::"));
        }
        let Some((file, at)) = self.cause(by) else {
            return if place == Place::File { Value::Unknown } else { Value::UnknownNumber };
        };
        match place {
            Place::Line => Value::Number(file.line_and_column(at).0),
            Place::Column => Value::Number(file.line_and_column(at).1),
            _ => Value::Text(self.shown_path(&file.path)),
        }
    }

    /// The names of the crate and of the modules around a call.
    fn modules_of(&self, by: Expansion) -> Vec<String> {
        let edition = self.rules.edition;
        let around = self.names.modules_around(self.names.start(by).module);
        let names = around.into_iter().map(|def| {
            let (tokens, token) = self.token_of(def.number);
            shown_name(tokens.text(token), mark_of(tokens, token, edition).edition())
        });
        std::iter::once(shown_name(&self.rules.crate_name, edition)).chain(names).collect()
    }

    /// A path of a file as the program says it.
    ///
    /// After `map_prefix` in `rustc_span/src/source_map.rs` at 6f5af70d5 (MIT or Apache-2.0).
    fn shown_path(&self, path: &Path) -> String {
        let found = self.rules.remaps.iter().rev().find_map(|(from, to)| Some((path.strip_prefix(from).ok()?, to)));
        let path = match found {
            // An empty path would leave a `/` at the end.
            Some((rest, to)) if rest.as_os_str().is_empty() => to.clone(),
            Some((rest, to)) => to.join(rest),
            None => path.to_owned(),
        };
        path.to_string_lossy().into_owned()
    }

    fn text_of_file(&self, path: &Path) -> Result<String, Left> {
        self.files.text(path).ok_or_else(|| Left::Unknown("a file that is no text".to_owned()))
    }

    /// A path in the text of a macro. It starts where the outermost call stands.
    fn beside(&self, call: &Call, path: &str) -> PathBuf {
        let file = &self.files.list[self.file_of(call.input) as usize].path;
        file.parent().unwrap_or(Path::new("")).join(path)
    }

    /// Expands an argument of `by` on the side, as far as it says what it is. `None` if that has to wait.
    fn value(
        &mut self,
        text: u32,
        node: usize,
        site: &Call,
        by: Expansion,
        force: bool,
        depth: u32,
    ) -> Result<Option<Value>, Left> {
        let held = self.hold(text);
        let on = self.input(&held, text);
        match on.nodes[node].kind {
            NodeKind::Literal => {
                return Ok(Some(match literal::value(on.tokens, on.nodes[node].token) {
                    Some(Meaning::Text(text)) => Value::Text(text.into_owned()),
                    Some(Meaning::Bytes(bytes)) => Value::Bytes(bytes.into_owned()),
                    Some(Meaning::Byte(byte)) => Value::Bytes(vec![byte]),
                    value => value.and_then(literal::shown).map_or(Value::Other, Value::Literal),
                }));
            }
            NodeKind::MacroCall => {}
            NodeKind::Neg if on.nodes[node + 1].kind == NodeKind::Literal => {
                let token = on.nodes[node + 1].token;
                let is_number = matches!(on.tokens.list[token as usize].kind, Kind::Int | Kind::Float);
                let number = literal::value(on.tokens, token).filter(|_| is_number).and_then(literal::shown);
                return Ok(Some(number.map_or(Value::Other, |number| Value::Literal(format!("-{number}")))));
            }
            _ => return Ok(Some(Value::Other)),
        }
        if depth >= self.deepest {
            return Err(Left::TooDeep);
        }
        let piece = self.walk(text, site, false, |walk, on| walk.one(on, node, Spot::Expr))?;
        let [call @ Call { what: Called::Bang { group }, .. }] = &piece.calls[..] else {
            return Err(Left::Unknown("an argument with attributes".to_owned()));
        };
        let path = piece.list(&call.path);
        if !force && self.names.is_there(by, path, &[Space::Macros]).is_none() {
            return Ok(None);
        }
        // From here on, nothing more can come that would change it.
        let inner = self.names.contexts.add_open();
        let Answer::Found(def) = self.names.resolve_macro(inner, by, path, Use::Call, &[], true) else {
            return Err(Left::NoMacro(super::shown(self.names.world.words(), path)));
        };
        let known = self.known(def)?;
        let is_include = matches!(path, [Ident { name: Name::INCLUDE, .. }]);
        let site = self.site_of(call, def)?;
        let parent = self.names.contexts.origin(by).parent;
        self.begin(inner, def, &known, Use::Call, parent, site);
        if is_include {
            self.includes.insert(inner);
        }
        match &known {
            Known { does: Does::Rules(rules), .. } => {
                let tokens = self.apply(rules, inner, call)?;
                let made = self.parse(tokens, Slot::Expr, call, inner)?;
                self.value(made, 0, call, by, true, depth + 1)
            }
            Known { does: Does::Compiler(native), .. } => match native {
                Native::Concat
                | Native::ConcatBytes
                | Native::Env
                | Native::IncludeText
                | Native::IncludeBytes
                | Native::Stringify
                | Native::Place(_)
                | Native::Cfg => self.literal(native, call, *group, inner, true),
                // It is an `Option`.
                Native::OptionEnv => self.literal(native, call, *group, inner, true).map(|_| Some(Value::Other)),
                native => Err(unknown(native)),
            },
            _ => Err(Left::Unknown("a function in an argument".to_owned())),
        }
    }

    /// `asm!(text, …)`.
    fn assembly(
        &mut self,
        call: &Call,
        group: u32,
        by: Expansion,
        force: bool,
        is_global: bool,
    ) -> Result<Option<Piece>, Left> {
        if is_global && call.spot != Spot::Items {
            return Err(unknown(&Native::Assembly { is_global }));
        }
        let held = self.hold(call.input);
        let tokens = self.input(&held, call.input).tokens;
        let Assembly { tree, arguments } = parse::assembly(tokens, self.rules.edition, group, is_global)?;
        let text = self.add_arguments(call, tree)?;
        let (mut texts, mut operands) = (Vec::new(), Vec::new());
        let conditions = self.walk(text, call, false, |walk, on| {
            for argument in &arguments {
                if walk.conditions(on, argument.attributes.clone())? {
                    match argument.what {
                        Operand::Text => texts.extend_from_slice(&argument.nodes),
                        what => operands.extend(argument.nodes.iter().map(|&node| (node, what))),
                    }
                }
            }
            Ok(())
        })?;
        for &node in &texts {
            match self.value(text, node, call, by, force, 0)? {
                None => return Ok(None),
                Some(Value::Text(_) | Value::TextOf(_) | Value::Unknown) => {}
                Some(_) => return Err(Left::Unknown("assembly that is no text".to_owned())),
            }
        }
        if texts.is_empty() || !conditions.wrong.is_empty() {
            return Err(unknown(&Native::Assembly { is_global }));
        }
        let nodes: Vec<usize> = operands.iter().map(|&(node, _)| node).collect();
        let mut piece = self.walk_all(text, &nodes, call, by)?;
        for (grown, (node, what)) in piece.grown.iter_mut().zip(operands) {
            match what {
                Operand::Text | Operand::Value => {}
                Operand::Constant => *grown = Grown::Constant { text, node },
                Operand::Symbol => *grown = Grown::Symbol { text, node },
            }
        }
        piece.gates.extend(conditions.gates);
        if is_global {
            // It is an item without a name.
            piece.steps.insert(0, Step::Visibility(Seen::Inherited));
        } else {
            piece.grown.insert(0, Grown::Assembly);
        }
        Ok(Some(piece))
    }

    /// `#[global_allocator] static A: T = …;`, and behind it the functions that the library calls.
    ///
    /// After `rustc_builtin_macros/src/global_allocator.rs` at 6f5af70d5 (MIT or Apache-2.0).
    fn global_allocator(&mut self, call: &Call, by: Expansion) -> Result<Piece, Left> {
        const METHODS: [(&str, &str, &str, &str); 4] = [
            ("alloc", "rustc_allocator", "size: usize, align: $crate::mem::Alignment", "*mut u8"),
            ("dealloc", "rustc_deallocator", "ptr: *mut u8, size: usize, align: $crate::mem::Alignment", "()"),
            (
                "realloc",
                "rustc_reallocator",
                "ptr: *mut u8, size: usize, align: $crate::mem::Alignment, new_size: usize",
                "*mut u8",
            ),
            ("alloc_zeroed", "rustc_allocator_zeroed", "size: usize, align: $crate::mem::Alignment", "*mut u8"),
        ];
        const LAYOUT: &str = "$crate::alloc::Layout::from_size_alignment_unchecked(size, align)";
        const CHILD: &str = "$crate::intrinsics::abstract_allocator_child_";
        let mut text = "const _: () = {".to_owned();
        for (name, attribute, parameters, result) in METHODS {
            let call = |arguments: &str| format!("$crate::alloc::GlobalAlloc::{name}(&${arguments})");
            let value = match name {
                "alloc" | "alloc_zeroed" => {
                    let is_zeroed = name != "alloc";
                    format!("{CHILD}alloc({}, size, align.as_usize(), {is_zeroed})", call(&format!(", {LAYOUT}")))
                }
                "dealloc" => call(&format!(", {CHILD}dealloc(ptr, size, align.as_usize()), {LAYOUT}")),
                _ => call(&format!(", ptr, {LAYOUT}, new_size")),
            };
            text += &format!(
                "#[rustc_std_internal_symbol] #[{attribute}] unsafe fn __rust_{name}({parameters}) -> {result} {{ {value} }}"
            );
        }
        text += "};";
        self.with_item(call, by, NodeKind::Static, &Native::GlobalAllocator, &text)
    }

    /// An item of this kind without the attribute, and behind it another one, where `$` is the name of the first.
    fn with_item(
        &mut self,
        call: &Call,
        by: Expansion,
        kind: NodeKind,
        native: &Native,
        text: &str,
    ) -> Result<Piece, Left> {
        let &Called::Attribute { node, .. } = &call.what else { unreachable!("it is one") };
        let held = self.hold(call.input);
        let on = self.input(&held, call.input);
        let is_right = on.nodes[node].kind == kind && !says(&on, node, "thread_local");
        if !is_right || !matches!(call.spot, Spot::Items | Spot::Statements) {
            return Err(unknown(native));
        }
        let (token, start, mark) = self.name_of(&on, on.nodes[node].token);
        let mut written = Written::new(self, by, call.input);
        written.text(text, |on| on.output.tokens.push(token, start, mark));
        let tokens = written.end();
        let slot = call.spot.slot().expect("items can stand there");
        let made = self.parse(tokens, slot, call, by)?;
        self.again_with(call, by, [None, Some(made)])
    }

    /// A token of a text, to be written once more.
    fn name_of(&self, on: &Input, token: u32) -> (Token, u32, Mark) {
        let (tokens, at) = (&on.tokens, token as usize);
        let of_crate = Mark::new(Context::ROOT, self.rules.edition, Spacing::Alone);
        (tokens.list[at], tokens.starts[at], tokens.marks.get(at).copied().unwrap_or(of_crate))
    }

    /// Writes Rust in the name of the compiler.
    pub(super) fn write(&mut self, by: Expansion, input: u32, text: &str) -> Range<usize> {
        let mut written = Written::new(self, by, input);
        written.text(text, |_| unreachable!("there is no `$` alone"));
        written.end()
    }

    /// `assert!(condition, message)`.
    fn assert(&mut self, call: &Call, group: u32, by: Expansion) -> Result<Piece, Left> {
        if self.names.world.has_feature("generic_assert") {
            // Then it also shows the values in the condition.
            return Err(unknown(&Native::Assert));
        }
        let held = self.hold(call.input);
        let tokens = self.input(&held, call.input).tokens;
        let close = tokens.partner(group);
        let end = parse::part(tokens, group + 1, Fragment::Expr, &mut Tree::default())?.at;
        let message = end + 1;
        if end != close && tokens.list[end as usize].kind != Kind::Comma {
            return Err(Left::Unknown("an assertion without `,`".to_owned()));
        }
        // `if !condition { panic!(message) }`
        let mut written = Written::new(self, by, call.input);
        written.word(Word::If, "if");
        written.sign(Kind::Bang);
        written.group(Fragment::Expr, group + 1..end);
        written.sign(Kind::OpenBrace);
        if end == close || message == close {
            // It says what the condition is, but how rustc writes that is not known here yet.
            let (caller, edition) = (written.caller, written.edition);
            written.text("$crate::panicking::panic($)", |on| {
                let mark = Mark::new(caller, edition, Spacing::Alone);
                on.output.tokens.push(Token::unknown(Kind::Str), MADE, mark);
            });
        } else if written.is_2021 {
            written.call("panic", message..close);
        } else {
            written.name("panic");
            written.arguments(message..close);
        }
        written.sign(Kind::CloseBrace);
        let tokens = written.end();
        self.read(tokens, Slot::Expr, expression(call.spot), call, by)
    }

    /// `include!(path)`.
    fn include(&mut self, call: &Call, group: u32, by: Expansion, force: bool) -> Result<Option<Piece>, Left> {
        let (text, arguments) = self.arguments(call, group, false)?;
        let &[argument] = &arguments[..] else { return Err(unknown(&Native::Include)) };
        let path = match self.value(text, argument.node, call, by, force, 0)? {
            None => return Ok(None),
            Some(Value::Text(path)) => self.beside(call, &path),
            Some(_) => return Err(Left::Unknown("a file with a name that is not known".to_owned())),
        };
        let mut site = call.clone();
        site.directory = std::sync::Arc::new(call.directory.beside(&path));
        site.is_in_block = false;
        let in_attribute = self.names.is_in_attribute(by);
        let is_items = call.spot == Spot::Items;
        let file = if is_items { self.files.open(&path) } else { self.files.open_expression(&path) };
        let number = file.map_err(Left::File)?.number;
        let piece = match call.spot {
            Spot::Items => self.walk(number, &site, in_attribute, |walk, on| walk.included(on))?,
            Spot::Statements | Spot::Expr | Spot::MaybeExpr | Spot::Receiver => {
                self.walk(number, &site, in_attribute, |walk, on| walk.one(on, 0, expression(call.spot)))?
            }
            _ => return Err(unknown(&Native::Include)),
        };
        Ok(Some(piece))
    }

    /// Whether a panic that is written here has the syntax of edition 2021.
    fn is_2021(&self, mut context: Context) -> bool {
        let hygiene = &self.names.contexts.hygiene;
        while let Some((_, last, _)) = hygiene.without_last(context)
            && self.allowed.get(&last).is_some_and(|allowed| allowed.contains(&Name::EDITION_PANIC))
        {
            context = hygiene.call_of(last);
        }
        hygiene.edition(context) >= Edition::E2021
    }
}

/// A name as rustc shows it: with `r#` if it would be a word of the language.
fn shown_name(name: &str, edition: Edition) -> String {
    let name = bare(name);
    let word = Token::name(name).word();
    if parse::is_reserved(word, || edition) { format!("r#{name}") } else { name.to_owned() }
}

/// Whether an attribute of an item has this word somewhere.
fn says(on: &Input, item: usize, word: &str) -> bool {
    let kind = |at: u32| on.tokens.list[at as usize].kind;
    children(on.nodes, item).filter(|&child| on.nodes[child].kind == NodeKind::Attr).any(|attribute| {
        let first = on.nodes[attribute].token;
        let open = (first..).find(|&at| kind(at) == Kind::OpenBracket).expect("an attribute has a bracket");
        (open..on.tokens.partner(open)).any(|at| kind(at) == Kind::Ident && on.tokens.text(at) == word)
    })
}

fn unknown(native: &Native) -> Left {
    Left::Unknown(match native {
        Native::Unknown(name) => name.to_string(),
        native => format!("{native:?}"),
    })
}

/// Writes tokens for the compiler.
struct Written<'c, 'r, W> {
    on: &'c mut Crate<'r, W>,
    /// The number of the text with the call.
    input: u32,
    first: usize,
    open: Vec<usize>,
    /// Who writes `$crate`, and who writes all else.
    own: Context,
    caller: Context,
    edition: Edition,
    is_2021: bool,
}

impl<'c, 'r, W: super::Others> Written<'c, 'r, W> {
    fn new(on: &'c mut Crate<'r, W>, by: Expansion, input: u32) -> Written<'c, 'r, W> {
        let hygiene = &mut on.names.contexts.hygiene;
        let own = hygiene.apply(Context::ROOT, by, Transparency::Opaque);
        let caller = hygiene.apply(Context::ROOT, by, Transparency::Transparent);
        let (edition, call) = (hygiene.edition(caller), hygiene.call_of(by));
        let is_2021 = on.is_2021(call);
        on.callers.insert(own, caller);
        let first = on.output.tokens.len();
        Written { on, input, first, open: Vec::new(), own, caller, edition, is_2021 }
    }

    fn push(&mut self, token: Token, text: &str, context: Context) {
        self.push_with(token, text, Mark::new(context, self.edition, Spacing::Alone));
    }

    fn push_with(&mut self, token: Token, text: &str, mark: Mark) {
        let start = self.on.output.add(text);
        let tokens = &mut self.on.output.tokens;
        if token.is_open() {
            self.open.push(tokens.len());
        }
        tokens.push(token, start, mark);
        if token.is_close() {
            let open = self.open.pop().expect("it was opened");
            tokens.link(open, tokens.len() - 1);
        }
    }

    fn sign(&mut self, kind: Kind) {
        self.push(Token::sign(kind), "", self.caller);
    }

    fn name(&mut self, name: &str) {
        self.push(Token::name(name), name, self.caller);
    }

    fn word(&mut self, word: Word, name: &str) {
        debug_assert!(Token::name(name).is(word));
        self.name(name);
    }

    /// Rust with `$crate`. All of it is the compiler's own, and `other` writes what a `$` alone stands for.
    fn text(&mut self, text: &str, other: impl FnMut(&mut Crate<'r, W>)) {
        let text = Text::from_str(text);
        self.lexed(&text, &lex(&text, Edition::E2024), other);
    }

    /// The same once it is lexed.
    fn lexed(&mut self, text: &Text, tokens: &token::Tokens, mut other: impl FnMut(&mut Crate<'r, W>)) {
        let view = tokens.view(text);
        let mark = Mark::new(self.own, self.edition, Spacing::Alone);
        let mut list = view.list.iter().zip(0..).take_while(|(token, _)| token.kind != Kind::Eof).peekable();
        while let Some((&token, at)) = list.next() {
            if token.kind != Kind::Dollar {
                self.push_with(token, view.text(at), mark);
            } else if let Some((&word, at)) = list.next_if(|(next, _)| next.is(Word::Crate)) {
                self.push_with(word.dollar_crate(), view.text(at), mark);
            } else {
                other(self.on);
            }
        }
    }

    /// Some tokens of the call as one thing.
    fn group(&mut self, fragment: Fragment, tokens: Range<u32>) {
        let bracket = |kind| Token::group(kind, fragment, [false; 3]);
        self.push(bracket(Kind::OpenGroup), "", self.caller);
        self.on.copy(self.input, tokens);
        self.push(bracket(Kind::CloseGroup), "", self.caller);
    }

    /// `!(…)` with these tokens of the call.
    fn arguments(&mut self, tokens: Range<u32>) {
        self.sign(Kind::Bang);
        self.sign(Kind::OpenParen);
        self.on.copy(self.input, tokens);
        self.sign(Kind::CloseParen);
    }

    /// `$crate::panic::name_2021!(…)` with these tokens of the call.
    fn call(&mut self, name: &str, tokens: Range<u32>) {
        self.push(Token::name("crate").dollar_crate(), "crate", self.own);
        self.sign(Kind::PathSep);
        self.name("panic");
        self.sign(Kind::PathSep);
        self.name(&format!("{name}_{}", if self.is_2021 { "2021" } else { "2015" }));
        self.arguments(tokens);
    }

    fn end(self) -> Range<usize> {
        let tokens = &mut self.on.output.tokens;
        tokens.push(Token::EOF, 0, Mark::new(Context::ROOT, self.edition, Spacing::Alone));
        self.first..tokens.len()
    }
}
