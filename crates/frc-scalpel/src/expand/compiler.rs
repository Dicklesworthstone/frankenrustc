//! The macros that the compiler expands by itself, as far as names go (`SCL.06`).
//!
//! What such a macro makes is seldom made of tokens here. `format_args!` is its arguments, and a built-in derive says
//! nothing that a name could find, so it makes nothing at all: what its `impl` says is decided by the type that it stands
//! on. A panic and an assertion with a message call another macro, and that call is made as rustc makes it.
//!
//! Some macros want to know what their arguments say before they do anything. If one of these is a call, it is expanded
//! first, on the side: no name can be declared in it.
//!
//! After `rustc_builtin_macros/src/alloc_error_handler.rs`, `rustc_builtin_macros/src/assert.rs`,
//! `rustc_builtin_macros/src/concat.rs`, `rustc_builtin_macros/src/derive.rs`, `rustc_builtin_macros/src/edition_panic.rs`,
//! `rustc_builtin_macros/src/env.rs` and `rustc_builtin_macros/src/source_util.rs` at 6f5af70d5 (MIT or Apache-2.0).

mod harness;

use std::ops::Range;
use std::path::{Path, PathBuf};

pub(super) use self::harness::Test;
use super::{Crate, Does, Known, Left, MADE, Made, Open, Tokens, piece_of};
use crate::hygiene::{Context, Expansion, Transparency};
use crate::lex::{Edition, lex};
use crate::macros::bare;
use crate::names::{Answer, Name, Space, Use};
use crate::parse::{self, Argument, Assembly, Operand, Slot, Tree, meta};
use crate::piece::{Call, Called, Grown, Input, Piece, Seen, Spot, Step, Wrong};
use crate::text::Text;
use crate::token::{Fragment, Kind, Mark, Spacing, Stream, Token, Word};
use crate::tree::{Node, NodeKind, children};
use crate::{format, literal};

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
    Place,
    Cfg,
    CfgSelect,
    Format,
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
    /// `#[derive(…)]`, and one of the traits in it.
    Derive,
    Trait,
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

/// What an argument says, once everything in it is expanded.
#[derive(Clone, PartialEq, Eq, Debug)]
enum Value {
    Text(String),
    /// A literal that is no text, as `concat!` writes it.
    Literal(String),
    /// The text of this file.
    File(PathBuf),
    /// A literal, but nobody knows here what it says.
    Unknown,
    /// No literal.
    Other,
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
            "line" | "column" | "file" | "module_path" => Native::Place,
            "cfg" => Native::Cfg,
            "cfg_select" => Native::CfgSelect,
            "format_args" | "format_args_nl" | "const_format_args" => Native::Format,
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
            "Clone" | "Copy" | "Debug" | "Default" | "Eq" | "Hash" | "Ord" | "PartialEq" | "PartialOrd" | "From"
            | "CoercePointee" | "CoerceShared" | "ConstParamTy" | "Reborrow" => Native::Trait,
            "concat_bytes" => Native::ConcatBytes,
            "cfg_eval" => Native::CfgEval,
            "cfg_accessible" => Native::CfgAccessible,
            "test" | "bench" => Native::Test { is_bench: name == "bench" },
            "test_case" => Native::TestCase,
            "quote" | "contracts_requires" | "contracts_ensures" => Native::Function,
            other => Native::Unknown(other.into()),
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
            Called::Derive { .. } if *native == Native::Trait => {
                self.impls.push(by);
                return Ok(Some(Piece::default()));
            }
            Called::Derive { .. } => return Err(unknown(native)),
        };
        let nothing = Ok(Some(Piece::default()));
        match native {
            Native::Concat | Native::Env | Native::IncludeText | Native::IncludeBytes => {
                Ok(self.literal(native, call, group, by, force)?.map(|_| Piece::default()))
            }
            Native::OptionEnv => match self.literal(native, call, group, by, force)? {
                None => Ok(None),
                Some(value) => {
                    let text = match value {
                        // What it says is not written yet.
                        Value::Text(_) => "$crate::option::Option::Some(\"\")",
                        _ => "$crate::option::Option::None::<&'static str>",
                    };
                    let tokens = self.write(by, call.input, text);
                    Ok(Some(self.read(tokens, Slot::Expr, expression(call.spot), call, by)?))
                }
            },
            Native::Stringify => nothing,
            Native::ConcatBytes => {
                // It takes no macros.
                let (text, _) = self.arguments(call, group, false)?;
                let is_literal = |kind| matches!(kind, NodeKind::Literal | NodeKind::Array | NodeKind::Repeat);
                if self.made(text).tree.nodes.iter().all(|node| is_literal(node.kind)) {
                    nothing
                } else {
                    Err(unknown(native))
                }
            }
            Native::Place if self.is_empty(call.input, group) => nothing,
            Native::Cfg => {
                let mut piece = Piece::default();
                let held = self.hold(call.input);
                let tokens = self.input(&held, call.input).tokens;
                let said = meta::cfg(tokens, self.rules.edition, group, &self.rules.config)?;
                if said.is_wrong {
                    return Err(Left::Wrong(Wrong::Cfg(group)));
                }
                let on = self.input(&held, call.input);
                piece.gates = said.gates.iter().map(|&(gate, token)| (gate, on.context(token))).collect();
                Ok(Some(piece))
            }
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
            Native::Format => {
                let (text, arguments) = self.arguments(call, group, true)?;
                let Some((&first, others)) = arguments.split_first() else { return Err(unknown(native)) };
                let template = match self.value(text, first.node, call, by, force, 0)? {
                    None => return Ok(None),
                    Some(Value::Text(template)) => template,
                    Some(Value::File(path)) => self.text_of_file(&path)?,
                    Some(Value::Unknown) => return Err(Left::Unknown("a format that is not known".to_owned())),
                    Some(_) => return Err(Left::Unknown("a format that is no text".to_owned())),
                };
                let nodes: Vec<usize> = others.iter().map(|argument| argument.node).collect();
                let mut piece = self.walk_all(text, &nodes, call, by)?;
                piece.grown.extend(self.variables(text, first.node, others, &template, by)?);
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
                self.again(call, by).map(Some)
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

    fn is_empty(&self, text: u32, group: u32) -> bool {
        let held = self.hold(text);
        self.input(&held, text).tokens.partner(group) == group + 1
    }

    /// Writes the variables that a format names. They come after its arguments.
    fn variables(
        &mut self,
        text: u32,
        format: usize,
        arguments: &[Argument],
        template: &str,
        by: Expansion,
    ) -> Result<Option<Grown>, Left> {
        let parts = format::parts(template).ok_or_else(|| Left::Unknown("a format that says nothing".to_owned()))?;
        let held = self.hold(text);
        let on = self.input(&held, text);
        let names = arguments.iter().map(|argument| Some(bare(on.tokens.text(argument.name?))));
        let names = format::variables(&parts, &names.collect::<Vec<_>>());
        let names = names.ok_or_else(|| Left::Unknown("a format with other arguments".to_owned()))?;
        if names.is_empty() {
            return Ok(None);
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
        Ok(Some(Grown::Nodes { text, nodes: 0..names.len() }))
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
        let (text, arguments) = self.arguments(call, group, false)?;
        let mut values = Vec::new();
        for argument in arguments {
            match self.value(text, argument.node, call, by, force, 0)? {
                None => return Ok(None),
                Some(value) => values.push(value),
            }
        }
        if values.contains(&Value::Other) {
            return Err(Left::Unknown("an argument that is no literal".to_owned()));
        }
        Ok(Some(match (native, &values[..]) {
            (Native::Concat, values) => {
                let mut all = String::new();
                for value in values {
                    match value {
                        Value::Text(text) | Value::Literal(text) => all.push_str(text),
                        Value::File(path) => all.push_str(&self.text_of_file(path)?),
                        Value::Unknown | Value::Other => return Ok(Some(Value::Unknown)),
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
                if matches!(native, Native::IncludeText) { Value::File(path) } else { Value::Other }
            }
            _ => return Err(unknown(native)),
        }))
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
                let token = on.nodes[node].token;
                return Ok(Some(match literal::string(on.tokens, token) {
                    Some(text) => Value::Text(text.into_owned()),
                    None => literal::shown(on.tokens, token).map_or(Value::Other, Value::Literal),
                }));
            }
            NodeKind::MacroCall => {}
            NodeKind::Neg if on.nodes[node + 1].kind == NodeKind::Literal => {
                let token = on.nodes[node + 1].token;
                let is_number = matches!(on.tokens.list[token as usize].kind, Kind::Int | Kind::Float);
                let number = literal::shown(on.tokens, token).filter(|_| is_number);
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
        let written = self.writer_of(call, def)?;
        let parent = self.names.contexts.origin(by).parent;
        self.begin(inner, def, &known, Use::Call, parent, written);
        match &known {
            Known { does: Does::Rules(rules), .. } => {
                let tokens = self.apply(rules, inner, call)?;
                let made = self.parse(tokens, Slot::Expr, call, inner)?;
                self.value(made, 0, call, by, true, depth + 1)
            }
            Known { does: Does::Compiler(native), .. } => match native {
                Native::Concat | Native::Env | Native::IncludeText | Native::IncludeBytes => {
                    self.literal(native, call, *group, inner, true)
                }
                // It is an `Option`.
                Native::OptionEnv => self.literal(native, call, *group, inner, true).map(|_| Some(Value::Other)),
                Native::Stringify => {
                    let on = self.input(&held, text);
                    let kind = |at: u32| on.tokens.list[at as usize].kind;
                    let mut around = *group;
                    // What a macro had `$x` for has no signs of its own.
                    while kind(around + 1) == Kind::OpenGroup
                        && on.tokens.partner(around + 1) + 1 == on.tokens.partner(around)
                    {
                        around += 1;
                    }
                    // How rustc writes more than a word is not known here.
                    let word = around + 1;
                    let is_word = kind(word) == Kind::Ident || kind(word).is_literal();
                    let is_simple = on.tokens.partner(around) == word + 1
                        && is_word
                        && !on.tokens.list[word as usize].is(Word::DollarCrate);
                    let text = || on.tokens.text(word).to_owned();
                    Ok(Some(if is_simple { Value::Text(text()) } else { Value::Unknown }))
                }
                Native::Cfg => Ok(Some(Value::Unknown)),
                Native::Place if self.is_empty(text, *group) => Ok(Some(Value::Unknown)),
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
                Some(Value::Other) => return Err(Left::Unknown("assembly that is no text".to_owned())),
                Some(_) => {}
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
        written.text(text, |tokens| tokens.push(token, start, mark));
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
            // It should say what the condition is, but that is not written yet.
            written.text("$crate::panicking::panic(\"\")", |_| unreachable!("there is no `$` alone"));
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
    fn text(&mut self, text: &str, mut other: impl FnMut(&mut Stream)) {
        let text = Text::from_str(text);
        let tokens = lex(&text, Edition::E2024);
        let view = tokens.view(&text);
        let mark = Mark::new(self.own, self.edition, Spacing::Alone);
        let mut list = view.list.iter().zip(0..).take_while(|(token, _)| token.kind != Kind::Eof).peekable();
        while let Some((&token, at)) = list.next() {
            if token.kind != Kind::Dollar {
                self.push_with(token, view.text(at), mark);
            } else if let Some((&word, at)) = list.next_if(|(next, _)| next.is(Word::Crate)) {
                self.push_with(word.dollar_crate(), view.text(at), mark);
            } else {
                other(&mut self.on.output.tokens);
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
