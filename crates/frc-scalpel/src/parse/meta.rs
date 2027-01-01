//! What the brackets of the language's own attributes say, `cfg` before all others (plan §9.6).
//!
//! After `rustc_attr_parsing/src/parser.rs`, `rustc_attr_parsing/src/attributes/cfg.rs` and `GATED_CFGS` in
//! `rustc_feature/src/builtin_attrs.rs` at 6f5af70d5 (MIT or Apache-2.0).

use super::path::Style;
use super::{Gate, Parsed, Parser, Tree, View, is_in_paths};
use crate::config::Config;
use crate::lex::Edition;
use crate::literal;
use crate::token::{Fragment, Kind, Word};
use crate::tree::{Node, NodeKind};

/// What the brackets of an attribute say, and what rustc would say about it.
#[derive(Default)]
pub struct Said<T> {
    pub found: T,
    /// rustc reports an error and goes on.
    pub is_wrong: bool,
    /// Unstable names, and the tokens where they stand.
    pub gates: Vec<(Gate, u32)>,
}

impl<T> Said<T> {
    fn new(found: T, parser: &mut Parser) -> Said<T> {
        Said { found, is_wrong: parser.is_wrong, gates: std::mem::take(&mut parser.tree.gates) }
    }
}

/// Whether what `#[cfg(…)]` belongs to is there. `group` is the bracket behind the name. With a condition that says
/// nothing, it is.
pub fn cfg(tokens: View, edition: Edition, group: u32, config: &Config) -> Parsed<Said<bool>> {
    let mut parser = Parser::new(tokens, edition, group, Tree::default());
    let mut found = Vec::new();
    parser.each(|this| {
        found.push(this.predicate(config)?);
        Ok(())
    })?;
    let holds = if let [holds] = found[..] { holds } else { None };
    parser.is_wrong |= holds.is_none();
    Ok(Said::new(holds != Some(false), &mut parser))
}

/// The attributes that `#[cfg_attr(…)]` stands for, or nothing if its condition does not hold. Each one is a
/// [`NodeKind::Attr`], one behind the other, with the flags of the attribute that it comes from.
pub fn cfg_attr(tokens: View, edition: Edition, group: u32, config: &Config, flags: u16) -> Parsed<Said<Tree>> {
    let end = tokens.partner(group);
    let mut parser = Parser::new(tokens, edition, group, Tree::default());
    if !parser.kind.is_open() {
        return parser.fail();
    }
    parser.is_wrong = parser.kind != Kind::OpenParen;
    parser.bump();
    let Some(holds) = parser.predicate(config)? else {
        parser.is_wrong = true;
        return Ok(Said::new(Tree::default(), &mut parser));
    };
    parser.expect(Kind::Comma)?;
    parser.tree.nodes.clear();
    while parser.at != end {
        let node = parser.open(NodeKind::Attr, parser.at);
        parser.flag(node, flags);
        parser.attribute_content(node)?;
        parser.close(node);
        if !parser.eat(Kind::Comma) {
            break;
        }
    }
    if parser.at != end {
        return parser.fail();
    }
    let mut said = Said::new(Tree::default(), &mut parser);
    if holds {
        said.found = parser.tree;
    }
    Ok(said)
}

/// The names in `#[a(b, c)]`, by their tokens. Something else than a name is wrong.
pub fn names(tokens: View, edition: Edition, group: u32) -> Parsed<Said<Vec<u32>>> {
    let mut parser = Parser::new(tokens, edition, group, Tree::default());
    let mut found = Vec::new();
    parser.each(|this| {
        let entry = this.entry()?.filter(|entry| entry.has_no_arguments);
        let name = entry.and_then(|entry| this.single(entry.path));
        this.is_wrong |= name.is_none();
        found.extend(name);
        Ok(())
    })?;
    Ok(Said::new(found, &mut parser))
}

/// The names in `#[repr(a, b(1))]` and the literals in their brackets, by their tokens. Anything else is left out.
pub fn hints(tokens: View, edition: Edition, group: u32) -> Parsed<Vec<(u32, Option<u32>)>> {
    let mut parser = Parser::new(tokens, edition, group, Tree::default());
    let mut found = Vec::new();
    parser.each(|this| {
        if let Some(name) = this.entry()?.and_then(|entry| this.single(entry.path)) {
            found.push((name, (name + 1..this.at).find(|&token| tokens.list[token as usize].kind.is_literal())));
        }
        Ok(())
    })?;
    Ok(found)
}

/// The name that comes first in `#[a(b(c), d)]`, by its token.
pub fn first(tokens: View, edition: Edition, group: u32) -> Parsed<Option<u32>> {
    let mut parser = Parser::new(tokens, edition, group, Tree::default());
    let mut found = Vec::new();
    parser.each(|this| {
        let entry = this.entry()?;
        found.push(entry.and_then(|entry| this.single(entry.path)));
        Ok(())
    })?;
    Ok(found.first().copied().flatten())
}

/// The paths in `#[derive(…)]`, as nodes of a tree. What is no path alone is wrong, and left out.
pub fn paths(tokens: View, edition: Edition, group: u32) -> Parsed<Said<(Tree, Vec<usize>)>> {
    let mut parser = Parser::new(tokens, edition, group, Tree::default());
    let mut found = Vec::new();
    parser.each(|this| {
        let path = this.entry()?.filter(|entry| entry.has_no_arguments).map(|entry| entry.path);
        this.is_wrong |= path.is_none();
        found.extend(path);
        Ok(())
    })?;
    let mut said = Said::new((Tree::default(), found), &mut parser);
    said.found.0 = parser.tree;
    Ok(said)
}

/// The tokens that `cfg_select! { … }` stands for: those behind the first condition that holds. `None` if there is none.
///
/// After `parse_cfg_select` in `rustc_attr_parsing/src/attributes/cfg_select.rs` at 6f5af70d5 (MIT or Apache-2.0).
pub fn select(tokens: View, edition: Edition, group: u32, config: &Config) -> Parsed<Said<Option<(u32, u32)>>> {
    let end = tokens.partner(group);
    let mut parser = Parser::new(tokens, edition, group, Tree::default());
    parser.bump();
    let (mut found, mut other) = (None, None);
    while parser.at != end {
        let is_other = parser.eat_word(Word::Underscore);
        let holds = if is_other { Some(true) } else { parser.predicate(config)? };
        parser.is_wrong |= holds.is_none();
        parser.expect(Kind::FatArrow)?;
        let from = parser.at;
        let part = if parser.kind == Kind::OpenBrace {
            let close = tokens.partner(from);
            parser.go_to(close + 1);
            parser.eat(Kind::Comma);
            (from + 1, close)
        } else {
            let body = parser.here();
            parser.with_rules(super::STATEMENT, |this| this.expr_from(0))?;
            let to = parser.at;
            if !parser.eat(Kind::Comma) && to != end && !parser.is_complete(body) {
                return parser.fail();
            }
            (from, to)
        };
        // What stands behind `_` is never taken.
        if is_other {
            other.get_or_insert(part);
        } else if holds == Some(true) && other.is_none() {
            found.get_or_insert(part);
        }
    }
    Ok(Said::new(found.or(other), &mut parser))
}

/// `path`, `path = "value"` or `path(…)`.
struct Entry {
    path: usize,
    has_no_arguments: bool,
}

impl Parser<'_> {
    /// What stands between `(` and `)`, with `,` between the parts.
    fn each(&mut self, mut part: impl FnMut(&mut Self) -> Parsed) -> Parsed {
        self.list(Kind::OpenParen, |this| {
            this.enter()?;
            part(this)?;
            this.leave();
            Ok(())
        })?;
        Ok(())
    }

    /// The name of a path that is nothing but one.
    fn single(&self, path: usize) -> Option<u32> {
        let Node { kind, count, flags, token, size } = self.tree.nodes[path];
        (kind == NodeKind::Path && count == 1 && flags == 0 && size == 1).then_some(token)
    }

    /// Whether the next token is a literal, or stands for one.
    fn at_literal(&self) -> bool {
        self.kind.is_literal()
            || matches!(self.word(), Word::True | Word::False)
            || self.opens(|fragment| fragment == Fragment::Literal)
    }

    /// Takes a literal and returns its token.
    fn one_literal(&mut self) -> Parsed<u32> {
        if self.opens(|fragment| fragment == Fragment::Literal || fragment.is_expr()) {
            return self.inside(Self::one_literal);
        }
        if !self.kind.is_literal() && !matches!(self.word(), Word::True | Word::False) {
            return self.fail();
        }
        self.bump();
        Ok(self.at - 1)
    }

    /// Anything that can stand between such brackets. `None` is for a literal.
    fn entry(&mut self) -> Parsed<Option<Entry>> {
        if self.at_literal() {
            self.one_literal()?;
            return Ok(None);
        }
        if self.opens(|fragment| fragment == Fragment::Meta) {
            return self.inside(Self::entry);
        }
        let path = self.here();
        self.path(Style::Plain)?;
        let has_no_arguments = !matches!(self.kind, Kind::OpenParen | Kind::Eq);
        if self.kind == Kind::OpenParen {
            self.each(|this| this.entry().map(|_| ()))?;
        } else if self.eat(Kind::Eq) {
            self.one_literal()?;
        }
        Ok(Some(Entry { path, has_no_arguments }))
    }

    /// `= "value"`. The inner `None` is for a value that is no string.
    fn value(&mut self) -> Parsed<Option<Option<String>>> {
        if !self.eat(Kind::Eq) {
            return Ok(None);
        }
        let token = self.one_literal()?;
        Ok(Some(literal::string(self.tokens, token).map(Into::into)))
    }

    /// A condition, and whether it holds. `None` is for one that rustc finds wrong, though it can be parsed.
    fn predicate(&mut self, config: &Config) -> Parsed<Option<bool>> {
        if self.at_literal() {
            let token = self.one_literal()?;
            return Ok(match self.tokens.list[token as usize].word() {
                Word::True => Some(true),
                Word::False => Some(false),
                _ => None,
            });
        }
        if self.opens(|fragment| fragment == Fragment::Meta || fragment.is_expr()) {
            return self.inside(|this| this.predicate(config));
        }
        let path = self.here();
        self.path(Style::Plain)?;
        let name = self.single(path);
        if let Some(name) = name
            && self.tokens.list[name as usize].word() == Word::Unicode
        {
            // Two spellings of it can be the same name.
            return self.unknown();
        }
        let text = name.map(|name| crate::macros::bare(self.tokens.text(name)));
        if self.kind == Kind::OpenParen {
            return self.holds(text, config);
        }
        let value = self.value()?;
        let is_name = name.is_some_and(|name| !is_in_paths(self.tokens.list[name as usize].word()));
        let Some(text) = text.filter(|_| is_name) else { return Ok(None) };
        self.gate_name(text, path);
        Ok(match value {
            None => Some(config.has(text, None)),
            Some(None) => None,
            Some(Some(value)) => Some(config.has(text, Some(&value))),
        })
    }

    /// Notes a name that belongs to unstable features.
    fn gate_name(&mut self, name: &str, path: usize) {
        let gate = match name {
            "contract_checks" => Gate::CfgContractChecks,
            "fmt_debug" => Gate::FmtDebug,
            "overflow_checks" => Gate::CfgOverflowChecks,
            "relocation_model" => Gate::CfgRelocationModel,
            "sanitize" => Gate::CfgSanitize,
            "sanitizer_cfi_generalize_pointers" | "sanitizer_cfi_normalize_integers" => Gate::CfgSanitizerCfi,
            "target_c_char" | "target_c_double" | "target_c_float" | "target_c_int" | "target_c_long"
            | "target_c_longlong" | "target_c_short" => Gate::CfgCTypes,
            "target_has_atomic_load_store" => Gate::CfgTargetHasAtomic,
            "target_has_reliable_f128"
            | "target_has_reliable_f128_math"
            | "target_has_reliable_f16"
            | "target_has_reliable_f16_math" => Gate::CfgTargetHasReliableF16F128,
            "target_has_reliable_f16b" => Gate::CfgTargetHasReliableF16b,
            "target_has_threads" => Gate::CfgTargetHasThreads,
            "target_object_format" => Gate::CfgTargetObjectFormat,
            "target_thread_local" => Gate::CfgTargetThreadLocal,
            "ub_checks" => Gate::CfgUbChecks,
            "version" => Gate::CfgVersion,
            _ => return,
        };
        self.tree.gates.push((gate, self.tree.nodes[path].token));
    }

    /// `all(…)` and the like, from the bracket on.
    fn holds(&mut self, name: Option<&str>, config: &Config) -> Parsed<Option<bool>> {
        match name {
            Some("all" | "any" | "not") => {
                let mut found = Vec::new();
                self.each(|this| {
                    let holds = this.predicate(config)?;
                    // rustc goes on without it.
                    this.is_wrong |= holds.is_none();
                    found.push(holds);
                    Ok(())
                })?;
                Ok(match (name, &found[..]) {
                    (Some("not"), &[Some(holds)]) => Some(!holds),
                    (Some("not"), _) => None,
                    (Some("all"), found) => Some(!found.contains(&Some(false))),
                    _ => Some(found.contains(&Some(true))),
                })
            }
            Some("target") => {
                self.gate(Gate::CfgTargetCompact);
                let mut holds = Some(true);
                self.each(|this| {
                    match this.of_target(config)? {
                        Err(()) => holds = None,
                        Ok(Some(false)) if holds.is_some() => holds = Some(false),
                        Ok(Some(_)) => {}
                        Ok(None) => this.is_wrong = true,
                    }
                    Ok(())
                })?;
                Ok(holds)
            }
            Some("version") => {
                self.gate(Gate::CfgVersion);
                let mut found = Vec::new();
                self.each(|this| {
                    let value = if this.at_literal() {
                        let token = this.one_literal()?;
                        literal::string(this.tokens, token).map(String::from)
                    } else {
                        this.entry()?;
                        None
                    };
                    found.push(value);
                    Ok(())
                })?;
                Ok(if let [Some(version)] = &found[..] { Some(config.is_at_least(version)) } else { None })
            }
            _ => {
                self.each(|this| this.entry().map(|_| ()))?;
                Ok(None)
            }
        }
    }

    /// `os = "linux"` in `target(…)`. `None` is for what rustc leaves out after an error, and `Err` for what makes all of it
    /// wrong.
    fn of_target(&mut self, config: &Config) -> Parsed<Result<Option<bool>, ()>> {
        if self.opens(|fragment| fragment == Fragment::Meta || fragment.is_expr()) {
            return self.inside(|this| this.of_target(config));
        }
        if self.at_literal() {
            self.one_literal()?;
            return Ok(Ok(None));
        }
        let path = self.here();
        self.path(Style::Plain)?;
        let name = self.single(path);
        if self.kind == Kind::OpenParen {
            self.each(|this| this.entry().map(|_| ()))?;
            return Ok(Ok(None));
        }
        let value = self.value()?;
        let (Some(name), Some(value)) = (name, value) else { return Ok(Ok(None)) };
        if is_in_paths(self.tokens.list[name as usize].word()) {
            return Ok(Err(()));
        }
        let name = format!("target_{}", crate::macros::bare(self.tokens.text(name)));
        self.gate_name(&name, path);
        Ok(Ok(value.map(|value| config.has(&name, Some(&value)))))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lex::lex;
    use crate::text::Text;
    use crate::tree::children;

    fn linux() -> Config {
        let mut config = Config::new([1, 90, 0]);
        config.set("unix", None);
        config.set("target_os", Some("linux"));
        config.set("feature", Some("a"));
        config.set("feature", Some("b \"c\""));
        config.set("true", None);
        config
    }

    /// `Err` if this is no syntax for rustc.
    fn read(written: &str) -> Result<Said<bool>, ()> {
        let text = Text::from_str(&format!("({written})"));
        let tokens = lex(&text, Edition::E2021);
        assert!(tokens.faults.is_empty(), "{written}");
        cfg(tokens.view(&text), Edition::E2021, 0, &linux()).map_err(|_| ())
    }

    #[test]
    fn conditions_hold_as_in_rustc() {
        for (written, expected) in [
            ("unix", true),
            ("unix,", true),
            ("windows", false),
            ("target_os", false),
            (r#"target_os = "linux""#, true),
            (r#"target_os = "macos""#, false),
            (r#"unix = "linux""#, false),
            (r#"feature = "a""#, true),
            (r##"feature = r#"b "c""#"##, true),
            (r#"feature = "\x61""#, true),
            ("true", true),
            ("false", false),
            ("r#true", true),
            ("r#false", false),
            ("r#unix", true),
            ("not(windows)", true),
            ("not(not(windows,),)", false),
            ("all()", true),
            ("any()", false),
            ("all(unix, not(windows), any(windows, unix))", true),
            ("all(unix, windows)", false),
            ("any(windows, false)", false),
            (r#"target(os = "linux")"#, true),
            (r#"target(os = "linux", arch = "arm")"#, false),
            ("target()", true),
            (r#"version("1.90")"#, true),
            (r#"version("1.90.1")"#, false),
            (r#"version("0.99.99")"#, true),
            (r#"version("1")"#, false),
            (r#"version("1.2-nightly")"#, false),
        ] {
            let said = read(written).unwrap();
            assert_eq!((said.found, said.is_wrong), (expected, false), "{written}");
        }
        for wrong in ["unix windows", "=", "feature =", "feature = a", "feature = -1", "struct", "a::", "unix,,"] {
            assert!(read(wrong).is_err(), "{wrong}");
        }
    }

    /// rustc reports an error for each of these. A condition that says nothing holds, and what is wrong in `all` and `any` is
    /// left out of them.
    #[test]
    fn wrong_conditions_are_noticed() {
        for (written, expected) in [
            ("", true),
            ("unix, windows", true),
            ("1", true),
            (r#""unix""#, true),
            ("a::unix", true),
            ("::unix", true),
            ("self", true),
            ("crate", true),
            ("feature = 1", true),
            ("feature = true", true),
            (r#"feature = b"a""#, true),
            ("not()", true),
            ("not(unix, unix)", true),
            ("not(1)", true),
            ("some(unix)", true),
            ("version(1)", true),
            (r#"version(a = "1.2")"#, true),
            (r#"target(self = "linux")"#, true),
            ("any(1, unix)", true),
            ("any(windows, a::b)", false),
            ("all(some(unix), unix)", true),
            ("all(some(unix), windows)", false),
            (r#"target(os = "linux", os, 1, os = 2)"#, true),
        ] {
            let said = read(written).unwrap();
            assert_eq!((said.found, said.is_wrong), (expected, true), "{written}");
        }
    }

    #[test]
    fn unstable_names_are_noted() {
        let written = r#"any(version("1.2"), target(c_int = "i32"), unix, not(fmt_debug = "full"), ub_checks)"#;
        let gates: Vec<_> = read(written).unwrap().gates.into_iter().map(|(gate, _)| gate).collect();
        let expected = [Gate::CfgVersion, Gate::CfgTargetCompact, Gate::CfgCTypes, Gate::FmtDebug, Gate::CfgUbChecks];
        assert_eq!(gates, expected);
    }

    #[test]
    fn conditional_attributes_are_there_if_the_condition_holds() {
        // `None` if rustc finds the condition wrong.
        for (written, expected) in [
            ("unix, a", Ok(Some("a"))),
            ("unix, a(b, c), ::d::e = 1,", Ok(Some("a(b, c) | d::e = 1"))),
            ("unix, unsafe(no_mangle)", Ok(Some("no_mangle"))),
            ("unix, cfg_attr(windows, a)", Ok(Some("cfg_attr(windows, a)"))),
            ("unix,", Ok(Some(""))),
            ("windows, a", Ok(Some(""))),
            ("some(unix), a", Ok(None)),
            ("any(1, unix), a", Ok(None)),
            ("unix", Err(())),
            ("unix, a b", Err(())),
            ("unix, a,,", Err(())),
            ("windows, 1", Err(())),
            ("", Err(())),
        ] {
            let text = Text::from_str(&format!("({written})"));
            let tokens = lex(&text, Edition::E2021);
            let view = tokens.view(&text);
            let found = cfg_attr(view, Edition::E2021, 0, &linux(), 0).map_err(|_| ());
            let found = found.map(|said| {
                let nodes = said.found.nodes;
                let mut shown = Vec::new();
                let mut next = 0;
                while next < nodes.len() {
                    assert_eq!(nodes[next].kind, NodeKind::Attr);
                    let first = nodes[children(&nodes, next).next().unwrap()].token;
                    let last = children(&nodes, next).last().map(|child| nodes[child]).unwrap();
                    let end = match last.kind {
                        NodeKind::Group => view.partner(last.token),
                        NodeKind::Path => last.token + 2 * (u32::from(last.count) - 1),
                        _ => last.token,
                    };
                    shown.push(text.as_str()[view.place(first).start..view.place(end).end].to_owned());
                    next += nodes[next].size as usize;
                }
                (!said.is_wrong).then(|| shown.join(" | "))
            });
            assert_eq!(found, expected.map(|expected| expected.map(String::from)), "{written}");
        }
    }

    #[test]
    fn lists_of_names_and_paths_leave_out_the_rest() {
        let text = Text::from_str(r#"(Debug, a::B, c = "d", e(f), 1, r#g)"#);
        let tokens = lex(&text, Edition::E2021);
        let view = tokens.view(&text);
        let said = names(view, Edition::E2021, 0).unwrap();
        let found: Vec<_> = said.found.into_iter().map(|name| view.text(name)).collect();
        assert_eq!((found, said.is_wrong), (vec!["Debug", "r#g"], true));
        let (tree, found) = paths(view, Edition::E2021, 0).unwrap().found;
        let found: Vec<_> = found.into_iter().map(|path| view.text(tree.nodes[path].token)).collect();
        assert_eq!(found, ["Debug", "a", "r#g"]);
    }
}
