//! The items of a file, without what is in their bodies (plan §9.3, first pass).
//!
//! The names of a crate need no more than this. A body costs one step, because every bracket knows its partner, and
//! signatures are only walked over until they end. The order of decisions is that of `parse_item_kind` in
//! `rustc_parse/src/parser/item.rs` at 6f5af70d544a37fcfaffeca6e18b7dd13ba9deaf (MIT or Apache-2.0).
//!
//! This pass does not say whether a file is right. In a file that rustc takes, it finds the same items as rustc, or a
//! [`Fault`] at unstable syntax that it does not know: delegation (`reuse`), contracts (`contract_requires`) and forced
//! keywords (`k#fn`). In other files it may find a fault or not. The errors that it does not see are in signatures and
//! bodies, and are found when those are parsed.

use crate::lex::hash_of;
use crate::text::Text;
use crate::token::{Fault, Kind, Tokens, What, Word};

#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub enum ItemKind {
    ExternCrate,
    Use,
    Static,
    Const,
    /// `const { … }` in the place of an item, which is unstable.
    ConstBlock,
    Fn,
    Mod,
    /// `extern "C" { … }`.
    ForeignMod,
    TyAlias,
    Enum,
    Variant,
    Struct,
    Union,
    Trait,
    TraitAlias,
    Impl,
    /// A call of a macro. What it stands for is known only after expansion.
    MacroCall,
    /// `macro_rules! name { … }`.
    MacroRules,
    /// `macro name { … }`, which is unstable.
    MacroDef,
}

/// No token.
pub const NONE: u32 = u32::MAX;

/// An item, a member of a trait, impl or `extern` block, or a variant of an enum. The numbers are those of tokens.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Item {
    pub kind: ItemKind,
    /// Where its attributes and documentation start.
    pub first: u32,
    /// Where it starts without them, with its visibility.
    pub start: u32,
    /// The name it declares, or [`NONE`]. For `extern crate a as b` this is `b`.
    pub name: u32,
    /// The bracket that opens its body, its fields or the input of the macro, or [`NONE`].
    pub body: u32,
    /// The token behind it.
    pub end: u32,
    /// The next item that is not inside of this one, as a place in [`Items::list`].
    pub next: u32,
}

/// The items of a file. What is inside of a module, trait, impl, `extern` block or enum follows it directly.
#[derive(Default)]
pub struct Items {
    pub list: Vec<Item>,
    /// The first thing that is not an item of a kind we know. The list has the items of the file that end before it.
    pub fault: Option<Fault>,
}

/// Finds the items of a file. A file whose tokens have a fault has none.
pub fn items(text: &Text, tokens: &Tokens) -> Items {
    let mut finder = Finder { text, tokens, out: Items::default(), depth: 0 };
    if let Some(&fault) = tokens.faults.first() {
        finder.out.fault = Some(fault);
        return finder.out;
    }
    let result = finder.all(0);
    if let Err(at) = result {
        finder.out.fault = Some(Fault { what: What::Item, at: tokens.starts[at as usize] });
    }
    finder.out
}

/// The visibility of an item: how many tokens it has. `pub(crate)` has 4.
pub fn visibility(tokens: &Tokens, at: u32) -> u32 {
    let token = |ahead: u32| tokens.list[((at + ahead) as usize).min(tokens.list.len() - 1)];
    if !token(0).is(Word::Pub) {
        return 0;
    }
    if token(1).kind != Kind::OpenParen {
        return 1;
    }
    let is_short =
        matches!(token(2).word(), Word::Crate | Word::SelfLower | Word::Super) && token(3).kind == Kind::CloseParen;
    // In `struct A(pub (B, C));` the bracket belongs to the type.
    if is_short || token(2).is(Word::In) { tokens.partner(at + 1) + 1 - at } else { 1 }
}

/// Deeper nesting goes to rustc. It has a limit as well, of 128 for macros and none for modules.
const DEEPEST: u32 = 200;

const MACRO_RULES: u32 = hash_of("macro_rules");

/// Fails with the token that does not fit.
type Found<T> = Result<T, u32>;

struct Finder<'t> {
    text: &'t Text,
    tokens: &'t Tokens,
    out: Items,
    depth: u32,
}

impl Finder<'_> {
    #[inline]
    fn kind(&self, at: u32) -> Kind {
        // No walk goes past the end, but looking ahead does.
        self.tokens.list.get(at as usize).map_or(Kind::Eof, |token| token.kind)
    }

    #[inline]
    fn word(&self, at: u32) -> Word {
        self.tokens.list.get(at as usize).map_or(Word::None, |token| token.word())
    }

    #[inline]
    fn past_group(&self, open: u32) -> u32 {
        self.tokens.partner(open) + 1
    }

    fn expect(&self, at: u32, kind: Kind) -> Found<u32> {
        if self.kind(at) == kind { Ok(at + 1) } else { Err(at) }
    }

    /// A name that is no keyword. The words that are keywords only in some places are names here.
    fn name(&self, at: u32) -> Found<u32> {
        match self.kind(at) {
            Kind::RawIdent => Ok(at),
            Kind::Ident if is_free(self.word(at)) => Ok(at),
            _ => Err(at),
        }
    }

    /// The items from `at` to the end of the file or of the bracket around them. Returns the place of that end.
    fn all(&mut self, mut at: u32) -> Found<u32> {
        self.depth += 1;
        if self.depth > DEEPEST {
            return Err(at);
        }
        loop {
            match self.kind(at) {
                Kind::InnerLineDoc | Kind::InnerBlockDoc => at += 1,
                Kind::Pound if self.kind(at + 1) == Kind::Bang && self.kind(at + 2) == Kind::OpenBracket => {
                    at = self.past_group(at + 2);
                }
                _ => break,
            }
        }
        while !(self.kind(at).is_close() || self.kind(at) == Kind::Eof) {
            at = self.item(at)?;
        }
        self.depth -= 1;
        Ok(at)
    }

    /// Skips `#[…]` and documentation.
    fn past_attributes(&self, mut at: u32) -> u32 {
        loop {
            match self.kind(at) {
                Kind::OuterLineDoc | Kind::OuterBlockDoc => at += 1,
                Kind::Pound if self.kind(at + 1) == Kind::OpenBracket => at = self.past_group(at + 1),
                _ => return at,
            }
        }
    }

    /// Adds an item and returns the token behind it.
    fn item(&mut self, first: u32) -> Found<u32> {
        let start = self.past_attributes(first);
        let mut at = start + visibility(self.tokens, start);
        // `default` is a name before anything but another name, and `default as u8` starts an expression.
        if self.word(at) == Word::Default && self.kind(at + 1) == Kind::Ident && self.word(at + 1) != Word::As
            || self.word(at) == Word::Final
        {
            at += 1;
        }
        let slot = self.out.list.len();
        self.out.list.push(Item { kind: ItemKind::MacroCall, first, start, name: NONE, body: NONE, end: at, next: 0 });
        // What stopped in the middle does not stay in the list, and neither does what is inside of it.
        let (kind, name, body, end) = self.rest(at).inspect_err(|_| self.out.list.truncate(slot))?;
        let next = self.out.list.len() as u32;
        self.out.list[slot] = Item { kind, first, start, name, body, end, next };
        Ok(end)
    }

    /// What an item is, its name, its body, and the token behind it. `at` is behind attributes, visibility and `default`.
    fn rest(&mut self, at: u32) -> Found<(ItemKind, u32, u32, u32)> {
        // A macro can be called like a word that is a keyword only in some places. `use ::a;` and `impl !A for B {}` start
        // like calls and are none.
        let is_path = is_free(self.word(at))
            || matches!(self.word(at), Word::Crate | Word::SelfLower | Word::SelfUpper | Word::Super);
        if is_path && matches!(self.kind(at + 1), Kind::Bang | Kind::PathSep) {
            return self.macro_item(at);
        }
        match self.word(at) {
            Word::Use => Ok((ItemKind::Use, NONE, NONE, self.past_semicolon(at + 1)?)),
            Word::Mod => self.module(at),
            Word::Type => {
                let name = self.name(at + 1)?;
                Ok((ItemKind::TyAlias, name, NONE, self.past_semicolon(name + 1)?))
            }
            Word::Enum => {
                let name = self.name(at + 1)?;
                let body = self.head_end(name + 1);
                self.expect(body, Kind::OpenBrace)?;
                self.variants(body)?;
                Ok((ItemKind::Enum, name, body, self.past_group(body)))
            }
            Word::Struct => self.structure(at + 1),
            Word::Union if self.name(at + 1).is_ok() => {
                let body = self.head_end(at + 2);
                self.expect(body, Kind::OpenBrace)?;
                Ok((ItemKind::Union, at + 1, body, self.past_group(body)))
            }
            Word::Macro => {
                let name = self.name(at + 1)?;
                let body = if self.kind(name + 1) == Kind::OpenParen { self.past_group(name + 1) } else { name + 1 };
                self.expect(body, Kind::OpenBrace)?;
                Ok((ItemKind::MacroDef, name, body, self.past_group(body)))
            }
            Word::Const => self.constant(at),
            _ => self.qualified(at),
        }
    }

    /// An item that starts with `const`.
    fn constant(&mut self, at: u32) -> Found<(ItemKind, u32, u32, u32)> {
        if self.kind(at + 1) == Kind::OpenBrace {
            return Ok((ItemKind::ConstBlock, NONE, at + 1, self.past_group(at + 1)));
        }
        // `const auto: u8 = 1;` declares a constant called `auto`, and `const auto trait` starts a trait.
        let is_name = self.word(at + 1) == Word::Underscore || self.name(at + 1).is_ok();
        if is_name && self.kind(at + 2) != Kind::Ident {
            return Ok((ItemKind::Const, at + 1, NONE, self.past_semicolon(at + 2)?));
        }
        self.qualified(at)
    }

    /// An item that starts with qualifiers, such as `pub(crate) const unsafe extern "C" fn`, or with none.
    fn qualified(&mut self, start: u32) -> Found<(ItemKind, u32, u32, u32)> {
        let mut at = start;
        loop {
            match self.word(at) {
                Word::Const | Word::Async | Word::Unsafe | Word::Safe | Word::Gen | Word::Auto => at += 1,
                Word::Extern if self.word(at + 1) == Word::Crate => {
                    let mut name = at + 2;
                    if self.word(name + 1) == Word::As {
                        name += 2;
                    }
                    return Ok((ItemKind::ExternCrate, name, NONE, self.expect(name + 1, Kind::Semi)?));
                }
                Word::Extern => {
                    at += 1 + u32::from(matches!(self.kind(at + 1), Kind::Str | Kind::RawStr));
                    if self.kind(at) == Kind::OpenBrace {
                        return self.members(ItemKind::ForeignMod, NONE, at);
                    }
                }
                Word::Fn => {
                    let name = self.name(at + 1)?;
                    let end = self.head_end(name + 1);
                    return match self.kind(end) {
                        Kind::OpenBrace => Ok((ItemKind::Fn, name, end, self.past_group(end))),
                        Kind::Semi => Ok((ItemKind::Fn, name, NONE, end + 1)),
                        _ => Err(end),
                    };
                }
                Word::Static => {
                    let name = self.name(at + 1 + u32::from(self.word(at + 1) == Word::Mut))?;
                    return Ok((ItemKind::Static, name, NONE, self.past_semicolon(name + 1)?));
                }
                Word::Mod => return self.module(at),
                Word::Trait => {
                    let name = self.name(at + 1)?;
                    let end = self.head_end(name + 1);
                    if matches!(self.kind(end), Kind::Eq | Kind::Ge | Kind::ShrEq) {
                        return Ok((ItemKind::TraitAlias, name, NONE, self.past_semicolon(end + 1)?));
                    }
                    return self.members(ItemKind::Trait, name, end);
                }
                // `impl(crate) trait` restricts who may implement the trait.
                Word::Impl if self.kind(at + 1) == Kind::OpenParen && self.leads_to_trait(self.past_group(at + 1)) => {
                    at = self.past_group(at + 1);
                }
                Word::Impl => {
                    let end = self.head_end(at + 1);
                    return self.members(ItemKind::Impl, NONE, end);
                }
                _ if at == start => return self.macro_item(at),
                _ => return Err(at),
            }
        }
    }

    fn leads_to_trait(&self, mut at: u32) -> bool {
        while matches!(self.word(at), Word::Const | Word::Unsafe | Word::Auto) {
            at += 1;
        }
        self.word(at) == Word::Trait
    }

    fn module(&mut self, at: u32) -> Found<(ItemKind, u32, u32, u32)> {
        let name = self.name(at + 1)?;
        if self.kind(name + 1) == Kind::Semi {
            return Ok((ItemKind::Mod, name, NONE, name + 2));
        }
        let body = name + 1;
        let end = self.expect(body, Kind::OpenBrace)?;
        self.all(end)?;
        Ok((ItemKind::Mod, name, body, self.past_group(body)))
    }

    fn members(&mut self, kind: ItemKind, name: u32, body: u32) -> Found<(ItemKind, u32, u32, u32)> {
        let first = self.expect(body, Kind::OpenBrace)?;
        self.all(first)?;
        Ok((kind, name, body, self.past_group(body)))
    }

    /// A struct. `at` is behind the keyword.
    fn structure(&mut self, at: u32) -> Found<(ItemKind, u32, u32, u32)> {
        let name = self.name(at)?;
        let mut at = name + 1;
        if matches!(self.kind(at), Kind::Lt | Kind::Shl) {
            at = self.past_angles(at)?;
        }
        if self.kind(at) == Kind::OpenParen {
            return Ok((ItemKind::Struct, name, at, self.past_semicolon(self.past_group(at))?));
        }
        let end = self.head_end(at);
        match self.kind(end) {
            Kind::OpenBrace => Ok((ItemKind::Struct, name, end, self.past_group(end))),
            Kind::Semi => Ok((ItemKind::Struct, name, NONE, end + 1)),
            _ => Err(end),
        }
    }

    /// A macro call or the definition of a macro with `macro_rules!`.
    fn macro_item(&mut self, at: u32) -> Found<(ItemKind, u32, u32, u32)> {
        let is_rules = self.tokens.list[at as usize].hash() == Some(MACRO_RULES)
            && self.kind(at + 1) == Kind::Bang
            && matches!(self.kind(at + 2), Kind::Ident | Kind::RawIdent)
            && self.tokens.text(self.text, at) == "macro_rules";
        let (kind, name, body) = if is_rules {
            (ItemKind::MacroRules, self.name(at + 2)?, at + 3)
        } else {
            let mut end = at + u32::from(self.kind(at) == Kind::PathSep);
            loop {
                if !matches!(self.kind(end), Kind::Ident | Kind::RawIdent) {
                    return Err(end);
                }
                end += 1;
                if self.kind(end) != Kind::PathSep {
                    break;
                }
                end += 1;
            }
            (ItemKind::MacroCall, NONE, self.expect(end, Kind::Bang)?)
        };
        let end = match self.kind(body) {
            Kind::OpenBrace => self.past_group(body),
            Kind::OpenParen | Kind::OpenBracket => self.expect(self.past_group(body), Kind::Semi)?,
            _ => return Err(body),
        };
        Ok((kind, name, body, end))
    }

    /// The variants of the enum whose body opens at `body`.
    fn variants(&mut self, body: u32) -> Found<()> {
        let close = self.tokens.partner(body);
        let mut at = body + 1;
        while at < close {
            let first = at;
            let start = self.past_attributes(first);
            let name = start + visibility(self.tokens, start);
            if self.word(name) != Word::Underscore {
                self.name(name)?;
            }
            at = name + 1;
            let mut fields = NONE;
            if matches!(self.kind(at), Kind::OpenBrace | Kind::OpenParen) {
                fields = at;
                at = self.past_group(at);
            }
            if self.kind(at) == Kind::Eq {
                at = self.expression_end(at + 1)?;
            }
            let next = self.out.list.len() as u32 + 1;
            self.out.list.push(Item { kind: ItemKind::Variant, first, start, name, body: fields, end: at, next });
            if at < close {
                at = self.expect(at, Kind::Comma)?;
            }
        }
        Ok(())
    }

    /// The token behind the next `;` that is in no bracket.
    fn past_semicolon(&self, mut at: u32) -> Found<u32> {
        loop {
            match self.kind(at) {
                Kind::Semi => return Ok(at + 1),
                kind if kind.is_open() => at = self.past_group(at),
                kind if kind.is_close() || kind == Kind::Eof => return Err(at),
                _ => at += 1,
            }
        }
    }

    /// Where the head of an item ends: at the next `{`, `;` or `=` that is in no bracket and not between `<` and `>`.
    ///
    /// No type or bound has a brace outside of these, and between them no `<` is a comparison.
    fn head_end(&self, mut at: u32) -> u32 {
        let mut angles = 0;
        loop {
            match self.kind(at) {
                Kind::OpenBrace | Kind::Eq if angles <= 0 => return at,
                Kind::Semi | Kind::Eof => return at,
                kind if kind.is_open() => {
                    at = self.past_group(at);
                    continue;
                }
                kind if kind.is_close() => return at,
                Kind::Lt | Kind::LArrow => angles += 1,
                Kind::Shl => angles += 2,
                Kind::Gt => angles -= 1,
                Kind::Shr => angles -= 2,
                // `trait A<T>= B<T>;`.
                kind @ (Kind::Ge | Kind::ShrEq) => {
                    angles -= if kind == Kind::Ge { 1 } else { 2 };
                    if angles <= 0 {
                        return at;
                    }
                }
                _ => {}
            }
            at += 1;
        }
    }

    /// The token behind the `>` that belongs to the `<` at `at`.
    fn past_angles(&self, mut at: u32) -> Found<u32> {
        let mut angles = 0;
        loop {
            match self.kind(at) {
                Kind::Lt | Kind::LArrow => angles += 1,
                Kind::Shl => angles += 2,
                Kind::Gt => angles -= 1,
                Kind::Shr => angles -= 2,
                Kind::Semi | Kind::Eof => return Err(at),
                kind if kind.is_close() => return Err(at),
                kind if kind.is_open() => {
                    at = self.past_group(at);
                    continue;
                }
                _ => {}
            }
            at += 1;
            if angles <= 0 {
                return if angles == 0 { Ok(at) } else { Err(at - 1) };
            }
        }
    }

    /// The end of an expression in a list, which is the next `,` outside of all brackets, or the end of the list.
    fn expression_end(&self, mut at: u32) -> Found<u32> {
        // Whether a value stands before this token, so that `<` compares. In `a as B<C, D>` it does not.
        let (mut is_value, mut is_type) = (false, false);
        loop {
            match self.kind(at) {
                Kind::Comma | Kind::Eof => return Ok(at),
                kind if kind.is_close() => return Ok(at),
                kind if kind.is_open() => {
                    at = self.past_group(at);
                    (is_value, is_type) = (true, false);
                }
                Kind::Lt | Kind::Shl if !is_value || is_type => {
                    at = self.past_angles(at)?;
                    (is_value, is_type) = (true, false);
                }
                Kind::Ident | Kind::RawIdent => {
                    is_type = self.word(at) == Word::As || is_type;
                    is_value = self.word(at) != Word::As;
                    at += 1;
                }
                kind => {
                    is_type &= kind == Kind::PathSep;
                    is_value = kind.is_literal();
                    at += 1;
                }
            }
        }
    }
}

/// Whether this word can be a name in some edition. rustc says no more than that here either: that `async` is a keyword from
/// 2018 on it reports as an error.
fn is_free(word: Word) -> bool {
    matches!(
        word,
        Word::None
            | Word::Unicode
            | Word::Async
            | Word::Auto
            | Word::Await
            | Word::Default
            | Word::Dyn
            | Word::Gen
            | Word::Raw
            | Word::Reuse
            | Word::Safe
            | Word::Try
            | Word::Union
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lex::{Edition, lex};

    /// One line for each item: its depth, kind, name, body and whether it is public.
    fn outline(source: &str) -> Result<String, String> {
        let text = Text::from_str(source);
        let tokens = lex(&text, Edition::E2024);
        assert_eq!(tokens.faults, [], "{source}");
        let items = items(&text, &tokens);
        if let Some(fault) = items.fault {
            return Err(text.as_str()[fault.at as usize..].to_owned());
        }
        let mut out = String::new();
        let mut open: Vec<u32> = Vec::new();
        for (place, item) in items.list.iter().enumerate() {
            while open.last().is_some_and(|&next| next as usize <= place) {
                open.pop();
            }
            let show = |token: u32| if token == NONE { "-" } else { tokens.text(&text, token) };
            let visible = if visibility(&tokens, item.start) > 0 { " pub" } else { "" };
            out += &format!(
                "{}{:?} {} {}{visible}\n",
                " ".repeat(open.len()),
                item.kind,
                show(item.name),
                show(item.body)
            );
            open.push(item.next);
        }
        Ok(out)
    }

    #[test]
    fn every_kind_is_found() {
        let source = r#"
            #![allow(x)] //! inner
            extern crate a; extern crate self as b;
            /// doc
            #[c(d)] pub use e::{f, g::*};
            pub(crate) static mut H: [u8; { 1; 2 }] = [1; 2];
            const _: () = { fn hidden() {} };
            const I: fn() -> Vec<u8> = || { x };
            pub(in crate::j) const unsafe extern "C" fn k<const N: usize = { 3 }>(l: M<{ N }>) -> <A<{ 1 }> as B>::C where [(); { N }]: { fn hidden() {} }
            mod n; mod o { #![p] pub mod q { struct R; } }
            unsafe extern "C" { safe fn s(t: u8, ...); static U: u8; type V; }
            type W<X> = Y<X> where X: Z;
            enum Aa<T> where T: Bb { Cc, #[d] Dd(u8, T) = 1 << 3, Ee { f: T } = f::<u8, u16>() as Gg<Hh, Ii>, Jj = <A as B>::C }
            struct Kk<T: Ll<u8>>(pub (u8), T) where T: Mm<{ 1 }>;
            struct Nn<T> where T: Fn(u8) -> [u8; { 2 }] { o: T }
            union Pp { q: u8 }
            pub unsafe auto trait Rr<T>: Ss<T> { const Tt: u8; type Uu: Vv<Ww = u8>; fn xx(&self); x!(y); }
            trait Yy<T>= Zz<T>;
            impl<T> !Send for Foo<{ 3 }> {}
            default impl<'a, T: 'a> const Bar<T> for &'a [T] where T: Baz { default fn a() {} pub const B: u8 = 1; }
            macro_rules! mac { () => { struct Hidden; } }
            macro_rules! mac2 ( () => {} );
            pub macro def($a:tt) { struct Hidden; }
            a::b! { struct Hidden; }
            c![d];
            ::e::f!();
        "#;
        let wanted = "ExternCrate a -\nExternCrate b -\nUse - - pub\nStatic H - pub\nConst _ -\nConst I -\nFn k { pub\n\
            Mod n -\nMod o {\n Mod q { pub\n  Struct R -\nForeignMod - {\n Fn s -\n Static U -\n TyAlias V -\nTyAlias W -\n\
            Enum Aa {\n Variant Cc -\n Variant Dd (\n Variant Ee {\n Variant Jj -\nStruct Kk (\nStruct Nn {\nUnion Pp {\n\
            Trait Rr { pub\n Const Tt -\n TyAlias Uu -\n Fn xx -\n MacroCall - (\nTraitAlias Yy -\nImpl - {\nImpl - {\n \
            Fn a {\n Const B - pub\nMacroRules mac {\nMacroRules mac2 (\nMacroDef def { pub\nMacroCall - {\nMacroCall - [\n\
            MacroCall - (\n";
        assert_eq!(outline(source).unwrap(), wanted);
    }

    #[test]
    fn words_that_are_names_in_other_places() {
        let source =
            "union! {} auto::x! {} default! {} const auto: u8 = 1; const default: u8 = 2; fn union() {} mod raw {}
            union union { a: u8 } struct safe; safe fn a(); const safe: A = 1;";
        let wanted = "MacroCall - {\nMacroCall - {\nMacroCall - {\nConst auto -\nConst default -\nFn union {\nMod raw {\n\
            Union union {\nStruct safe -\nFn a -\nConst safe -\n";
        assert_eq!(outline(source).unwrap(), wanted);
    }

    #[test]
    fn a_path_from_the_root_is_no_macro_call() {
        let source =
            "use ::a::b; pub use ::{c, d}; use crate::e; crate::f! {} self::g!(); super::h![]; const A: ::b::C = 1;
            impl ::a::B for ::c::D {} impl<T> !::a::B for T {} type E = ::f::G; fn i() -> ::j::K;";
        let wanted = "Use - -\nUse - - pub\nUse - -\nMacroCall - {\nMacroCall - (\nMacroCall - [\nConst A -\nImpl - {\n\
            Impl - {\nTyAlias E -\nFn i -\n";
        assert_eq!(outline(source).unwrap(), wanted);
        assert_eq!(outline("struct::a! {}").unwrap_err(), "::a! {}");
    }

    #[test]
    fn restricted_traits_and_inherent_impls_differ() {
        let source = "impl(crate) trait A {} impl(in a::b) unsafe trait B {} impl (u8, u8) {} impl (A) {} impl ! {}";
        assert_eq!(outline(source).unwrap(), "Trait A {\nTrait B {\nImpl - {\nImpl - {\nImpl - {\n");
    }

    #[test]
    fn what_is_no_item_is_a_fault() {
        for (source, rest) in [
            ("struct A; let x = 1;", "x = 1;"),
            ("fn a() {} ;", ";"),
            ("a!()", ""),
            ("a!{};", ";"),
            ("fn fn() {}", "fn() {}"),
            ("mod a { struct }", "}"),
            ("enum A { B C }", "C }"),
            ("#[a]", ""),
            ("const fn", ""),
            ("struct A<T {}", ""),
        ] {
            assert_eq!(outline(source).unwrap_err(), rest, "{source}");
        }
        assert!(outline(&format!("{}{}", "mod a {".repeat(5000), "}".repeat(5000))).is_err());
    }

    #[test]
    fn a_fault_leaves_no_half_item() {
        for (source, whole) in [
            ("[1, 2]", 0),
            ("a::b", 0),
            ("fn a() {} mod b { fn c() {} struct }", 1),
            ("mod a { fn b() {} } enum C { D, E F }", 2),
            ("fn a() {} trait B { fn c(); let }", 1),
        ] {
            let text = Text::from_str(source);
            let tokens = lex(&text, Edition::E2024);
            let found = items(&text, &tokens);
            assert!(found.fault.is_some(), "{source}");
            assert_eq!(found.list.len(), whole, "{source}");
            for (n, item) in found.list.iter().enumerate() {
                assert!(item.first < item.end && item.next as usize > n && item.next as usize <= whole, "{source}");
            }
        }
    }
}
