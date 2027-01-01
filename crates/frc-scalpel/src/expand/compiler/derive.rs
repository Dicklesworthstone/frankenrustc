//! The `impl`s of the standard derives (`SCL.06`).
//!
//! An `impl` is written as Rust and then parsed like what any other macro makes. Names, bounds and types of fields are
//! copied from the type, so they still belong to who wrote them, and all else belongs to the macro. Attributes that only say
//! something to lints, documentation or LLVM are not written yet.
//!
//! No derive declares a name, so all of them are written at the end.
//!
//! Bounds, the order of fields and what is compared first are as in these files at 6f5af70d5 (MIT or Apache-2.0):
//! `rustc_builtin_macros/src/deriving/mod.rs`, `rustc_builtin_macros/src/deriving/generic/mod.rs`,
//! `rustc_builtin_macros/src/deriving/clone.rs`, `rustc_builtin_macros/src/deriving/copy.rs`,
//! `rustc_builtin_macros/src/deriving/debug.rs`, `rustc_builtin_macros/src/deriving/default.rs`,
//! `rustc_builtin_macros/src/deriving/eq.rs`, `rustc_builtin_macros/src/deriving/hash.rs`,
//! `rustc_builtin_macros/src/deriving/ord.rs`, `rustc_builtin_macros/src/deriving/partial_eq.rs` and
//! `rustc_builtin_macros/src/deriving/partial_ord.rs`.

use std::collections::HashSet;
use std::fmt::Write;
use std::ops::Range;

use super::super::rounds::{Raw, Writer, cut};
use super::super::{Crate, Left, Open, Others};
use super::Written;
use crate::crew::{Crew, each};
use crate::lex::{Edition, lex};
use crate::macros::bare;
use crate::parse::{Parsed, Slot, Stop, Why, meta};
use crate::piece::{Call, Called, Input, Walk};
use crate::text::Text;
use crate::token::{Kind, Token, View, Word};
use crate::tree::{GLOBAL, NAMED, NodeKind, OF_TRAIT, SECOND, SEGMENTS, TUPLE, TYPED, parts};

/// A trait whose `impl` is written here.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(in crate::expand) enum Trait {
    Clone,
    Copy,
    Debug,
    Default,
    Eq,
    Hash,
    Ord,
    PartialEq,
    PartialOrd,
}

impl Trait {
    pub(super) fn of(name: &str) -> Option<Trait> {
        Some(match name {
            "Clone" => Trait::Clone,
            "Copy" => Trait::Copy,
            "Debug" => Trait::Debug,
            "Default" => Trait::Default,
            "Eq" => Trait::Eq,
            "Hash" => Trait::Hash,
            "Ord" => Trait::Ord,
            "PartialEq" => Trait::PartialEq,
            "PartialOrd" => Trait::PartialOrd,
            _ => return None,
        })
    }
}

/// Whether Scalpel writes what the derive of the compiler with this name makes.
pub fn writes(derive: &str) -> bool {
    Trait::of(derive).is_some()
}

/// What `#[derive(…)]` says about all that is in its brackets, and in those of the ones around it.
#[derive(Clone, Copy, Default, Debug)]
pub(in crate::expand) struct Derives {
    pub has_copy: bool,
    pub has_ord: bool,
    /// It is `#[derive_const(…)]`.
    pub is_const: bool,
}

/// An `impl` that is still to be written.
pub(in crate::expand) struct Derive {
    pub open: Open,
    pub what: Trait,
    pub with: Derives,
}

/// Some tokens of the text with the type. The last one can be a part of a longer sign: then so many `>` of it belong here.
#[derive(Clone, Copy)]
struct Part {
    from: u32,
    to: u32,
    signs: u32,
}

impl Part {
    fn is_empty(self) -> bool {
        self.from == self.to && self.signs == 0
    }
}

/// The type as rustc gives it to a derive: without what a condition takes away.
struct Type<'t> {
    on: Input<'t>,
    kind: NodeKind,
    name: u32,
    is_packed: bool,
    params: Vec<Param>,
    /// What stands behind `where`.
    predicates: Option<Part>,
    /// Those of an enum. Anything else is one variant with the name of the type.
    variants: Vec<Variant>,
    /// `#[allow(…)]` and the like, which count for the `impl` too.
    lints: Vec<Part>,
}

struct Param {
    kind: NodeKind,
    name: u32,
    /// The bounds of a type. For others, all up to the default.
    says: Option<Part>,
}

struct Variant {
    name: u32,
    shape: Shape,
    fields: Vec<Field>,
    is_default: bool,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Shape {
    Named,
    Tuple,
    Unit,
}

struct Field {
    /// The number in a tuple is the place in the list.
    name: Option<u32>,
    node: usize,
    ty: Part,
}

fn stop<T>(token: u32) -> Parsed<T> {
    Err(Stop { why: Why::Unknown, token })
}

fn starts_angle(kind: Kind) -> bool {
    matches!(kind, Kind::Lt | Kind::Shl | Kind::LArrow)
}

/// Where the bracket `<` ends that opens here, and how many signs of that token belong to it if it has more.
fn angle(tokens: View, open: u32) -> Parsed<(u32, u32)> {
    let (mut at, mut depth) = (open, 0);
    loop {
        let kind = tokens.list[at as usize].kind;
        let (closes, has_more) = match kind {
            Kind::Lt | Kind::LArrow => {
                depth += 1;
                (0, false)
            }
            Kind::Shl => {
                depth += 2;
                (0, false)
            }
            Kind::Gt => (1, false),
            Kind::Shr => (2, false),
            Kind::Ge => (1, true),
            Kind::ShrEq => (2, true),
            Kind::Eof | Kind::Semi => return stop(at),
            _ if kind.is_open() || kind == Kind::OpenGroup => {
                at = tokens.partner(at);
                (0, false)
            }
            _ if kind.is_close() || kind == Kind::CloseGroup => return stop(at),
            _ => (0, false),
        };
        if closes >= depth {
            return Ok((at, if closes == depth && !has_more { 0 } else { depth }));
        }
        if closes > 0 && has_more {
            return stop(at);
        }
        depth -= closes;
        at += 1;
    }
}

/// The tokens from here to the end of a type or of bounds, or of all predicates.
fn part(tokens: View, from: u32, has_commas: bool) -> Parsed<Part> {
    let mut at = from;
    loop {
        let token = tokens.list[at as usize];
        let kind = token.kind;
        if starts_angle(kind) {
            let (close, signs) = angle(tokens, at)?;
            if signs > 0 {
                return Ok(Part { from, to: close, signs });
            }
            at = close;
        } else if matches!(kind, Kind::OpenParen | Kind::OpenBracket | Kind::OpenGroup) {
            at = tokens.partner(at);
        } else if matches!(kind, Kind::OpenBrace | Kind::Semi | Kind::Eq | Kind::Eof | Kind::CloseGroup)
            || matches!(kind, Kind::Gt | Kind::Shr | Kind::Ge | Kind::ShrEq)
            || kind.is_close()
            || kind == Kind::Comma && !has_commas
            || token.is(Word::Where)
        {
            return Ok(Part { from, to: at, signs: 0 });
        }
        at += 1;
    }
}

/// The tokens of a path that is a type.
fn path(tokens: View, from: u32) -> Parsed<Part> {
    let kind = |at: u32| tokens.list[at as usize].kind;
    let mut at = if starts_angle(kind(from)) { from } else { from + 1 };
    loop {
        if kind(at) == Kind::PathSep && starts_angle(kind(at + 1)) {
            at += 1;
        }
        if starts_angle(kind(at)) {
            let (close, signs) = angle(tokens, at)?;
            if signs > 0 {
                return Ok(Part { from, to: close, signs });
            }
            at = close + 1;
        }
        match kind(at) {
            Kind::PathSep => at += 2,
            Kind::OpenParen => return stop(at),
            _ => return Ok(Part { from, to: at, signs: 0 }),
        }
    }
}

impl<'t> Type<'t> {
    fn read(walk: &mut Walk, on: &Input<'t>, node: usize) -> Parsed<Type<'t>> {
        let kind = on.nodes[node].kind;
        let own = walk.attributes_of(on, node)?.unwrap_or_default();
        let mut is_packed = false;
        for group in own.iter().filter(|one| one.name == "repr").filter_map(|one| one.group) {
            // The edition only changes which words are names.
            let words = meta::hints(on.tokens, Edition::E2024, group)?;
            is_packed |= words.iter().any(|&(word, _)| bare(on.tokens.text(word)) == "packed");
        }
        let is_lint = |name: &str| matches!(name, "allow" | "warn" | "deny" | "forbid" | "stable" | "unstable");
        let lints = own.iter().filter(|one| is_lint(&one.name) && one.group.is_some());
        let mut of = Type {
            on: *on,
            kind,
            name: on.nodes[node].token,
            is_packed,
            params: Vec::new(),
            predicates: None,
            variants: Vec::new(),
            lints: lints.map(|one| Part { from: one.tokens.start, to: one.tokens.end, signs: 0 }).collect(),
        };
        let shape = if kind == NodeKind::Union { Shape::Named } else { Shape::of(on, node) };
        let mut fields = Vec::new();
        for child in parts(on.nodes, node) {
            match on.nodes[child].kind {
                NodeKind::Generics => of.read_params(walk, child)?,
                NodeKind::Where => of.predicates = Some(part(on.tokens, on.nodes[child].token + 1, true)?),
                NodeKind::Variant => {
                    let Some(says) = walk.attributes_of(on, child)? else { continue };
                    let defaults: Vec<_> = says.iter().filter(|one| one.name == "default").collect();
                    let is_default = match defaults[..] {
                        [] => false,
                        [one] if one.is_word && says.iter().all(|one| one.name != "non_exhaustive") => true,
                        [one, ..] => return stop(one.tokens.start),
                    };
                    let (name, shape) = (on.nodes[child].token, Shape::of(on, child));
                    let mut fields = Vec::new();
                    for field in parts(on.nodes, child).filter(|&part| on.nodes[part].kind == NodeKind::Field) {
                        fields.extend(Field::read(walk, on, field, shape)?);
                    }
                    of.variants.push(Variant { name, shape, fields, is_default });
                }
                NodeKind::Field => fields.extend(Field::read(walk, on, child, shape)?),
                _ => {}
            }
        }
        if kind != NodeKind::Enum {
            of.variants.push(Variant { name: of.name, shape, fields, is_default: false });
        }
        Ok(of)
    }

    fn read_params(&mut self, walk: &mut Walk, generics: usize) -> Parsed<()> {
        let on = self.on;
        for param in parts(on.nodes, generics) {
            if walk.attributes_of(&on, param)?.is_none() {
                continue;
            }
            let (kind, name) = (on.nodes[param].kind, on.nodes[param].token);
            let says = match kind {
                NodeKind::TypeParam if on.tokens.list[name as usize + 1].kind != Kind::Colon => None,
                NodeKind::TypeParam => Some(part(on.tokens, name + 2, false)?),
                _ => Some(part(on.tokens, name, false)?),
            };
            self.params.push(Param { kind, name, says });
        }
        Ok(())
    }

    fn has_type_params(&self) -> bool {
        self.params.iter().any(|param| param.kind == NodeKind::TypeParam)
    }

    fn text(&self, token: u32) -> &'t str {
        bare(self.on.tokens.text(token))
    }

    fn fields(&self) -> impl Iterator<Item = &Field> {
        self.variants.iter().flat_map(|variant| &variant.fields)
    }

    fn has_no_fields(&self) -> bool {
        self.variants.iter().all(|variant| variant.fields.is_empty())
    }

    /// The name that a type is, if it is nothing else.
    fn simple_name(&self, node: usize) -> Option<&'t str> {
        let path = self.on.nodes[node];
        let is_simple = path.kind == NodeKind::Path && path.count == 1 && path.size == 1;
        (is_simple && !path.has(GLOBAL | SEGMENTS)).then(|| self.text(path.token))
    }

    /// Whether a field is compared before the others. rustc looks at nothing but the name of the type.
    fn is_scalar(&self, field: &Field) -> bool {
        let on = &self.on;
        let mut node = field.node;
        while matches!(on.nodes[node].kind, NodeKind::RefType | NodeKind::PtrType) {
            node = parts(on.nodes, node).last().unwrap_or(node);
        }
        if on.nodes[node].kind == NodeKind::TupleType {
            return on.nodes[node].size == 1;
        }
        matches!(
            self.simple_name(node).unwrap_or_default(),
            "i8" | "i16"
                | "i32"
                | "i64"
                | "i128"
                | "u8"
                | "u16"
                | "u32"
                | "u64"
                | "u128"
                | "f16"
                | "f32"
                | "f64"
                | "f128"
                | "char"
                | "bool"
        )
    }

    /// Whether the variants are compared before what is in them.
    fn compares_variants_first(&self) -> bool {
        if self.kind != NodeKind::Enum {
            return true;
        }
        let with_fields: Vec<usize> =
            self.variants.iter().enumerate().filter(|(_, one)| !one.fields.is_empty()).map(|(at, _)| at).collect();
        match with_fields.len() {
            0 => true,
            1..=2 => false,
            _ => with_fields.windows(2).any(|pair| pair[1] - pair[0] > 2),
        }
    }

    // Types of fields that start with a parameter, such as `T::Item`.

    /// Adds these to the list, each with the lifetimes of the `for<…>` around it.
    fn projections(&self, node: usize, binders: &mut Vec<Part>, found: &mut Vec<(Vec<Part>, Part)>) -> Parsed<()> {
        let on = &self.on;
        let (kind, token) = (on.nodes[node].kind, on.nodes[node].token);
        let all: Vec<usize> = parts(on.nodes, node).collect();
        let before = binders.len();
        match kind {
            NodeKind::Path | NodeKind::QPath => {
                let (first, is_alone) = self.first_name(node);
                let is_param =
                    |param: &Param| param.kind == NodeKind::TypeParam && first == Some(self.text(param.name));
                if !is_alone && self.params.iter().any(is_param) {
                    if on.nodes[node].has(SECOND) {
                        return stop(token);
                    }
                    found.push((binders.clone(), path(on.tokens, token)?));
                }
                return self.in_path(node, binders, found);
            }
            NodeKind::MacroCall | NodeKind::Internal | NodeKind::Closure | NodeKind::LetStatement => {
                // rustc wants no calls there, and the others can have types in them that nobody looks at here.
                return stop(token);
            }
            NodeKind::FnType | NodeKind::TraitBound => {
                for &binder in all.iter().filter(|&&part| on.nodes[part].kind == NodeKind::Binder) {
                    let inside = part(on.tokens, on.nodes[binder].token + 2, true)?;
                    if !inside.is_empty() {
                        binders.push(inside);
                    }
                }
                for &child in &all {
                    match on.nodes[child].kind {
                        NodeKind::Binder | NodeKind::Abi => {}
                        NodeKind::Path if kind == NodeKind::TraitBound => self.in_path(child, binders, found)?,
                        _ => self.projections(child, binders, found)?,
                    }
                }
                binders.truncate(before);
            }
            NodeKind::Param => {
                if let Some(&ty) = all.last().filter(|_| on.nodes[node].has(TYPED)) {
                    self.projections(ty, binders, found)?;
                }
            }
            NodeKind::ArrayType => {
                self.projections(all[0], binders, found)?;
                all[1..].iter().try_for_each(|&length| self.in_value(length, binders, found))?;
            }
            NodeKind::ConstArg => all.iter().try_for_each(|&value| self.in_value(value, binders, found))?,
            NodeKind::Binder | NodeKind::Lifetime => {}
            _ => all.iter().try_for_each(|&child| self.projections(child, binders, found))?,
        }
        Ok(())
    }

    /// The types in a path.
    fn in_path(&self, node: usize, binders: &mut Vec<Part>, found: &mut Vec<(Vec<Part>, Part)>) -> Parsed<()> {
        let on = &self.on;
        for child in parts(on.nodes, node) {
            match on.nodes[child].kind {
                // In `<a as b>::c`, only `a` is a type.
                NodeKind::Path if Some(child) != parts(on.nodes, node).next() => self.in_path(child, binders, found)?,
                NodeKind::Segment => self.in_path(child, binders, found)?,
                _ => self.projections(child, binders, found)?,
            }
        }
        Ok(())
    }

    /// The types in an expression.
    fn in_value(&self, node: usize, binders: &mut Vec<Part>, found: &mut Vec<(Vec<Part>, Part)>) -> Parsed<()> {
        let on = &self.on;
        match on.nodes[node].kind {
            NodeKind::Path | NodeKind::QPath => self.in_path(node, binders, found),
            NodeKind::MacroCall | NodeKind::Internal | NodeKind::Closure | NodeKind::LetStatement => {
                stop(on.nodes[node].token)
            }
            kind if kind.is_item() => stop(on.nodes[node].token),
            NodeKind::Cast => {
                let all: Vec<usize> = parts(on.nodes, node).collect();
                self.in_value(all[0], binders, found)?;
                self.projections(all[1], binders, found)
            }
            _ => parts(on.nodes, node).try_for_each(|child| self.in_value(child, binders, found)),
        }
    }

    /// The first name of a path behind the `>` of `<a as b>`, and whether the type is nothing but that.
    fn first_name(&self, node: usize) -> (Option<&'t str>, bool) {
        let on = &self.on;
        let path = on.nodes[node];
        if path.kind == NodeKind::QPath {
            let (first, is_alone) = parts(on.nodes, node).nth(1).map_or((None, false), |path| self.first_name(path));
            return (first, is_alone && !path.has(OF_TRAIT));
        }
        if path.has(GLOBAL) {
            return (None, false);
        }
        let count = if path.has(SEGMENTS) { parts(on.nodes, node).count() } else { path.count as usize };
        (Some(self.text(path.token)), count == 1)
    }
}

impl Shape {
    fn of(on: &Input, node: usize) -> Shape {
        match on.nodes[node] {
            node if node.has(NAMED) => Shape::Named,
            node if node.has(TUPLE) => Shape::Tuple,
            _ => Shape::Unit,
        }
    }
}

impl Field {
    /// `None` if a condition takes it away.
    fn read(walk: &mut Walk, on: &Input, node: usize, of: Shape) -> Parsed<Option<Field>> {
        if walk.attributes_of(on, node)?.is_none() {
            return Ok(None);
        }
        let is_type = |&part: &usize| !matches!(on.nodes[part].kind, NodeKind::Visibility | NodeKind::Restriction);
        let mut all = parts(on.nodes, node).filter(is_type);
        let token = on.nodes[node].token;
        let (Some(ty), None) = (all.next(), all.next()) else {
            // It has a value by default.
            return stop(token);
        };
        let kind = |at: u32| on.tokens.list[at as usize].kind;
        let is_named = of == Shape::Named;
        let mut from = if is_named { token + 2 } else { token };
        while !is_named && from > 0 && kind(from - 1) == Kind::OpenGroup {
            from -= 1;
        }
        let ty_tokens = part(on.tokens, from, false)?;
        Ok(Some(Field { name: is_named.then_some(token), node: ty, ty: ty_tokens }))
    }
}

/// What is written in front of the methods.
struct Head {
    path: &'static str,
    /// What a parameter has to be in addition, and whether it has to have the trait itself.
    also: Option<&'static str>,
    is_bound: bool,
    /// Whether that includes `Copy` if the type is packed.
    wants_copy: bool,
    is_unsafe: bool,
    is_const: bool,
}

impl Head {
    fn of(path: &'static str, derives: Derives) -> Head {
        let is_const = derives.is_const;
        Head { path, also: None, is_bound: true, wants_copy: true, is_unsafe: false, is_const }
    }

    fn bounds(&self, is_packed: bool) -> String {
        let copy = (is_packed && self.wants_copy).then_some("$crate::marker::Copy");
        let all = self.also.into_iter().chain(self.is_bound.then_some(self.path)).chain(copy);
        let how = if self.is_const { "[const] " } else { "" };
        all.map(|path| format!("{how}{path}")).collect::<Vec<_>>().join(" + ")
    }
}

/// How a method goes over the variants of an enum.
#[derive(Clone, Copy)]
struct How<'a> {
    /// Whether it also gets `other`.
    is_pair: bool,
    /// Whether it asks for the discriminants, so that variants without fields need no arms.
    asks_first: bool,
    /// What it does with the fields of one variant. The flag says that this is the value of an arm.
    each: &'a dyn Fn(&mut Code, &Variant, bool),
    /// What it does with the discriminants, and with the `match` behind that if there is one.
    first: &'a dyn Fn(&mut Code, Option<How>),
}

/// Rust with `$crate`. Each other `$` stands for one of the parts.
struct Code<'a, 't> {
    of: &'a Type<'t>,
    text: String,
    parts: Vec<Part>,
}

const EQUAL: &str = "$crate::cmp::Ordering::Equal";
const SOME_EQUAL: &str = "$crate::option::Option::Some($crate::cmp::Ordering::Equal)";

/// The last variant that [`Code::matches`] writes, with something else as its value.
type Last<'a> = Option<&'a dyn Fn(&mut Code)>;

impl Code<'_, '_> {
    fn say(&mut self, text: &str) {
        self.text.push_str(text);
    }

    fn part(&mut self, part: Part) {
        self.say("$ ");
        self.parts.push(part);
    }

    fn word(&mut self, token: u32) {
        self.part(Part { from: token, to: token + 1, signs: 0 });
    }

    /// `f(…)` around some values.
    fn all<T>(&mut self, all: impl IntoIterator<Item = T>, mut each: impl FnMut(&mut Self, usize, T)) {
        for (at, one) in all.into_iter().enumerate() {
            each(self, at, one);
            self.say(", ");
        }
    }

    /// `impl<…> path for type<…> where … {`.
    fn head(&mut self, head: &Head) -> Parsed<()> {
        let of = self.of;
        for &lint in &of.lints {
            self.say("#[");
            self.part(lint);
            self.say("] ");
        }
        self.say(if head.is_const { "const " } else { "" });
        self.say(if head.is_unsafe { "unsafe impl" } else { "impl" });
        let bounds = head.bounds(of.is_packed);
        if !of.params.is_empty() {
            self.say("<");
            self.all(&of.params, |this, _, param| {
                if param.kind != NodeKind::TypeParam {
                    this.say(if param.kind == NodeKind::ConstParam { "const " } else { "" });
                    return param.says.into_iter().for_each(|says| this.part(says));
                }
                this.word(param.name);
                let says = param.says.filter(|says| !says.is_empty());
                this.say(if bounds.is_empty() && says.is_none() { "" } else { ": " });
                this.say(&bounds);
                if let Some(says) = says {
                    this.say(if bounds.is_empty() { "" } else { " + " });
                    this.part(says);
                }
            });
            self.say(">");
        }
        self.say(" ");
        self.say(head.path);
        self.say(" for ");
        self.word(of.name);
        if !of.params.is_empty() {
            self.say("<");
            self.all(&of.params, |this, _, param| this.word(param.name));
            self.say(">");
        }
        self.say(" where ");
        if let Some(predicates) = of.predicates.filter(|predicates| !predicates.is_empty()) {
            self.part(predicates);
            let has_end = of.on.tokens.list[predicates.to as usize - 1].kind == Kind::Comma;
            self.say(if has_end && predicates.signs == 0 { "" } else { ", " });
        }
        if of.has_type_params() && !bounds.is_empty() {
            let mut found = Vec::new();
            of.fields().try_for_each(|field| of.projections(field.node, &mut Vec::new(), &mut found))?;
            for (binders, ty) in found {
                if !binders.is_empty() {
                    self.say("for<");
                    self.all(binders, |this, _, binder| this.part(binder));
                    self.say("> ");
                }
                self.part(ty);
                self.say(": ");
                self.say(&bounds);
                self.say(", ");
            }
        } else if of.has_type_params() {
            // rustc looks for calls there in any case.
            of.fields().try_for_each(|field| of.projections(field.node, &mut Vec::new(), &mut Vec::new()))?;
        }
        self.say("{ ");
        Ok(())
    }

    // The parts of methods.

    /// A field of `self` or `other`, with `&` in front if it is asked for. In an enum it is bound already.
    fn field(&mut self, is_other: bool, at: usize, field: &Field, is_borrowed: bool) {
        if self.of.kind == NodeKind::Enum {
            _ = write!(self.text, "{}_{at} ", if is_other { "__arg1" } else { "__self" });
            return;
        }
        // What is packed may have no address, so it is copied first.
        let [before, behind] = match (self.of.is_packed, is_borrowed) {
            (false, true) => ["&", ""],
            (false, false) => ["", ""],
            (true, true) => ["&{ ", "}"],
            (true, false) => ["({ ", "})"],
        };
        self.say(before);
        self.say(if is_other { "other." } else { "self." });
        match field.name {
            Some(name) => self.word(name),
            None => _ = write!(self.text, "{at} "),
        }
        self.say(behind);
    }

    /// A value or pattern of this variant. `each` writes one for each field.
    fn variant(&mut self, variant: &Variant, mut each: impl FnMut(&mut Self, usize, &Field)) {
        match variant.shape {
            Shape::Unit => {}
            Shape::Tuple => {
                self.say("(");
                self.all(&variant.fields, |this, at, field| each(this, at, field));
                self.say(")");
            }
            Shape::Named => {
                self.say("{ ");
                self.all(&variant.fields, |this, at, field| {
                    this.word(field.name.expect("all have names"));
                    this.say(": ");
                    each(this, at, field);
                });
                self.say("}");
            }
        }
    }

    /// The type itself or one of its variants as `Name::Variant`.
    fn named(&mut self, variant: &Variant) {
        self.word(self.of.name);
        if self.of.kind == NodeKind::Enum {
            self.say("::");
            self.word(variant.name);
        }
    }

    fn pattern(&mut self, variant: &Variant, prefix: &str) {
        self.say("Self::");
        self.word(variant.name);
        self.variant(variant, |this, at, _| _ = write!(this.text, "{prefix}_{at} "));
    }

    /// What a method does, by the kind of the type.
    fn method(&mut self, how: How) {
        let of = self.of;
        match &of.variants[..] {
            [only] if of.kind != NodeKind::Enum => (how.each)(self, only, false),
            [] => self.say("match *self {}"),
            [only] if only.fields.is_empty() => (how.each)(self, only, false),
            _ if of.has_no_fields() && how.asks_first => (how.first)(self, None),
            [_, _, ..] if how.asks_first => (how.first)(self, Some(how)),
            _ => self.matches(how, None),
        }
    }

    /// `match self { … }` or `match (self, other) { … }`.
    fn matches(&mut self, how: How, last: Last) {
        let of = self.of;
        self.say(if how.is_pair { "match (self, other) { " } else { "match self { " });
        for variant in of.variants.iter().filter(|one| !(how.asks_first && one.fields.is_empty())) {
            if how.is_pair {
                self.say("(");
                self.pattern(variant, "__self");
                self.say(", ");
                self.pattern(variant, "__arg1");
                self.say(")");
            } else {
                self.pattern(variant, "__self");
            }
            self.say(" => ");
            (how.each)(self, variant, true);
            self.say(", ");
        }
        let without = of.variants.iter().find(|one| one.fields.is_empty()).filter(|_| how.asks_first);
        if without.is_some() || of.variants.len() > 1 && how.is_pair {
            self.say("_ => ");
            match (last, without) {
                (Some(last), _) => last(self),
                (None, Some(without)) => (how.each)(self, without, true),
                (None, None) => self.say("unsafe { $crate::intrinsics::unreachable() }"),
            }
            self.say(", ");
        }
        self.say("}");
    }

    /// `let _: path<type>;` for the types of all fields, but only once for the same name.
    fn assert_all(&mut self, path: &str) {
        let of = self.of;
        let mut seen = HashSet::new();
        for field in of.fields() {
            if of.simple_name(field.node).is_none_or(|name| seen.insert(name)) {
                self.say("let _: ");
                self.say(path);
                self.say("<");
                self.part(field.ty);
                self.say(">; ");
            }
        }
    }

    // The traits.

    fn clone(&mut self, derives: Derives) -> Parsed<()> {
        let of = self.of;
        let is_union = of.kind == NodeKind::Union;
        let is_simple = is_union || derives.has_copy && !of.has_type_params();
        let also = is_union.then_some("$crate::marker::Copy");
        if is_simple {
            self.head(&Head { also, is_unsafe: true, ..Head::of("$crate::clone::TrivialClone", derives) })?;
            self.say("} ");
        }
        self.head(&Head { also, ..Head::of("$crate::clone::Clone", derives) })?;
        self.say("fn clone(&self) -> Self { ");
        if is_simple {
            match is_union {
                true => self.say("let _: $crate::clone::AssertParamIsCopy<Self>; "),
                false => self.assert_all("$crate::clone::AssertParamIsClone"),
            }
            self.say("*self");
        } else {
            self.method(How {
                is_pair: false,
                asks_first: false,
                each: &|this, variant, _| {
                    this.named(variant);
                    this.variant(variant, |this, at, field| {
                        this.say("$crate::clone::Clone::clone(");
                        this.field(false, at, field, true);
                        this.say(")");
                    });
                },
                first: &|_, _| unreachable!("it does not ask"),
            });
        }
        self.say(" } }");
        Ok(())
    }

    fn debug(&mut self, derives: Derives) -> Parsed<()> {
        let of = self.of;
        self.head(&Head::of("$crate::fmt::Debug", derives))?;
        self.say("fn fmt(&self, f: &mut $crate::fmt::Formatter) -> $crate::fmt::Result { ");
        if of.kind == NodeKind::Enum && of.variants.len() > 1 && of.has_no_fields() {
            // So many names are better in one text.
            let is_long = of.variants.len() >= 5;
            let names: Vec<&str> = of.variants.iter().map(|variant| of.text(variant.name)).collect();
            self.say(match is_long {
                true => "$crate::fmt::Formatter::debug_c_like_enum_write_str(f, ",
                false => "$crate::fmt::Formatter::write_str(f, ",
            });
            if is_long {
                _ = write!(self.text, "{:?}, ", names.join(" "));
            }
            self.say("match self { ");
            let mut start = 0;
            for (variant, name) in of.variants.iter().zip(names) {
                self.named(variant);
                self.variant(variant, |_, _, _| {});
                _ = if is_long { write!(self.text, " => {start}usize, ") } else { write!(self.text, " => {name:?}, ") };
                start += name.len() + 1;
            }
            self.say("})");
        } else {
            self.method(How {
                is_pair: false,
                asks_first: false,
                each: &|this, variant, _| this.debug_fields(variant),
                first: &|_, _| unreachable!("it does not ask"),
            });
        }
        self.say(" } }");
        Ok(())
    }

    fn debug_fields(&mut self, variant: &Variant) {
        let count = variant.fields.len();
        let mut names = self.of.text(variant.name).to_owned();
        for name in variant.fields.iter().filter_map(|field| field.name) {
            names.push(' ');
            names.push_str(self.of.text(name));
        }
        self.say("$crate::fmt::Formatter::");
        _ = match count {
            0 => write!(self.text, "write_str(f, {names:?})"),
            1..=5 => write!(self.text, "debug_struct_field{count}_finish(f, {names:?}, "),
            _ => write!(self.text, "debug_struct_fields_finish(f, {names:?}, &["),
        };
        self.all(&variant.fields, |this, at, field| {
            // Only the last one can have no known size.
            this.say(if at + 1 == count { "&" } else { "" });
            this.field(false, at, field, true);
        });
        self.say(match count {
            0 => "",
            1..=5 => ")",
            _ => "])",
        });
    }

    fn default(&mut self, derives: Derives) -> Parsed<()> {
        const CALL: &str = "$crate::default::Default::default()";
        let of = self.of;
        let chosen: Vec<&Variant> = of.variants.iter().filter(|variant| variant.is_default).collect();
        let head = Head::of("$crate::default::Default", derives);
        self.head(&Head { is_bound: chosen.is_empty(), wants_copy: false, ..head })?;
        self.say("fn default() -> Self { ");
        match (of.kind, &chosen[..]) {
            (NodeKind::Enum, [one]) if one.shape == Shape::Unit => {
                self.say("Self::");
                self.word(one.name);
            }
            (NodeKind::Enum, _) => return stop(of.name),
            _ => {
                let only = &of.variants[0];
                self.named(only);
                // A struct without fields is always written with brackets.
                if only.fields.is_empty() { self.say("{}") } else { self.variant(only, |this, _, _| this.say(CALL)) }
            }
        }
        self.say(" } }");
        Ok(())
    }

    fn eq(&mut self, derives: Derives) -> Parsed<()> {
        self.head(&Head::of("$crate::cmp::Eq", derives))?;
        if !self.of.has_no_fields() {
            self.say("fn assert_fields_are_eq(&self) { ");
            self.assert_all("$crate::cmp::AssertParamIsEq");
            self.say("} ");
        }
        self.say("}");
        Ok(())
    }

    /// The statements have no `;` in rustc. See [`Crate::derive`].
    fn hash(&mut self, derives: Derives) -> Parsed<()> {
        const CALL: &str = "$crate::hash::Hash::hash(";
        self.head(&Head::of("$crate::hash::Hash", derives))?;
        self.say("fn hash<__H: $crate::hash::Hasher>(&self, state: &mut __H) { ");
        self.method(How {
            is_pair: false,
            asks_first: true,
            each: &|this, variant, is_arm| {
                // A single one needs no block.
                let has_block = is_arm && variant.fields.len() != 1;
                this.say(if has_block { "{ " } else { "" });
                for (at, field) in variant.fields.iter().enumerate() {
                    this.say(CALL);
                    this.field(false, at, field, true);
                    this.say(if is_arm && !has_block { ", state)" } else { ", state); " });
                }
                this.say(if has_block { "}" } else { "" });
            },
            first: &|this, then| {
                this.say(CALL);
                this.say("&$crate::intrinsics::discriminant_value(self), state); ");
                if let Some(how) = then {
                    this.matches(how, None);
                }
            },
        });
        self.say(" } }");
        Ok(())
    }

    fn partial_eq(&mut self, derives: Derives) -> Parsed<()> {
        const OWN: &str = "$crate::cmp::PartialEq";
        let of = self.of;
        // It has to hold for the same types as the other one.
        let head = Head::of("$crate::marker::StructuralPartialEq", Derives { is_const: false, ..derives });
        self.head(&Head { also: Some(OWN), is_bound: false, wants_copy: false, ..head })?;
        self.say("} ");
        self.head(&Head::of(OWN, derives))?;
        self.say("fn eq(&self, other: &Self) -> bool { ");
        self.method(How {
            is_pair: true,
            asks_first: true,
            each: &|this, variant, _| {
                let fields = || variant.fields.iter().enumerate();
                let scalar = fields().filter(|(_, field)| of.is_scalar(field));
                let others = fields().filter(|(_, field)| !of.is_scalar(field));
                for (count, (at, field)) in scalar.chain(others).enumerate() {
                    this.say(if count > 0 { " && " } else { "" });
                    this.field(false, at, field, false);
                    this.say(" == ");
                    this.field(true, at, field, false);
                }
                if variant.fields.is_empty() {
                    this.say("true");
                }
            },
            first: &|this, then| {
                let ask = "$crate::intrinsics::discriminant_value";
                _ = write!(this.text, "{ask}(self) == {ask}(other)");
                if let Some(how) = then {
                    this.say(" && ");
                    this.matches(how, None);
                }
            },
        });
        self.say(" } }");
        Ok(())
    }

    fn order(&mut self, derives: Derives, is_partial: bool) -> Parsed<()> {
        let of = self.of;
        let (equal, call) = match is_partial {
            true => (SOME_EQUAL, "$crate::cmp::PartialOrd::partial_cmp("),
            false => (EQUAL, "$crate::cmp::Ord::cmp("),
        };
        if is_partial {
            self.head(&Head::of("$crate::cmp::PartialOrd", derives))?;
            self.say("fn partial_cmp(&self, other: &Self) -> $crate::option::Option<$crate::cmp::Ordering> { ");
        } else {
            self.head(&Head::of("$crate::cmp::Ord", derives))?;
            self.say("fn cmp(&self, other: &Self) -> $crate::cmp::Ordering { ");
        }
        // These are the same without `Ord`.
        let is_trivial = match &of.variants[..] {
            [] => true,
            [only] => only.shape == Shape::Unit,
            _ => false,
        };
        if is_partial && derives.has_ord && !of.has_type_params() && !is_trivial {
            self.say("$crate::option::Option::Some($crate::cmp::Ord::cmp(self, other)) } }");
            return Ok(());
        }
        let ask = "&$crate::intrinsics::discriminant_value";
        let asked = format!("{call}{ask}(self), {ask}(other))");
        self.method(How {
            is_pair: true,
            asks_first: true,
            each: &|this, variant, _| {
                let Some(last) = variant.fields.len().checked_sub(1) else { return this.say(equal) };
                for (at, field) in variant.fields.iter().enumerate() {
                    this.say(if at < last { "match " } else { "" });
                    this.say(call);
                    this.field(false, at, field, true);
                    this.say(", ");
                    this.field(true, at, field, true);
                    this.say(")");
                    if at < last {
                        _ = write!(this.text, " {{ {equal} => ");
                    }
                }
                this.say(&", cmp => cmp }".repeat(last));
            },
            first: &|this, then| match then {
                None => this.say(&asked),
                Some(how) if of.compares_variants_first() => {
                    _ = write!(this.text, "match {asked} {{ {equal} => ");
                    this.matches(how, None);
                    this.say(", cmp => cmp }");
                }
                Some(how) => this.matches(how, Some(&|this| this.say(&asked))),
            },
        });
        self.say(" } }");
        Ok(())
    }
}

impl<W: Others> Crate<'_, W> {
    /// Writes the `impl`s of all derives that were called.
    pub(in crate::expand) fn write_impls(&mut self, crew: &dyn Crew) -> Result<(), Left> {
        let impls = std::mem::take(&mut self.impls);
        let call = |derive: &Derive| {
            let part = &self.parts[derive.open.part as usize];
            (part.piece.calls[derive.open.call as usize].clone(), part.depth)
        };
        let calls: Vec<(Call, u32)> = impls.iter().map(call).collect();

        self.names.world.words().share();
        let words = self.names.world.words().clone();
        let ground = self.ground();
        let parts = cut(impls.iter().map(|_| USUAL));
        let codes = each(crew, parts.len(), |at| {
            let mut words = words.clone();
            let write = |(derive, (call, _)): (&Derive, &(Call, u32))| {
                let &Called::Derive { node } = &call.what else { unreachable!("it is one") };
                let mut code = (String::new(), Vec::new());
                ground.walk(&mut words, call.input, call, false, |walk, on| {
                    code = written(walk, on, node, derive)?;
                    Ok(())
                })?;
                let text = Text::from_str(&code.0);
                let tokens = lex(&text, Edition::E2024);
                Ok((text, tokens, code.1))
            };
            impls[parts[at].clone()].iter().zip(&calls[parts[at].clone()]).map(write).collect::<Vec<Parsed<_>>>()
        });
        drop(words);

        let mut raw = Vec::with_capacity(impls.len());
        for ((derive, (call, _)), code) in impls.iter().zip(&calls).zip(codes.into_iter().flatten()) {
            let by = derive.open.expansion;
            self.last = by;
            let (text, tokens, parts) = code?;
            let mut parts = parts.into_iter();
            let mut written = Written::new(self, by, call.input);
            written.lexed(&text, &tokens, |on| {
                let Part { from, to, signs } = parts.next().expect("there is one for each `$`");
                on.copy(call.input, from..to);
                for _ in 0..signs {
                    on.copy(call.input, to..to + 1);
                    *on.output.tokens.list.last_mut().expect("it was just added") = Token::sign(Kind::Gt);
                }
            });
            let tokens = written.end();
            let writer = if derive.what == Trait::Hash { Writer::Hash } else { Writer::Compiler };
            raw.push(Raw { by, call: call.clone(), tokens, slot: Slot::Items, writer });
        }
        let pieces = self.read_raw(&raw, crew, |this, text| this.derived.push(text))?;
        for ((derive, (_, depth)), piece) in impls.iter().zip(calls).zip(pieces) {
            self.last = derive.open.expansion;
            self.take(piece, derive.open.expansion, depth + 1)?;
        }
        Ok(())
    }
}

/// An `impl` counts like so many tokens where the work is cut into parts.
const USUAL: usize = 64;

fn written(walk: &mut Walk, on: &Input, node: usize, derive: &Derive) -> Parsed<(String, Vec<Part>)> {
    let of = Type::read(walk, on, node)?;
    let (what, with) = (derive.what, derive.with);
    let is_for_unions = matches!(what, Trait::Clone | Trait::Copy | Trait::Eq);
    if of.kind == NodeKind::Union && !is_for_unions || of.kind == NodeKind::Enum && of.is_packed {
        return stop(of.name);
    }
    if what == Trait::Default {
        // The attribute may only stand on a variant.
        let range: Range<usize> = node..node + on.nodes[node].size as usize;
        for at in range.filter(|&at| on.nodes[at].size > 1 && on.nodes[at].kind != NodeKind::Variant) {
            if matches!(on.nodes[at + 1].kind, NodeKind::Attr | NodeKind::Doc)
                && let Some(says) = walk.attributes_of(on, at)?
                && let Some(one) = says.iter().find(|one| one.name == "default")
            {
                return stop(one.tokens.start);
            }
        }
    }
    let mut code = Code { of: &of, text: String::new(), parts: Vec::new() };
    match what {
        Trait::Clone => code.clone(with)?,
        Trait::Copy => {
            code.head(&Head { wants_copy: false, ..Head::of("$crate::marker::Copy", with) })?;
            code.say("}");
        }
        Trait::Debug => code.debug(with)?,
        Trait::Default => code.default(with)?,
        Trait::Eq => code.eq(with)?,
        Trait::Hash => code.hash(with)?,
        Trait::Ord => code.order(with, false)?,
        Trait::PartialEq => code.partial_eq(with)?,
        Trait::PartialOrd => code.order(with, true)?,
    }
    Ok((code.text, code.parts))
}
