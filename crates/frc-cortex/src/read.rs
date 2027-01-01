//! Reads the items of a crate off Scalpel's tree, as they are written (plan §11.10).
//!
//! Scalpel has found out what all names and lifetimes mean. Here the parts of each item get the order that the rest of Cortex
//! expects: parameters that nobody wrote stand behind the others, and every bound is a clause. What is not handled yet says
//! why, as in [`Ty::Other`], and its item goes to rustc.
//!
//! The order of parameters and clauses, the arguments of `Fn(u8) -> u8` and the lifetimes that a path leaves out are as in
//! `rustc_ast_lowering/src/item.rs`, `rustc_ast_lowering/src/path.rs` and `rustc_ast_lowering/src/lib.rs` at 6f5af70d5 (MIT
//! or Apache-2.0).

use std::borrow::Cow;
use std::collections::HashMap;

use frc_base::Term;
use frc_scalpel::expand::{At, Expanded, Whole};
use frc_scalpel::lex::Edition;
use frc_scalpel::names::{self, DefKind, Resolved};
use frc_scalpel::piece::Hint;
use frc_scalpel::tree::{self, NodeKind};

pub mod bodies;

use crate::facts::{Fast, ParamKind};
use crate::types::{Def, Name};
use crate::written::{
    AdtSort, Arg, Args, Bound, Bounded, Const, Constraint, Item, ItemId, ItemKind, Lifetime, Many, Member, MemberKind,
    Needed, Param, ParamId, Says, Ty, TyId, Where, Written,
};

/// What the tree does not say.
pub trait Outside {
    /// The number of a definition. One of this crate has the number of its node.
    fn def(&self, def: names::Def) -> Def;
    /// The number of something in this crate that stands at a node.
    fn node(&self, node: u32) -> Def;
    /// A lifetime parameter that nobody wrote, by its place in [`Meanings::hidden`](frc_scalpel::expand::Meanings::hidden).
    fn hidden(&self, place: u32) -> Def;
    /// The trait that an associated type belongs to.
    fn trait_of(&self, item: names::Def) -> Def;
    fn name(&self, text: &str) -> Name;
    /// `u8` and the like.
    fn primitive(&self, name: &str) -> Term;
    fn never(&self) -> Term;
    fn foreign_type(&self, of: Def) -> Term;
    /// The value at this node, which is an argument or a length and no parameter.
    fn constant(&self, node: u32) -> Const;
    /// The data of [`Kind::FnPtr`](crate::types::Kind::FnPtr), or `None` if there is no such ABI.
    fn sort(&self, abi: &str, is_variadic: bool, is_unsafe: bool) -> Option<u32>;
    fn has_feature(&self, feature: &str) -> bool;
    /// Whether a safe function with `#[target_feature]` counts as an unsafe one. It does, but for WebAssembly.
    fn target_features_are_unsafe(&self) -> bool;
}

type Reads<T> = Result<T, &'static str>;

const NOWHERE: u32 = u32::MAX;

struct Reader<'a, O> {
    all: &'a Expanded,
    whole: Whole<'a>,
    outside: &'a O,
    written: Written,
    declared: Cow<'a, Declared>,
    /// By their places in [`Meanings::items`](frc_scalpel::expand::Meanings::items): where each is among the members of its
    /// parent.
    members: Vec<u32>,
    /// Each member behind the item that it is in, and in this order.
    inside: Vec<(u32, u32)>,
    /// The function whose `impl Trait` is being read.
    in_impl_trait: Option<u32>,
    /// Whether the arguments of the next name are inferred if none are written.
    is_open: bool,
}

/// Where items and their parameters are declared.
#[derive(Clone, Default, Debug)]
pub struct Declared {
    /// By the number of its node. The `Self` of a trait has that of the trait.
    params: HashMap<u32, ParamId, Fast>,
    /// The lifetimes that nobody wrote, each with the node that it belongs to, and in this order.
    by_owner: Vec<(u32, u32)>,
    /// By their places in [`Meanings::hidden`](frc_scalpel::expand::Meanings::hidden).
    hidden: Vec<Option<ParamId>>,
    /// Each item that was read, by its place in [`Meanings::items`](frc_scalpel::expand::Meanings::items).
    pub items: Vec<Option<ItemId>>,
}

/// Reads all items. The caller adds the `impl`s that the compiler's derives make, which Scalpel does not write yet.
pub fn read(all: &Expanded, outside: &impl Outside) -> (Written, Declared) {
    let items = &all.meanings.items;
    let mut by_owner: Vec<_> = all.meanings.hidden.iter().copied().zip(0..).collect();
    by_owner.sort_unstable();
    let mut inside: Vec<_> = items.iter().zip(0..).filter_map(|(item, at)| Some((item.parent?, at))).collect();
    inside.sort_unstable();
    let mut reader = Reader {
        all,
        whole: all.whole(),
        outside,
        written: Written::default(),
        declared: Cow::Owned(Declared {
            params: HashMap::default(),
            by_owner,
            hidden: vec![None; all.meanings.hidden.len()],
            items: vec![None; items.len()],
        }),
        members: vec![NOWHERE; items.len()],
        inside,
        in_impl_trait: None,
        is_open: false,
    };
    for (item, place) in items.iter().zip(0..) {
        reader.item(reader.whole.item(item), place, item.parent);
    }
    (reader.written, reader.declared.into_owned())
}

/// What stands behind a key in a sorted list.
fn behind(all: &[(u32, u32)], key: u32) -> impl Iterator<Item = u32> + '_ {
    let first = all.partition_point(|&(other, _)| other < key);
    all[first..].iter().take_while(move |&&(other, _)| other == key).map(|&(_, value)| value)
}

fn find<'a>(parts: &[At<'a>], kind: NodeKind) -> Option<At<'a>> {
    parts.iter().find(|part| part.kind() == kind).copied()
}

/// The parts of an item that are not about its parameters.
fn others<'p, 'a>(parts: &'p [At<'a>]) -> impl Iterator<Item = At<'a>> + 'p {
    parts.iter().filter(|part| !matches!(part.kind(), NodeKind::Generics | NodeKind::Where)).copied()
}

const INTS: [&str; 12] = ["isize", "i8", "i16", "i32", "i64", "i128", "usize", "u8", "u16", "u32", "u64", "u128"];

impl<'a, O: Outside> Reader<'a, O> {
    // Items.

    fn item(&mut self, at: At<'a>, place: u32, parent: Option<u32>) {
        let around = parent.map(|parent| self.whole.item(&self.all.meanings.items[parent as usize]));
        let in_trait = around.is_some_and(|around| around.kind() == NodeKind::Trait);
        let block = around.filter(|around| around.kind() == NodeKind::ForeignMod);
        let parent = parent.and_then(|parent| self.declared.items[parent as usize]);
        let parts = match at.kind() {
            NodeKind::Static
            | NodeKind::Const
            | NodeKind::ConstItem
            | NodeKind::TypeAlias
            | NodeKind::Fn
            | NodeKind::Enum
            | NodeKind::Struct
            | NodeKind::Union
            | NodeKind::Trait
            | NodeKind::Impl => self.whole.list(&at),
            _ => return,
        };
        let id = match at.kind() {
            NodeKind::Static => {
                let is_shared = !at.has(tree::MUT) && !self.all.hints(&at).any(|hint| *hint == Hint::ThreadLocal);
                self.add(at, parent, &parts, &[], |this| {
                    let ty = this.first_type(&parts);
                    ItemKind::Static { ty, is_shared, is_foreign: block.is_some() }
                })
            }
            NodeKind::Const => self.add(at, parent, &parts, &[], |this| {
                let has_value = !in_trait || others(&parts).nth(1).is_some();
                ItemKind::Const { ty: this.first_type(&parts), has_value }
            }),
            NodeKind::ConstItem => self.add(at, parent, &[], &[], |this| {
                let ty = this.written.add_type(Ty::Tuple(Many::NONE));
                ItemKind::Const { ty, has_value: true }
            }),
            // Scalpel's types of `extern` blocks have a number and nothing else.
            NodeKind::TypeAlias if block.is_some() => return,
            NodeKind::TypeAlias if in_trait => self.add(at, parent, &parts, &[], |this| {
                let default = others(&parts).find(|part| part.kind() != NodeKind::Bounds).map(|ty| this.ty(ty));
                let bounds = find(&parts, NodeKind::Bounds).map_or(Many::NONE, |bounds| this.bounds(bounds));
                ItemKind::AssocType { bounds, default }
            }),
            NodeKind::TypeAlias => self.add(at, parent, &parts, &[], |this| ItemKind::Alias(this.first_type(&parts))),
            NodeKind::Fn => self.function(at, place, parent, &parts, block),
            NodeKind::Trait => self.add(at, parent, &parts, &[], |this| {
                let supers = find(&parts, NodeKind::Bounds).map_or(Many::NONE, |bounds| this.bounds(bounds));
                let members = this.members_of(at, place);
                let (is_auto, is_unsafe) = (at.has(tree::AUTO), at.has(tree::UNSAFE));
                ItemKind::Trait { supers, members, is_auto, is_unsafe }
            }),
            NodeKind::Impl => self.add(at, parent, &parts, &[], |this| this.implementation(at, place, &parts)),
            _ => self.adt(at, &parts),
        };
        self.declared.to_mut().items[place as usize] = Some(id);
    }

    /// The type of something that has one.
    fn first_type(&mut self, parts: &[At<'a>]) -> TyId {
        match others(parts).next() {
            Some(ty) => self.ty(ty),
            None => self.written.add_type(Ty::Other("a type that is left out")),
        }
    }

    /// Adds an item with its parameters. `impls` are the `impl` types that are parameters, from the inside out.
    fn add(
        &mut self,
        at: At<'a>,
        parent: Option<ItemId>,
        parts: &[At<'a>],
        impls: &[At<'a>],
        kind: impl FnOnce(&mut Self) -> ItemKind,
    ) -> ItemId {
        let (number, own) = (at.number(), self.outside.node(at.number()));
        let written = find(parts, NodeKind::Generics).map_or_else(Vec::new, |generics| self.whole.list(&generics));
        // First the declarations alone, so that types can mention them.
        let is_trait = at.kind() == NodeKind::Trait;
        let itself = is_trait.then_some((number, param(own, ParamKind::Type)));
        let declared = itself.into_iter().chain(written.iter().map(|param| self.declared(param)));
        let declared = declared.chain(impls.iter().map(|one| {
            let (number, param) = self.param_at(one, ParamKind::Type);
            (number, Param { is_impl: true, ..param })
        }));
        let declared: Vec<_> = declared.collect();
        let (first, last) = declared.split_at(declared.len() - impls.len());
        let params = self.declare(first, number, last);
        for (param, place) in written.iter().zip(params.places().skip(usize::from(is_trait))) {
            if !matches!(param.kind(), NodeKind::TypeParam | NodeKind::ConstParam) {
                continue;
            }
            let (mut default, mut ty) = (None, None);
            for part in self.whole.list(param) {
                match part.kind() {
                    NodeKind::Bounds => {}
                    NodeKind::ConstArg => default = Some(Arg::Const(self.constant_in(part))),
                    _ if param.kind() == NodeKind::ConstParam => ty = Some(self.ty(part)),
                    _ => default = Some(Arg::Type(self.ty(part))),
                }
            }
            let declared = &mut self.written.params[place];
            (declared.default, declared.ty) = (default, ty);
        }
        let mut wheres = Vec::new();
        for param in &written {
            let Some(&id) = self.declared.params.get(&param.number()) else { continue };
            let bounds: Vec<_> = match param.kind() {
                NodeKind::LifetimeParam => self.whole.list(param),
                NodeKind::TypeParam => {
                    let bounds = find(&self.whole.list(param), NodeKind::Bounds);
                    bounds.map_or_else(Vec::new, |bounds| self.whole.list(&bounds))
                }
                _ => continue,
            };
            if !bounds.is_empty() {
                let is_lifetime = param.kind() == NodeKind::LifetimeParam;
                let of = if is_lifetime {
                    Bounded::Lifetime(Lifetime::Param(id))
                } else {
                    Bounded::Type(self.written.add_type(Ty::Param(id)))
                };
                wheres.push(Where { of, bounds: self.all_bounds(&bounds), binds: Many::NONE });
            }
        }
        for clause in parts.iter().filter(|part| part.kind() == NodeKind::Where) {
            for predicate in self.whole.list(clause) {
                wheres.push(self.predicate(predicate));
            }
        }
        let kind = kind(self);
        self.in_impl_trait = Some(number);
        for one in impls {
            let bounds = self.whole.list(one);
            if !bounds.is_empty() {
                let of = Bounded::Type(self.written.add_type(Ty::Param(self.declared.params[&one.number()])));
                wheres.push(Where { of, bounds: self.all_bounds(&bounds), binds: Many::NONE });
            }
        }
        self.in_impl_trait = None;
        let wheres = self.written.wheres.add(wheres);
        let name = match at.kind() {
            NodeKind::Impl => None,
            NodeKind::ConstItem => Some("_"),
            _ => Some(at.text()),
        };
        let name = name.map(|name| self.outside.name(name));
        self.written.add_item(Item { def: own, name, parent, params, wheres, kind })
    }

    fn param_at(&self, at: &At<'a>, kind: ParamKind) -> (u32, Param) {
        (at.number(), param(self.outside.node(at.number()), kind))
    }

    fn declared(&self, param: &At<'a>) -> (u32, Param) {
        let kind = match param.kind() {
            NodeKind::LifetimeParam => ParamKind::Region,
            NodeKind::ConstParam => ParamKind::Const,
            _ => ParamKind::Type,
        };
        self.param_at(param, kind)
    }

    /// Adds the parameters of a node. Behind the first ones come the lifetimes that nobody wrote.
    fn declare(&mut self, first: &[(u32, Param)], owner: u32, last: &[(u32, Param)]) -> Many<Param> {
        if self.written.is_body {
            return Many::NONE;
        }
        let declared = self.declared.to_mut();
        let hidden: Vec<_> = behind(&declared.by_owner, owner).collect();
        let outside = self.outside;
        let new = |&place: &u32| param(outside.hidden(place), ParamKind::Region);
        let written = |all: &[(u32, Param)]| all.iter().map(|&(_, param)| param).collect::<Vec<_>>();
        let all = written(first).into_iter().chain(hidden.iter().map(new)).chain(written(last));
        let params = self.written.params.add(all);
        let start = params.places().start;
        for (&(node, _), id) in first.iter().zip(start..) {
            declared.params.insert(node, ParamId(id));
        }
        let start = start + first.len() as u32;
        for (&place, id) in hidden.iter().zip(start..) {
            declared.hidden[place as usize] = Some(ParamId(id));
        }
        let start = start + hidden.len() as u32;
        for (&(node, _), id) in last.iter().zip(start..) {
            declared.params.insert(node, ParamId(id));
        }
        params
    }

    /// The lifetimes of `for<'a>` in front of something, and those that it leaves out.
    fn binder(&mut self, at: At<'a>) -> Many<Param> {
        if self.written.is_body {
            return Many::NONE;
        }
        let written = find(&self.whole.list(&at), NodeKind::Binder);
        let written = written.map_or_else(Vec::new, |binder| self.whole.list(&binder));
        // rustc decides about `for<T>`, and whatever mentions `T` goes there.
        let written = written.iter().filter(|param| param.kind() == NodeKind::LifetimeParam);
        let declared: Vec<_> = written.map(|param| self.declared(param)).collect();
        self.declare(&declared, at.number(), &[])
    }

    fn predicate(&mut self, at: At<'a>) -> Where {
        if at.kind() != NodeKind::WhereType {
            // The node is the first lifetime itself.
            let of = Bounded::Lifetime(self.lifetime(at.number()).unwrap_or(Lifetime::Default));
            let bounds = self.whole.list(&at);
            return Where { of, bounds: self.all_bounds(&bounds), binds: Many::NONE };
        }
        let binds = self.binder(at);
        let parts = self.whole.list(&at);
        let ty = parts.iter().find(|part| !matches!(part.kind(), NodeKind::Binder | NodeKind::Bounds));
        let of = match ty {
            Some(&ty) => self.ty(ty),
            None => self.written.add_type(Ty::Other("a clause about nothing")),
        };
        let bounds = find(&parts, NodeKind::Bounds).map_or(Many::NONE, |bounds| self.bounds(bounds));
        Where { of: Bounded::Type(of), bounds, binds }
    }

    fn adt(&mut self, at: At<'a>, parts: &[At<'a>]) -> ItemId {
        let sort = match at.kind() {
            NodeKind::Struct => AdtSort::Struct,
            NodeKind::Enum => AdtSort::Enum,
            _ => AdtSort::Union,
        };
        let (mut packed, mut has_align, mut is_transparent, mut ints) = (0, false, false, Vec::new());
        for hint in self.all.hints(&at) {
            let Hint::Repr(word, _) = hint else { continue };
            match &**word {
                "packed" => packed += 1,
                "align" => has_align = true,
                "transparent" => is_transparent = true,
                word => ints.extend(INTS.iter().position(|int| *int == word)),
            }
        }
        ints.dedup();
        let (mut is_empty, mut says_value, mut has_fields) = (true, false, false);
        let mut fields = Vec::new();
        for part in others(parts) {
            if part.kind() == NodeKind::Variant {
                is_empty = false;
                has_fields |= part.has(tree::NAMED | tree::TUPLE);
                for part in self.whole.list(&part) {
                    if part.kind() == NodeKind::Field { fields.push(part) } else { says_value = true }
                }
            } else {
                fields.push(part);
            }
        }
        // Hints that may exclude each other, and values that only some hints allow.
        let is_strange = packed > usize::from(!has_align)
            || ints.len() > 1
            || sort == AdtSort::Enum && (is_empty && !ints.is_empty() || ints.is_empty() && says_value && has_fields);
        let discriminant = match (sort, ints.first()) {
            (AdtSort::Enum, Some(&int)) => INTS[int],
            (AdtSort::Enum, None) => "isize",
            _ => "u8",
        };
        let discriminant = self.outside.primitive(discriminant);
        self.add(at, None, parts, &[], |this| {
            let mut types = Vec::with_capacity(fields.len());
            for field in fields {
                let parts = this.whole.list(&field);
                types.push(this.first_type(&parts));
            }
            if is_strange {
                types.push(this.written.add_type(Ty::Other("hints for a layout that may exclude each other")));
            }
            let fields = this.written.lists.add(types);
            ItemKind::Adt { sort, fields, is_packed: packed > 0, is_transparent, discriminant }
        })
    }

    fn members_of(&mut self, around: At<'a>, place: u32) -> Many<Member> {
        let is_trait = around.kind() == NodeKind::Trait;
        let one_of: Vec<&str> = match is_trait {
            true => self
                .all
                .hints(&around)
                .filter_map(|hint| if let Hint::OneOf(name) = hint { Some(&**name) } else { None }),
            false => return self.members_in(place, |_, _| Needed::No),
        }
        .collect();
        self.members_in(place, |this, at| {
            let has_value = match at.kind() {
                NodeKind::Fn => this.whole.list(&at).iter().any(is_body),
                NodeKind::Const => others(&this.whole.list(&at)).nth(1).is_some(),
                _ => others(&this.whole.list(&at)).any(|part| part.kind() != NodeKind::Bounds),
            };
            if one_of.contains(&at.text()) {
                Needed::OneOf
            } else if has_value && !this.all.hints(&at).any(|hint| *hint == Hint::UnstableBody) {
                Needed::No
            } else {
                Needed::Yes
            }
        })
    }

    fn members_in(&mut self, place: u32, needed: impl Fn(&Self, At<'a>) -> Needed) -> Many<Member> {
        let (mut all, mut places) = (Vec::new(), Vec::new());
        for member in behind(&self.inside, place) {
            let at = self.whole.item(&self.all.meanings.items[member as usize]);
            let kind = match at.kind() {
                NodeKind::Fn if find(&self.whole.list(&at), NodeKind::SelfParam).is_some() => MemberKind::Method,
                NodeKind::Fn => MemberKind::Function,
                NodeKind::Const => MemberKind::Const,
                NodeKind::TypeAlias => MemberKind::Type,
                _ => continue,
            };
            let (name, def) = (self.outside.name(at.text()), self.outside.node(at.number()));
            // The function itself counts its `impl` types.
            all.push(Member { name, def, kind, impls: 0, needed: needed(self, at) });
            places.push(member);
        }
        let all = self.written.members.add(all);
        for (member, at) in places.into_iter().zip(all.places()) {
            self.members[member as usize] = at;
        }
        all
    }

    fn implementation(&mut self, at: At<'a>, place: u32, parts: &[At<'a>]) -> ItemKind {
        let mut header = others(parts);
        let path = at.has(tree::OF_TRAIT).then(|| header.next()).flatten();
        let mut ty = match header.next() {
            Some(ty) => self.ty(ty),
            None => self.written.add_type(Ty::Other("a type that is left out")),
        };
        let members = self.members_of(at, place);
        let mut of_trait = None;
        if let Some(path) = path {
            match self.trait_path(path) {
                Ok(found) => of_trait = Some(found),
                Err(why) => ty = self.written.add_type(Ty::Other(why)),
            }
        }
        let (is_negative, is_unsafe) = (at.has(tree::NEGATIVE), at.has(tree::UNSAFE));
        ItemKind::Impl { of_trait, ty, members, is_negative, is_unsafe }
    }

    // Functions.

    fn function(
        &mut self,
        at: At<'a>,
        place: u32,
        parent: Option<ItemId>,
        parts: &[At<'a>],
        block: Option<At<'a>>,
    ) -> ItemId {
        let mut impls = Vec::new();
        if let Some(generics) = find(parts, NodeKind::Generics) {
            self.whole.each(&generics, &mut |param| self.impls_in(param, &mut impls));
        }
        for param in parts.iter().filter(|part| is_param(part)) {
            self.impls_in(*param, &mut impls);
        }
        if let Some(member) = self.members.get(place as usize).filter(|&&member| member != NOWHERE) {
            self.written.members[*member].impls = impls.len() as u32;
        }
        let says_safe = at.has(tree::SAFE) || block.is_none() && !at.has(tree::UNSAFE);
        let is_unsafe = !says_safe
            || self.outside.target_features_are_unsafe()
                && self.all.hints(&at).any(|hint| *hint == Hint::TargetFeature);
        let abi = match block {
            Some(block) => abi(&self.whole.list(&block)).unwrap_or_else(|| "C".to_owned()),
            None => abi(parts).unwrap_or_else(|| "Rust".to_owned()),
        };
        self.add(at, parent, parts, &impls, |this| {
            let (mut all, is_variadic) = this.signature(parts);
            if at.has(tree::ASYNC | tree::GEN) {
                // What is written is not what it returns.
                all.pop();
                all.push(this.written.add_type(Ty::Other("a hidden type")));
            }
            let sort = this.outside.sort(&abi, is_variadic, is_unsafe);
            if sort.is_none() || abi == "rust-call" {
                let why = if sort.is_some() { "the `rust-call` ABI" } else { "an ABI that is not known" };
                all.push(this.written.add_type(Ty::Other(why)));
            }
            ItemKind::Function {
                types: this.written.lists.add(all),
                sort: sort.unwrap_or(0),
                has_body: parts.iter().any(is_body),
                is_method: parent.is_some() && find(parts, NodeKind::SelfParam).is_some(),
            }
        })
    }

    /// Finds the `impl` types in the inputs of a function, which are parameters of it: first those inside, then those around
    /// them. In the inputs of other functions and in `<… as …>` they are wrong, and those in a value belong to others.
    fn impls_in(&self, at: At<'a>, found: &mut Vec<At<'a>>) {
        match at.kind() {
            NodeKind::FnType | NodeKind::ParenArgs | NodeKind::ConstArg | NodeKind::QPath => {}
            NodeKind::ArrayType => {
                if let Some(&of) = self.whole.list(&at).first() {
                    self.impls_in(of, found);
                }
            }
            kind => {
                self.whole.each(&at, &mut |part| self.impls_in(part, found));
                if kind == NodeKind::ImplType {
                    found.push(at);
                }
            }
        }
    }

    /// The inputs, then the output, and whether there can be more inputs.
    fn signature(&mut self, parts: &[At<'a>]) -> (Vec<TyId>, bool) {
        let mut all = Vec::new();
        let mut is_variadic = false;
        for &param in parts.iter().filter(|part| is_param(part)) {
            let ty = self.whole.list(&param).last().copied();
            let ty = match ty.filter(|_| param.has(tree::TYPED)) {
                Some(ty) if ty.kind() == NodeKind::VariadicType && !is_variadic => {
                    is_variadic = true;
                    continue;
                }
                _ if is_variadic => Err("an input behind `...`"),
                _ if param.kind() == NodeKind::Param && param.has(tree::CONST) => Err("a constant input"),
                Some(ty) => {
                    all.push(self.ty(ty));
                    continue;
                }
                None if param.kind() == NodeKind::SelfParam => self.of_self(param),
                None => Err("a type that is left out"),
            };
            all.push(self.written.add_type(ty.unwrap_or_else(Ty::Other)));
        }
        let output = find(parts, NodeKind::Output).and_then(|output| self.whole.list(&output).first().copied());
        all.push(match output {
            Some(ty) => self.ty(ty),
            None => self.written.add_type(Ty::Tuple(Many::NONE)),
        });
        (all, is_variadic)
    }

    /// The type of `self` or `&self`.
    fn of_self(&mut self, at: At<'a>) -> Reads<Ty> {
        let found = self.all.meaning(at.number()).ok_or("a path without a meaning")?;
        let own = self.plain(found)?.ok_or("another `self`")?;
        if !at.has(tree::REF) {
            return Ok(own);
        }
        self.reference(at, |this| this.written.add_type(own))
    }

    // Types.

    fn ty(&mut self, at: At<'a>) -> TyId {
        let ty = self.read_type(at).unwrap_or_else(Ty::Other);
        self.written.add_type(ty)
    }

    /// The type in a node that has one.
    fn only_type(&mut self, at: At<'a>) -> TyId {
        match self.whole.list(&at)[..] {
            [ty] => self.ty(ty),
            _ => self.written.add_type(Ty::Other("another number of types")),
        }
    }

    fn read_type(&mut self, at: At<'a>) -> Reads<Ty> {
        Ok(match at.kind() {
            NodeKind::Path | NodeKind::QPath => self.path(at)?,
            NodeKind::ParenType => match self.whole.list(&at)[..] {
                [ty] => self.read_type(ty)?,
                _ => return Err("another number of types"),
            },
            NodeKind::TupleType => {
                let parts: Vec<_> = self.whole.list(&at).into_iter().map(|ty| self.ty(ty)).collect();
                Ty::Tuple(self.written.lists.add(parts))
            }
            NodeKind::NeverType => Ty::Leaf(self.outside.never()),
            NodeKind::PtrType => Ty::Ptr(self.only_type(at), at.has(tree::MUT)),
            NodeKind::RefType => self.reference(at, |this| {
                let ty = this.whole.list(&at).last().copied().filter(|ty| ty.kind() != NodeKind::Lifetime);
                match ty {
                    Some(ty) => this.ty(ty),
                    None => this.written.add_type(Ty::Other("a reference to nothing")),
                }
            })?,
            NodeKind::SliceType => Ty::Slice(self.only_type(at)),
            NodeKind::ArrayType => {
                let of = self.whole.list(&at).first().copied().ok_or("an array of nothing")?;
                let count = self.whole.written(&at).last().ok_or("an array without a length")?;
                let count = self.constant(count);
                Ty::Array(self.ty(of), count)
            }
            NodeKind::FnType => {
                let binds = self.binder(at);
                let parts = self.whole.list(&at);
                let (all, is_variadic) = self.signature(&parts);
                let abi = abi(&parts).unwrap_or_else(|| "Rust".to_owned());
                let sort = self.outside.sort(&abi, is_variadic, at.has(tree::UNSAFE));
                Ty::FnPtr(self.written.lists.add(all), sort.ok_or("an ABI that is not known")?, binds)
            }
            NodeKind::ImplType => {
                let param = self.declared.params.get(&at.number());
                Ty::Param(*param.ok_or("a hidden type")?)
            }
            NodeKind::DynType => {
                if !at.has(tree::DYN) && self.all.edition(&at) >= Edition::E2021 {
                    return Err("a trait in the place of a type");
                }
                let (mut bounds, mut lifetime) = (Vec::new(), None);
                for part in self.whole.list(&at) {
                    match part.kind() {
                        NodeKind::TraitBound => bounds.push(self.bound(part)),
                        NodeKind::Lifetime if lifetime.is_none() => lifetime = Some(self.lifetime(part.number())?),
                        NodeKind::Lifetime => return Err("two lifetimes of a `dyn` type"),
                        _ => return Err("another part of a `dyn` type"),
                    }
                }
                Ty::Dyn(self.written.bounds.add(bounds), lifetime.unwrap_or(self.default_lifetime()))
            }
            NodeKind::InferType if self.written.is_body => Ty::Hole,
            NodeKind::InferType => return Err("a type that is left out"),
            NodeKind::Internal => return Err("a pattern type"),
            _ => return Err("another written type"),
        })
    }

    /// `&'a T` and `&'a self`.
    fn reference(&mut self, at: At<'a>, to: impl FnOnce(&mut Self) -> TyId) -> Reads<Ty> {
        if at.has(tree::PIN) {
            return Err("a pinned reference");
        }
        let written = self.whole.list(&at).first().copied().filter(|part| part.kind() == NodeKind::Lifetime);
        let lifetime = self.lifetime(written.unwrap_or(at).number())?;
        Ok(Ty::Ref(lifetime, to(self), at.has(tree::MUT)))
    }

    /// A type that is a name without arguments and belongs to this crate, or none of these.
    fn plain(&self, found: Resolved) -> Reads<Option<Ty>> {
        Ok(Some(match found.def.kind {
            DefKind::TypeParam | DefKind::SelfParam => Ty::Param(self.param(found.def.number)?),
            DefKind::SelfType => Ty::SelfType(self.outside.node(found.def.number)),
            _ => return Ok(None),
        }))
    }

    fn path(&mut self, at: At<'a>) -> Reads<Ty> {
        self.path_before(at, 0)
    }

    /// The type that stands in front of the `last` names of a path.
    fn path_before(&mut self, at: At<'a>, last: u32) -> Reads<Ty> {
        let found = self.all.meaning(at.number()).ok_or("a path without a meaning")?;
        let left = found.left;
        let of = if at.kind() == NodeKind::QPath { self.whole.list(&at).first().copied() } else { None };
        let mut ty = match of {
            // `<T>::A`.
            Some(of) if !at.has(tree::OF_TRAIT) => self.complete(|this| this.read_type(of))?,
            _ => self.named(at, of, found)?,
        };
        for place in (last..left).rev() {
            let (name, arguments) = at.name(place).ok_or("a path that is too short")?;
            let args = self.args(arguments, &[], false)?;
            let of = self.written.add_type(ty);
            ty = Ty::Shorthand { of, item: self.outside.name(name), args };
        }
        Ok(ty)
    }

    /// Reads something in which no argument can be left out, whatever is around it.
    fn complete<T>(&mut self, read: impl FnOnce(&mut Self) -> T) -> T {
        let is_open = std::mem::take(&mut self.is_open);
        let found = read(self);
        self.is_open = is_open;
        found
    }

    /// The type that a path names, without the names behind it that are found later. `of` is that in `<of as a>::b`.
    fn named(&mut self, at: At<'a>, of: Option<At<'a>>, found: Resolved) -> Reads<Ty> {
        let (def, left) = (found.def, found.left);
        let is_member = def.kind == DefKind::MemberType;
        let may_have_args =
            matches!(def.kind, DefKind::Struct | DefKind::Enum | DefKind::Union | DefKind::Alias) || is_member;
        // Nothing else can have arguments.
        for place in left..at.names() {
            let can = place == left && may_have_args || place == left + 1 && is_member;
            if !can && at.name(place).is_some_and(|(_, arguments)| arguments.is_some()) && def.kind != DefKind::Trait {
                return Err("arguments of something that has none");
            }
        }
        if let Some(ty) = self.plain(found)? {
            return Ok(ty);
        }
        let all = self.all;
        let elided = self.elided(at);
        let arguments = |place| at.name(place).and_then(|(_, arguments)| arguments);
        Ok(match def.kind {
            DefKind::Primitive => Ty::Leaf(self.outside.primitive(all.primitive(def).ok_or("a type without a name")?)),
            DefKind::Struct | DefKind::Enum | DefKind::Union => {
                Ty::Adt(self.outside.def(def), self.args(arguments(left), &elided, false)?)
            }
            DefKind::Alias => Ty::Alias(self.outside.def(def), self.args(arguments(left), &elided, false)?),
            DefKind::ForeignType => Ty::Leaf(self.outside.foreign_type(self.outside.def(def))),
            DefKind::MemberType => {
                let of = of.ok_or("an associated type of nothing")?;
                let (of, trait_args) =
                    self.complete(|this| (this.ty(of), this.args(arguments(left + 1), &elided, false)));
                let trait_args = trait_args?;
                let args = self.args(arguments(left), &[], false)?;
                let (of_trait, item) = (self.outside.trait_of(def), self.outside.def(def));
                Ty::Projection { of, of_trait, trait_args, item, args }
            }
            DefKind::Trait if left == 0 && at.kind() == NodeKind::Path => {
                if all.edition(&at) >= Edition::E2021 {
                    return Err("a trait in the place of a type");
                }
                let binds = self.declare(&[], at.number(), &[]);
                let (def, args) = self.trait_path(at)?;
                Ty::Dyn(self.written.bounds.add([Bound::Trait(def, args, binds)]), self.default_lifetime())
            }
            _ => return Err("another path"),
        })
    }

    fn param(&self, node: u32) -> Reads<ParamId> {
        self.declared.params.get(&node).copied().ok_or("a parameter that nobody declared")
    }

    /// The lifetimes that a path leaves out.
    fn elided(&self, at: At<'a>) -> Vec<names::Lifetime> {
        if self.written.is_body { Vec::new() } else { self.all.lifetimes(at.number()).collect() }
    }

    fn default_lifetime(&self) -> Lifetime {
        if self.written.is_body { Lifetime::Static } else { Lifetime::Default }
    }

    fn lifetime(&self, node: u32) -> Reads<Lifetime> {
        if self.written.is_body {
            return Ok(Lifetime::Static);
        }
        self.lifetime_of(self.all.lifetimes(node).next().ok_or("a lifetime without a meaning")?)
    }

    fn lifetime_of(&self, lifetime: names::Lifetime) -> Reads<Lifetime> {
        Ok(match lifetime {
            names::Lifetime::Static => Lifetime::Static,
            names::Lifetime::Param(node) => Lifetime::Param(self.param(node)?),
            names::Lifetime::Hidden(place) => {
                let owner = self.all.meanings.hidden[place as usize];
                if self.in_impl_trait == Some(owner) && !self.outside.has_feature("anonymous_lifetime_in_impl_trait") {
                    return Err("a lifetime without a name in `impl Trait`");
                }
                Lifetime::Param(self.declared.hidden[place as usize].ok_or("a parameter that nobody declared")?)
            }
            names::Lifetime::Inferred | names::Lifetime::Error => return Err("a lifetime that is left out"),
        })
    }

    // Arguments and bounds.

    /// The arguments of a name, behind the lifetimes that it leaves out. Only a trait can have those of a function.
    fn args(&mut self, at: Option<At<'a>>, elided: &[names::Lifetime], is_trait: bool) -> Reads<Args> {
        let args = self.complete(|this| this.written_args(at, elided, is_trait))?;
        Ok(Args { is_open: self.is_open && args.list.is_empty(), ..args })
    }

    fn written_args(&mut self, at: Option<At<'a>>, elided: &[names::Lifetime], is_trait: bool) -> Reads<Args> {
        let mut list = Vec::with_capacity(elided.len());
        for &lifetime in elided {
            list.push(Arg::Lifetime(self.lifetime_of(lifetime)?));
        }
        let mut constraints = Vec::new();
        let parts = at.map_or_else(Vec::new, |at| self.whole.list(&at));
        match at.map(|at| at.kind()) {
            None => {}
            Some(NodeKind::Args) => {
                for part in parts {
                    list.push(match part.kind() {
                        NodeKind::AssocArg => {
                            constraints.push(self.constraint(part)?);
                            continue;
                        }
                        NodeKind::Lifetime if self.written.is_body => continue,
                        NodeKind::Lifetime => Arg::Lifetime(self.lifetime(part.number())?),
                        NodeKind::ConstArg => Arg::Const(self.constant_in(part)),
                        NodeKind::InferType if self.written.is_body => Arg::Hole,
                        NodeKind::InferType => return Err("an argument that is left out"),
                        _ => self.type_or_constant(part),
                    });
                }
            }
            Some(NodeKind::ParenArgs) if is_trait => {
                let (output, inputs): (Vec<_>, Vec<_>) =
                    parts.into_iter().partition(|part| part.kind() == NodeKind::Output);
                // An input has a node of its own if it has a name, which means nothing.
                let ty = |input: At<'a>| match input.kind() {
                    NodeKind::Param => self.whole.list(&input).last().copied().unwrap_or(input),
                    _ => input,
                };
                let inputs: Vec<_> = inputs.into_iter().map(ty).collect();
                let inputs: Vec<_> = inputs.into_iter().map(|ty| self.ty(ty)).collect();
                let inputs = self.written.lists.add(inputs);
                list.push(Arg::Type(self.written.add_type(Ty::Tuple(inputs))));
                let output = match output.first() {
                    Some(&output) => self.only_type(output),
                    None => self.written.add_type(Ty::Tuple(Many::NONE)),
                };
                let item = self.outside.name("Output");
                constraints.push(Constraint { item, args: Args::NONE, says: Says::Is(output) });
            }
            Some(NodeKind::ElidedArgs) => return Err("the type that a function returns"),
            Some(_) => return Err("arguments of a function for something else"),
        }
        Ok(Args {
            list: self.written.args.add(list),
            constraints: self.written.constraints.add(constraints),
            is_open: false,
        })
    }

    /// A name alone can be that of a constant.
    fn type_or_constant(&mut self, at: At<'a>) -> Arg {
        let found = self.all.meaning(at.number()).filter(|found| at.is_name() && found.left == 0);
        Arg::Const(match found.map(|found| found.def) {
            Some(def) if def.kind == DefKind::ConstantParam => {
                self.param(def.number).map_or_else(Const::Other, Const::Param)
            }
            Some(def)
                if matches!(
                    def.kind,
                    DefKind::Constant
                        | DefKind::Static
                        | DefKind::Function
                        | DefKind::UnitConstructor
                        | DefKind::TupleConstructor
                        | DefKind::MemberConstant
                        | DefKind::MemberFunction
                        | DefKind::SelfConstructor
                        | DefKind::Local
                ) =>
            {
                self.outside.constant(at.number())
            }
            _ => return Arg::Type(self.ty(at)),
        })
    }

    /// `Item = u8` or `Item: Copy`.
    fn constraint(&mut self, at: At<'a>) -> Reads<Constraint> {
        let is_args =
            |part: &At<'a>| matches!(part.kind(), NodeKind::Args | NodeKind::ParenArgs | NodeKind::ElidedArgs);
        let parts = self.whole.list(&at);
        let args = self.args(parts.first().copied().filter(is_args), &[], false)?;
        let what = parts.iter().find(|part| !is_args(part)).copied().ok_or("a clause about nothing")?;
        let says = match what.kind() {
            NodeKind::Bounds => Says::Has(self.bounds(what)),
            NodeKind::ConstArg => Says::Other("an associated constant that is given"),
            _ => Says::Is(self.ty(what)),
        };
        Ok(Constraint { item: self.outside.name(at.text()), args, says })
    }

    fn bounds(&mut self, at: At<'a>) -> Many<Bound> {
        let all = self.whole.list(&at);
        self.all_bounds(&all)
    }

    fn all_bounds(&mut self, all: &[At<'a>]) -> Many<Bound> {
        let mut bounds = Vec::with_capacity(all.len());
        for &one in all {
            bounds.push(match one.kind() {
                NodeKind::TraitBound => self.bound(one),
                NodeKind::Lifetime => self.lifetime(one.number()).map_or_else(Bound::Other, Bound::Outlives),
                NodeKind::UseBound => continue,
                _ => Bound::Other("another bound"),
            });
        }
        self.written.bounds.add(bounds)
    }

    fn bound(&mut self, at: At<'a>) -> Bound {
        let binds = self.binder(at);
        let Some(path) = find(&self.whole.list(&at), NodeKind::Path) else { return Bound::Other("another bound") };
        let of = self.all.meaning(path.number()).filter(|found| found.left == 0 && found.def.kind == DefKind::Trait);
        let Some(of) = of else { return Bound::Other("an alias of traits") };
        if at.has(tree::CONST) {
            return Bound::Other("a `const` bound");
        }
        if at.has(tree::ASYNC) {
            return Bound::Other("an `async` bound");
        }
        if at.has(tree::MAYBE) {
            return Bound::Maybe(self.outside.def(of.def));
        }
        if at.has(tree::NEGATIVE) {
            return Bound::Other("a negative bound");
        }
        self.trait_path(path).map_or_else(Bound::Other, |(def, args)| Bound::Trait(def, args, binds))
    }

    /// A trait with its arguments.
    fn trait_path(&mut self, at: At<'a>) -> Reads<(Def, Args)> {
        let found = self.all.meaning(at.number()).filter(|found| found.left == 0 && found.def.kind == DefKind::Trait);
        let found = found.ok_or("an `impl` for something else")?;
        if (1..at.names()).any(|place| at.name(place).is_some_and(|(_, arguments)| arguments.is_some())) {
            return Err("arguments of something that has none");
        }
        let elided = self.elided(at);
        let arguments = at.name(0).and_then(|(_, arguments)| arguments);
        Ok((self.outside.def(found.def), self.args(arguments, &elided, true)?))
    }

    // Constants.

    fn constant_in(&mut self, at: At<'a>) -> Const {
        // Scalpel knows it by the node that is written there, which can be a call.
        match self.whole.first(&at) {
            Some(value) => self.constant(value),
            None => Const::Other("a constant without a value"),
        }
    }

    fn constant(&mut self, at: At<'a>) -> Const {
        let name = self.whole.only_name(at).and_then(|name| self.all.meaning(name.number()));
        match name.map(|found| found.def) {
            Some(def) if def.kind == DefKind::ConstantParam => {
                self.param(def.number).map_or_else(Const::Other, Const::Param)
            }
            _ if at.kind() == NodeKind::Underscore && self.written.is_body => Const::Hole,
            _ if at.kind() == NodeKind::Underscore => Const::Other("a constant that is an argument"),
            _ => self.outside.constant(at.number()),
        }
    }
}

fn param(def: Def, kind: ParamKind) -> Param {
    Param { def, kind, default: None, ty: None, is_impl: false }
}

fn is_param(at: &At<'_>) -> bool {
    matches!(at.kind(), NodeKind::Param | NodeKind::SelfParam)
}

fn is_body(at: &At<'_>) -> bool {
    matches!(at.kind(), NodeKind::Block | NodeKind::Unread)
}

/// What is said behind `extern`, if it is there.
fn abi(parts: &[At<'_>]) -> Option<String> {
    find(parts, NodeKind::Abi).map(|abi| abi.string().unwrap_or_else(|| "C".to_owned()))
}
