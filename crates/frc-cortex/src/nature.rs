//! What building a body asks about types: whether something happens when a value goes away, whether a value is copied,
//! whether there can be one at all, and whether it can change behind a shared reference (plan §12, and spike K10 in §26.3).
//!
//! The rules follow rustc at 6f5af70d5 (MIT or Apache-2.0): `rustc_ty_utils/src/needs_drop.rs`,
//! `rustc_middle/src/ty/util.rs`, `rustc_middle/src/ty/inhabitedness/mod.rs` and
//! `rustc_middle/src/ty/inhabitedness/inhabited_predicate.rs`.
//!
//! What a definition says about all its instances is found once: which of the types in it still matter when its parameters
//! are known. For most definitions none does.

use std::collections::HashMap;
use std::rc::Rc;

use frc_base::{Interner, Term, Terms};

use crate::facts::{Clause, Fast, Known, Loader, TypeHead, World};
use crate::infer::{Checks, Infer, Stop};
use crate::solve::Answer;
use crate::types::{Def, Kind, Types};

/// No valid type gets this deep. One that contains itself does.
const DEPTH: usize = 200;

/// When something happens as a value of a type goes away.
#[derive(Clone)]
enum Loss {
    Always,
    /// If it does for one of these types.
    If(Rc<[Part]>),
}

/// A type in a definition that matters.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Part {
    ty: Term,
    /// Whether it is a parameter that is the type of a whole field. If that turns out to be a `struct` or an `enum`, what its
    /// definition knows about its own parts counts there, and otherwise only what the body knows.
    is_field: bool,
}

/// When there can be a value.
#[derive(Clone)]
enum Exists {
    Yes,
    No,
    /// If there can be one of this type.
    Of(Term),
    /// Outside of this module, because nobody there knows better.
    Outside(Def),
    All(Rc<[Exists]>),
    Any(Rc<[Exists]>),
}

impl Exists {
    fn all(parts: impl Iterator<Item = Checks<Exists>>) -> Checks<Exists> {
        let mut left = Vec::new();
        for part in parts {
            match part? {
                Exists::Yes => {}
                Exists::No => return Ok(Exists::No),
                part => left.push(part),
            }
        }
        Ok(match left.len() {
            0 => Exists::Yes,
            1 => left.remove(0),
            _ => Exists::All(left.into()),
        })
    }

    fn any(parts: impl Iterator<Item = Checks<Exists>>) -> Checks<Exists> {
        let mut left = Vec::new();
        for part in parts {
            match part? {
                Exists::No => {}
                Exists::Yes => return Ok(Exists::Yes),
                part => left.push(part),
            }
        }
        Ok(match left.len() {
            0 => Exists::No,
            1 => left.remove(0),
            _ => Exists::Any(left.into()),
        })
    }
}

/// Answers for the types of one body after the other. An error means that rustc has to answer.
pub struct Nature<'w, 's, L> {
    infer: Infer<'w, 's, L>,
    /// The same with the clauses of a definition.
    inside: Infer<'w, 's, L>,
    /// The module of the body and those around it.
    modules: &'w [Def],
    /// Whether a clause of the body says that something other than a parameter is `Copy`.
    says_copy: bool,
    losses: HashMap<Def, Loss, Fast>,
    /// The same without what is `Copy` because the clauses of the definition say so.
    known_losses: HashMap<Def, Loss, Fast>,
    existences: HashMap<Def, Exists, Fast>,
    /// For instances: those that mean the same in all bodies, and those of this one.
    lost: [HashMap<Term, bool, Fast>; 2],
    copied: [HashMap<Term, bool, Fast>; 2],
    existing: [HashMap<Term, bool, Fast>; 2],
    frozen: [HashMap<Term, bool, Fast>; 2],
    /// Whether the module mattered for the last answer about existence.
    is_private: bool,
}

impl<'w, 's, L: Loader> Nature<'w, 's, L> {
    pub fn new(world: &'w World<L>, terms: &'s Terms) -> Self {
        Nature {
            infer: Infer::new(world, Interner::new(terms)),
            inside: Infer::new(world, Interner::new(terms)),
            modules: &[],
            says_copy: false,
            losses: HashMap::default(),
            known_losses: HashMap::default(),
            existences: HashMap::default(),
            lost: Default::default(),
            copied: Default::default(),
            existing: Default::default(),
            frozen: Default::default(),
            is_private: false,
        }
    }

    /// Starts with another body. The clauses are all that hold in it.
    pub fn enter(&mut self, environment: &'w [Clause], modules: &'w [Def]) {
        self.infer.next_body(environment);
        self.infer.captures.clear();
        self.modules = modules;
        let types = &self.infer.types;
        self.says_copy = environment.iter().any(|clause| match *clause {
            Clause::Trait(of) => {
                self.infer.world.is(types.def(of), Known::Copy)
                    && !matches!(types.kind(types.arg(of, 0)), Kind::Param | Kind::Rigid | Kind::Opaque)
            }
            Clause::Projection(..) => false,
        });
        for kept in [&mut self.lost, &mut self.copied, &mut self.existing, &mut self.frozen] {
            kept[1].clear();
        }
    }

    /// The clauses of the body that mention no parameter. They count only if nothing else answers.
    pub fn enter_last_resort(&mut self, clauses: &'w [Clause]) {
        self.infer.last_resort = clauses;
        self.infer.is_special |= !clauses.is_empty();
        self.says_copy |= !clauses.is_empty();
    }

    /// What a closure of the body holds. Without that, questions about it have no answer.
    pub fn capture(&mut self, closure: Def, types: Vec<Term>) {
        self.infer.captures.insert(closure, types);
    }

    pub fn types(&self) -> &Types<'s> {
        &self.infer.types
    }

    /// Whether something may happen when a value of this type goes away.
    pub fn needs_drop(&mut self, ty: Term) -> Checks<bool> {
        self.loses(ty, 0)
    }

    pub fn is_copy(&mut self, ty: Term) -> Checks<bool> {
        self.copies(ty, 0)
    }

    /// Whether there can be a value of this type, as far as the module of the body may know.
    pub fn can_exist(&mut self, ty: Term) -> Checks<bool> {
        self.exists(ty, 0)
    }

    /// Whether nothing in a value of this type can change behind a shared reference, but for what pointers in it lead to.
    pub fn is_frozen(&mut self, ty: Term) -> Checks<bool> {
        let types = &self.infer.types;
        let mut inner = ty;
        while let Kind::Array | Kind::Slice | Kind::Pattern = types.kind(inner) {
            inner = types.arg(inner, 0);
        }
        match types.kind(inner) {
            Kind::Bool | Kind::Char | Kind::Int | Kind::Uint | Kind::Float | Kind::Never | Kind::Str => {
                return Ok(true);
            }
            Kind::Ref | Kind::Ptr | Kind::FnDef | Kind::FnPtr => return Ok(true),
            Kind::Closure if !self.infer.captures.contains_key(&types.def(inner)) => return Err(UNKNOWN_CLOSURE),
            _ => {}
        }
        let cache = self.infer.cache(ty);
        if let Some(&known) = self.frozen[cache].get(&ty) {
            return Ok(known);
        }
        let is_frozen = holds(&mut self.infer, Known::Freeze, ty)?;
        self.frozen[cache].insert(ty, is_frozen);
        Ok(is_frozen)
    }

    fn normal(&mut self, ty: Term) -> Checks<Term> {
        let result = self.infer.normal(ty);
        if result.is_err() {
            self.infer.forget_goals();
        }
        result
    }

    /// An instance of a type in a definition.
    fn instance(&mut self, ty: Term, args: &[Term]) -> Checks<Term> {
        let ty = self.infer.types.instantiate(ty, args);
        self.normal(ty)
    }

    fn copies(&mut self, ty: Term, depth: usize) -> Checks<bool> {
        let types = &self.infer.types;
        let kind = types.kind(ty);
        match kind {
            Kind::Bool | Kind::Char | Kind::Int | Kind::Uint | Kind::Float | Kind::Never => Ok(true),
            Kind::Ptr | Kind::FnDef | Kind::FnPtr => Ok(true),
            Kind::Ref => Ok(types.data(ty) == 0),
            Kind::Str | Kind::Slice | Kind::Dyn => Ok(false),
            Kind::Tuple if !self.says_copy => {
                for part in types.args(ty) {
                    if !self.copies(part, deeper(depth)?)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            Kind::Array if !self.says_copy => self.copies(types.arg(ty, 0), deeper(depth)?),
            Kind::Closure if !self.infer.captures.contains_key(&types.def(ty)) => Err(UNKNOWN_CLOSURE),
            _ => {
                let cache = self.infer.cache(ty);
                if let Some(&known) = self.copied[cache].get(&ty) {
                    return Ok(known);
                }
                let is_copied = holds(&mut self.infer, Known::Copy, ty)?;
                self.copied[cache].insert(ty, is_copied);
                Ok(is_copied)
            }
        }
    }

    fn loses(&mut self, ty: Term, depth: usize) -> Checks<bool> {
        let types = &self.infer.types;
        match types.kind(ty) {
            Kind::Bool | Kind::Char | Kind::Int | Kind::Uint | Kind::Float | Kind::Never | Kind::Str => Ok(false),
            Kind::Ref | Kind::Ptr | Kind::FnDef | Kind::FnPtr | Kind::Foreign => Ok(false),
            Kind::Dyn | Kind::Coroutine => Ok(true),
            Kind::Slice | Kind::Pattern => self.loses(types.arg(ty, 0), deeper(depth)?),
            Kind::Array => {
                Ok(types.known_length(types.arg(ty, 1)) != Some(0) && self.loses(types.arg(ty, 0), deeper(depth)?)?)
            }
            Kind::Tuple => self.one_loses(types.args(ty), depth),
            Kind::Closure => {
                let captures = self.infer.captures.get(&types.def(ty)).cloned();
                self.one_loses(captures.ok_or(UNKNOWN_CLOSURE)?, depth)
            }
            Kind::Adt => {
                let cache = self.infer.cache(ty);
                if let Some(&known) = self.lost[cache].get(&ty) {
                    return Ok(known);
                }
                let (adt, args) = (types.def(ty), types.args(ty));
                let is_lost = match self.loss(adt, depth)? {
                    _ if self.says_copy => !self.copies(ty, depth)? && self.loses_directly(adt, &args, depth)?,
                    Loss::Always => true,
                    Loss::If(parts) => {
                        let mut is_lost = false;
                        for &part in &*parts {
                            if self.part_loses(part, &args, deeper(depth)?)? {
                                is_lost = true;
                                break;
                            }
                        }
                        is_lost
                    }
                };
                self.lost[cache].insert(ty, is_lost);
                Ok(is_lost)
            }
            Kind::Param | Kind::Rigid | Kind::Opaque => Ok(!self.copies(ty, depth)?),
            _ => Err(Stop::Unknown("a type that is not known")),
        }
    }

    /// The same for a type in a definition, for these arguments.
    fn part_loses(&mut self, part: Part, args: &[Term], depth: usize) -> Checks<bool> {
        let ty = self.infer.types.instantiate(part.ty, args);
        if !part.is_field || self.infer.types.kind(ty) != Kind::Adt {
            let ty = self.normal(ty)?;
            return self.loses(ty, depth);
        }
        let (adt, args) = (self.infer.types.def(ty), self.infer.types.args(ty));
        let Loss::If(parts) = self.known_loss(adt, depth)? else { return Ok(true) };
        for &part in &*parts {
            if self.part_loses(part, &args, deeper(depth)?)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// The same field by field, for bodies in which a clause may say something about one of them.
    fn loses_directly(&mut self, adt: Def, args: &[Term], depth: usize) -> Checks<bool> {
        let world = self.infer.world;
        let facts = world.adt(adt);
        if self.has_drop(adt) {
            return Ok(true);
        }
        if world.is(adt, Known::ManuallyDrop) || facts.is_union {
            return Ok(false);
        }
        for field in facts.variants.iter().flat_map(|variant| &variant.fields) {
            if self.part_loses(Part { ty: field.ty, is_field: true }, args, deeper(depth)?)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn has_drop(&self, adt: Def) -> bool {
        let world = self.infer.world;
        world.known(Known::Drop).is_some_and(|drop| {
            let head = TypeHead { kind: Kind::Adt, data: adt.0 };
            world.impls(drop).by_head.contains_key(&head)
        })
    }

    fn one_loses(&mut self, parts: Vec<Term>, depth: usize) -> Checks<bool> {
        for part in parts {
            if self.loses(part, deeper(depth)?)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// What all instances of a definition have in common.
    fn loss(&mut self, adt: Def, depth: usize) -> Checks<Loss> {
        if let Some(known) = self.losses.get(&adt) {
            return Ok(known.clone());
        }
        let world = self.infer.world;
        let facts = world.adt(adt);
        let has_drop = self.has_drop(adt);
        let mut parts = Vec::new();
        let is_always = if world.is(adt, Known::ManuallyDrop) {
            false
        } else if has_drop {
            true
        } else {
            let mut is_always = false;
            for field in facts.variants.iter().flat_map(|variant| &variant.fields).filter(|_| !facts.is_union) {
                let field = Part { ty: field.ty, is_field: true };
                is_always = is_always || self.gather(field, &mut parts, deeper(depth)?)?;
            }
            is_always
        };
        let loss = if is_always { Loss::Always } else { Loss::If(parts.into()) };
        self.losses.insert(adt, loss.clone());
        Ok(loss)
    }

    /// The same for a definition that is the type of a field in another one.
    fn known_loss(&mut self, adt: Def, depth: usize) -> Checks<Loss> {
        if let Some(known) = self.known_losses.get(&adt) {
            return Ok(known.clone());
        }
        let mut loss = self.loss(adt, depth)?;
        if let Loss::If(parts) = &loss {
            loss = Loss::If(self.without_copied(adt, parts)?.into());
        }
        self.known_losses.insert(adt, loss.clone());
        Ok(loss)
    }

    /// Leaves out the types that are `Copy` because the clauses of a definition say so. It may be impossible to see that where
    /// the definition is used: `F: File` tells that `F::Word` is `Copy`, but there this type may have another name.
    fn without_copied(&mut self, adt: Def, parts: &[Part]) -> Checks<Vec<Part>> {
        let parts = parts.iter().map(|part| Part { is_field: false, ..*part });
        let inside = &mut self.inside;
        let clauses = inside.world.clauses(adt);
        let is_sized = |clause: &Clause| match *clause {
            Clause::Trait(of) => inside.world.is(inside.types.def(of), Known::Sized),
            Clause::Projection(..) => false,
        };
        if parts.len() == 0 || clauses.iter().all(is_sized) {
            return Ok(parts.collect());
        }
        let environment = inside.close_over(clauses)?;
        inside.next_body(environment);
        let mut left = Vec::new();
        for part in parts {
            let ty = inside.normal(part.ty)?;
            if !holds(inside, Known::Copy, ty)? {
                left.push(part);
            }
        }
        Ok(left)
    }

    /// Collects the types in a definition that matter. The result is whether something always happens.
    fn gather(&mut self, part: Part, parts: &mut Vec<Part>, depth: usize) -> Checks<bool> {
        let types = &self.infer.types;
        let ty = part.ty;
        let inner = |ty| Part { ty, is_field: false };
        match types.kind(ty) {
            Kind::Slice | Kind::Pattern => self.gather(inner(types.arg(ty, 0)), parts, deeper(depth)?),
            Kind::Array => match types.known_length(types.arg(ty, 1)) {
                Some(0) => Ok(false),
                Some(_) => self.gather(inner(types.arg(ty, 0)), parts, deeper(depth)?),
                None => {
                    parts.push(inner(ty));
                    Ok(false)
                }
            },
            Kind::Tuple => {
                for ty in types.args(ty) {
                    if self.gather(inner(ty), parts, deeper(depth)?)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            Kind::Adt => {
                let (adt, args) = (types.def(ty), types.args(ty));
                let depth = deeper(depth)?;
                let loss = if part.is_field { self.known_loss(adt, depth)? } else { self.loss(adt, depth)? };
                let Loss::If(theirs) = loss else { return Ok(true) };
                for &part in &*theirs {
                    let part = Part { ty: self.infer.types.instantiate(part.ty, &args), ..part };
                    if self.gather(part, parts, depth)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            kind @ (Kind::Param | Kind::Alias | Kind::Rigid | Kind::Opaque) => {
                let part = Part { ty, is_field: part.is_field && kind == Kind::Param };
                if !parts.contains(&part) {
                    parts.push(part);
                }
                Ok(false)
            }
            // Nothing in these depends on parameters.
            _ => self.loses(ty, depth),
        }
    }

    fn exists(&mut self, ty: Term, depth: usize) -> Checks<bool> {
        let types = &self.infer.types;
        match types.kind(ty) {
            Kind::Never => Ok(false),
            Kind::Tuple => {
                for part in types.args(ty) {
                    if !self.exists(part, deeper(depth)?)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            Kind::Array => match types.known_length(types.arg(ty, 1)) {
                None | Some(0) => Ok(true),
                Some(_) => self.exists(types.arg(ty, 0), deeper(depth)?),
            },
            Kind::Adt => {
                let adt = types.def(ty);
                let existence = match self.existence(adt, depth)? {
                    Exists::Yes => return Ok(true),
                    Exists::No => return Ok(false),
                    open => open,
                };
                let cache = self.infer.cache(ty);
                if let Some(&known) = self.existing[cache].get(&ty).or_else(|| self.existing[1].get(&ty)) {
                    // Those of all bodies are not private. For the others it does not matter how often this is said.
                    self.is_private |= !self.existing[0].contains_key(&ty);
                    return Ok(known);
                }
                let args = self.infer.types.args(ty);
                let was_private = std::mem::take(&mut self.is_private);
                let exists = self.is_met(&existence, &args, deeper(depth)?)?;
                let cache = if self.is_private { 1 } else { cache };
                self.existing[cache].insert(ty, exists);
                self.is_private |= was_private;
                Ok(exists)
            }
            _ => Ok(true),
        }
    }

    fn is_met(&mut self, existence: &Exists, args: &[Term], depth: usize) -> Checks<bool> {
        match existence {
            Exists::Yes => Ok(true),
            Exists::No => Ok(false),
            &Exists::Of(ty) => {
                let ty = self.instance(ty, args)?;
                self.exists(ty, depth)
            }
            Exists::Outside(module) => {
                self.is_private = true;
                Ok(!self.modules.contains(module))
            }
            Exists::All(parts) => {
                for part in &**parts {
                    if !self.is_met(part, args, depth)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            Exists::Any(parts) => {
                for part in &**parts {
                    if self.is_met(part, args, depth)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
        }
    }

    fn existence(&mut self, adt: Def, depth: usize) -> Checks<Exists> {
        if let Some(known) = self.existences.get(&adt) {
            return Ok(known.clone());
        }
        let facts = self.infer.world.adt(adt);
        let existence = if facts.is_union || facts.may_grow {
            Exists::Yes
        } else {
            let variants = facts.variants.iter().map(|variant| {
                let fields = variant.fields.iter().map(|field| {
                    let existence = self.describe(field.ty, deeper(depth)?)?;
                    match field.visible_in {
                        Some(module) if !facts.is_enum => {
                            Exists::any([Ok(existence), Ok(Exists::Outside(module))].into_iter())
                        }
                        _ => Ok(existence),
                    }
                });
                Exists::all(fields)
            });
            Exists::any(variants)?
        };
        self.existences.insert(adt, existence.clone());
        Ok(existence)
    }

    /// When there can be a value of a type in a definition.
    fn describe(&mut self, ty: Term, depth: usize) -> Checks<Exists> {
        let types = &self.infer.types;
        match types.kind(ty) {
            Kind::Never => Ok(Exists::No),
            Kind::Param | Kind::Alias => Ok(Exists::Of(ty)),
            Kind::Tuple => {
                let parts = types.args(ty);
                Exists::all(parts.into_iter().map(|part| self.describe(part, deeper(depth)?)))
            }
            Kind::Array => {
                let (of, length) = (types.arg(ty, 0), types.known_length(types.arg(ty, 1)));
                match (length, self.describe(of, deeper(depth)?)?) {
                    (Some(0), _) | (_, Exists::Yes) => Ok(Exists::Yes),
                    (Some(_), of) => Ok(of),
                    (None, _) => Ok(Exists::Of(ty)),
                }
            }
            Kind::Adt => Ok(match self.existence(types.def(ty), deeper(depth)?)? {
                known @ (Exists::Yes | Exists::No) => known,
                _ => Exists::Of(ty),
            }),
            _ => Ok(Exists::Yes),
        }
    }
}

const UNKNOWN_CLOSURE: Stop = Stop::Unknown("what a closure captures");

/// Whether a type has a trait.
fn holds<L: Loader>(infer: &mut Infer<'_, '_, L>, of: Known, ty: Term) -> Checks<bool> {
    let of = infer.world.known(of).ok_or(Stop::Unsupported("a trait that `core` does not have"))?;
    let goal = infer.types.make(Kind::Trait, of.0, &[ty]);
    match infer.prove(goal)? {
        Answer::Yes => Ok(true),
        Answer::No => Ok(false),
        Answer::Maybe => Err(Stop::Unknown("whether a type has a trait")),
    }
}

fn deeper(depth: usize) -> Checks<usize> {
    if depth < DEPTH { Ok(depth + 1) } else { Err(Stop::Unsupported("a type that contains itself")) }
}
