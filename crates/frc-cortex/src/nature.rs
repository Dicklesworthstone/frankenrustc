//! What building a body asks about types: whether something happens when a value goes away, whether a value is copied, and
//! whether there can be one at all (plan §12, and spike K10 in §26.3).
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
    If(Rc<[Term]>),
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
    /// The module of the body and those around it.
    modules: &'w [Def],
    /// Whether a clause of the body says that something other than a parameter is `Copy`.
    says_copy: bool,
    losses: HashMap<Def, Loss, Fast>,
    existences: HashMap<Def, Exists, Fast>,
    /// For instances: those that mean the same in all bodies, and those of this one.
    lost: [HashMap<Term, bool, Fast>; 2],
    copied: [HashMap<Term, bool, Fast>; 2],
    existing: [HashMap<Term, bool, Fast>; 2],
    /// Whether the module mattered for the last answer about existence.
    is_private: bool,
}

impl<'w, 's, L: Loader> Nature<'w, 's, L> {
    pub fn new(world: &'w World<L>, terms: &'s Terms) -> Self {
        Nature {
            infer: Infer::new(world, Interner::new(terms)),
            modules: &[],
            says_copy: false,
            losses: HashMap::default(),
            existences: HashMap::default(),
            lost: Default::default(),
            copied: Default::default(),
            existing: Default::default(),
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
        for kept in [&mut self.lost, &mut self.copied, &mut self.existing] {
            kept[1].clear();
        }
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
                let copy = self.infer.world.known(Known::Copy).ok_or(Stop::Unsupported("a `core` without `Copy`"))?;
                let goal = self.infer.types.make(Kind::Trait, copy.0, &[ty]);
                let is_copied = match self.infer.prove(goal)? {
                    Answer::Yes => true,
                    Answer::No => false,
                    Answer::Maybe => return Err(Stop::Unknown("whether a type is `Copy`")),
                };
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
                            let part = self.instance(part, &args)?;
                            if self.loses(part, deeper(depth)?)? {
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
            let field = self.instance(field.ty, args)?;
            if self.loses(field, deeper(depth)?)? {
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
                is_always = is_always || self.gather(field.ty, &mut parts, deeper(depth)?)?;
            }
            is_always
        };
        let loss = if is_always { Loss::Always } else { Loss::If(parts.into()) };
        self.losses.insert(adt, loss.clone());
        Ok(loss)
    }

    /// Collects the types in a definition that matter. The result is whether something always happens.
    fn gather(&mut self, ty: Term, parts: &mut Vec<Term>, depth: usize) -> Checks<bool> {
        let types = &self.infer.types;
        match types.kind(ty) {
            Kind::Slice | Kind::Pattern => self.gather(types.arg(ty, 0), parts, deeper(depth)?),
            Kind::Array => match types.known_length(types.arg(ty, 1)) {
                Some(0) => Ok(false),
                Some(_) => self.gather(types.arg(ty, 0), parts, deeper(depth)?),
                None => {
                    parts.push(ty);
                    Ok(false)
                }
            },
            Kind::Tuple => {
                for part in types.args(ty) {
                    if self.gather(part, parts, deeper(depth)?)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            Kind::Adt => {
                let (adt, args) = (types.def(ty), types.args(ty));
                let Loss::If(theirs) = self.loss(adt, deeper(depth)?)? else { return Ok(true) };
                for &part in &*theirs {
                    let part = self.infer.types.instantiate(part, &args);
                    if self.gather(part, parts, deeper(depth)?)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            Kind::Param | Kind::Alias | Kind::Rigid | Kind::Opaque => {
                if !parts.contains(&ty) {
                    parts.push(ty);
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

fn deeper(depth: usize) -> Checks<usize> {
    if depth < DEPTH { Ok(depth + 1) } else { Err(Stop::Unsupported("a type that contains itself")) }
}
