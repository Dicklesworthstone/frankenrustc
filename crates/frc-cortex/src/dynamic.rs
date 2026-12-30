//! Which traits of this crate may have a `dyn` type, and what such a type has to say.
//!
//! The rules follow `rustc_trait_selection/src/traits/dyn_compatibility.rs` at 6f5af70d5 (MIT or Apache-2.0).

use frc_base::{Flags, Term};

use crate::collect::{Abroad, Fact};
use crate::facts::{Clause, DynRules, Loader, ParamKind};
use crate::home::Home;
use crate::infer::Checks;
use crate::types::{Def, Kind, Types};
use crate::wellformed::NO_OUTLINE;
use crate::written::{ItemKind, MemberKind, Place};

impl<A: Abroad + Loader> Home<'_, '_, A> {
    pub(crate) fn rules_for_dyn(&self, of: Def) -> Checks<DynRules> {
        let sized = self.outline.sizes.sized;
        // The trait itself and its supertraits. Associated types of these do not count as `Self`.
        let mut all = vec![of];
        for fact in &self.outline.any_supers(of).clauses.list {
            let types = self.types.borrow();
            if let Fact::Trait(part) = *fact
                && is_self(&types, types.arg(part.term, 0))
            {
                all.push(types.def(part.term));
            }
        }
        let mut is_allowed = true;
        for &one in &all {
            is_allowed = is_allowed
                && match self.outline.any_supers(one).fits_dyn {
                    Some(known) => known,
                    None => one != sized && self.fits_dyn(one)?,
                };
        }
        let mut needed = Vec::new();
        for one in all {
            for member in self.outline.any_supers(one).members.iter().filter(|one| one.kind == MemberKind::Type) {
                let generics = self.generics(member.def);
                let clauses = self.clauses(member.def);
                let types = self.types.borrow();
                let is_for_sized = |clause: &Clause| match *clause {
                    Clause::Trait(of) => types.def(of) == sized && is_self(&types, types.arg(of, 0)),
                    Clause::Projection(..) => false,
                };
                if generics.outer == generics.params.len() && !clauses.iter().any(is_for_sized) {
                    needed.push(member.def);
                }
            }
        }
        Ok(DynRules { is_allowed, types: needed })
    }

    /// Whether a trait of this crate allows it, apart from its supertraits.
    fn fits_dyn(&self, of: Def) -> Checks<bool> {
        let (written, outline) = (self.written, self.outline);
        let sized = outline.sizes.sized;
        let facts = outline.any_supers(of);
        let generics = outline.generics(of).ok_or(NO_OUTLINE)?;
        let itself = {
            let mut types = self.types.borrow_mut();
            let identity = types.identity(&generics.params);
            types.make(Kind::Trait, of.0, &identity)
        };
        let types = &self.types.borrow();
        let mut given = vec![itself];
        for fact in &facts.clauses.list {
            if let Fact::Trait(part) = *fact
                && is_self(types, types.arg(part.term, 0))
            {
                given.push(part.term);
            }
        }
        for fact in &outline.clauses(of).ok_or(NO_OUTLINE)?.list {
            if self.passes_self(types, fact, None) {
                return Ok(false);
            }
        }
        for member in &facts.members {
            let Some(Place::Item(id)) = written.find(member.def) else { return Err(NO_OUTLINE) };
            let is_for_sized = |fact: &Fact| match *fact {
                Fact::Trait(of) => types.def(of.term) == sized && is_self(types, types.arg(of.term, 0)),
                _ => false,
            };
            if outline.clauses(member.def).ok_or(NO_OUTLINE)?.list.iter().any(is_for_sized) {
                continue;
            }
            let own = &written.params[written.item(id).params];
            match written.item(id).kind {
                ItemKind::Function { is_method, .. } => {
                    let pointer = outline.function(member.def).ok_or(NO_OUTLINE)?.pointer.term;
                    let is_general = own.iter().any(|param| param.kind != ParamKind::Region);
                    let mentions = |ty| self.mentions_self(types, ty, Some(&given));
                    let all = types.args(pointer);
                    if !is_method
                        || is_general
                        || !self.leads_to_self(types, all[0])
                        || all[1..].iter().any(|&ty| mentions(ty))
                    {
                        return Ok(false);
                    }
                    // A `dyn` type never has an auto trait unless every type behind it does.
                    let is_auto =
                        |of: Term| is_self(types, types.arg(of, 0)) && outline.any_supers(types.def(of)).is_auto;
                    let asks = |fact: &Fact| match *fact {
                        Fact::Trait(of) if is_auto(of.term) => false,
                        Fact::Trait(of) => types.view(of.term).args().any(mentions),
                        Fact::Projection(of, to) => types.view(of.term).args().any(mentions) || mentions(to.term),
                        _ => false,
                    };
                    if outline.clauses(member.def).ok_or(NO_OUTLINE)?.list.iter().any(asks) {
                        return Ok(false);
                    }
                }
                ItemKind::AssocType { .. } => {
                    let bounds = outline.bounds(member.def).ok_or(NO_OUTLINE)?;
                    if !own.is_empty() || bounds.list.iter().any(|fact| self.passes_self(types, fact, Some(&given))) {
                        return Ok(false);
                    }
                }
                _ => return Ok(false),
            }
        }
        Ok(true)
    }

    /// Whether a method with this type for `self` can be called through a `dyn` type: there is one pointer to `Self`, which
    /// may be pinned. All pointers of `core` and `alloc` for which that is allowed have what they point to first.
    fn leads_to_self(&self, types: &Types<'_>, mut ty: Term) -> bool {
        if is_self(types, ty) {
            return true;
        }
        loop {
            let view = types.view(ty);
            let Some(inner) = view.args().next() else { return false };
            let is_pin = match Kind::of(&view) {
                Kind::Ref => false,
                // A type of this crate is not `#[fundamental]`: that is a feature which is left to rustc.
                Kind::Adt if self.is_local(Def(view.data())) => false,
                Kind::Adt => {
                    let facts = self.outline.abroad.adt(Def(view.data()));
                    facts.is_fundamental && !facts.is_box
                }
                _ => return false,
            };
            if !is_pin {
                return is_self(types, inner);
            }
            ty = inner;
        }
    }

    /// Whether a clause has `Self` as an argument of a trait.
    fn passes_self(&self, types: &Types<'_>, fact: &Fact, given: Option<&[Term]>) -> bool {
        let (Fact::Trait(of) | Fact::Projection(of, _)) = *fact else { return false };
        types.view(of.term).args().skip(1).any(|arg| self.mentions_self(types, arg, given))
    }

    /// `given` has the traits whose associated types may be mentioned.
    fn mentions_self(&self, types: &Types<'_>, ty: Term, given: Option<&[Term]>) -> bool {
        let view = types.view(ty);
        if !view.flags().has_any(Flags::PARAM) {
            return false;
        }
        if Kind::of(&view) == Kind::Alias
            && let Some(given) = given
        {
            let parent = self.generics(Def(view.data())).parent;
            if given.iter().any(|&of| is_type_of(types, parent, ty, of)) {
                return false;
            }
        }
        is_self(types, ty) || view.args().any(|arg| self.mentions_self(types, arg, given))
    }
}

/// Whether an associated type that `parent` declares is one of this trait with these arguments.
pub(crate) fn is_type_of(types: &Types<'_>, parent: Option<Def>, alias: Term, of: Term) -> bool {
    let (alias, of) = (types.view(alias), types.view(of));
    parent == Some(Def(of.data())) && of.args().zip(alias.args()).all(|(one, two)| one == two)
}

/// Whether this is the `Self` of a trait.
fn is_self(types: &Types<'_>, ty: Term) -> bool {
    let view = types.view(ty);
    Kind::of(&view) == Kind::Param && view.data() == 0
}
