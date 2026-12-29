//! The bounds that a generic associated type has to have. If every other item of the trait uses `Self::Item<'a>` only where
//! `Self: 'a` is known, then the declaration has to say so. Otherwise an `impl` could not rely on it.
//!
//! The rule follows `rustc_hir_analysis/src/check/wfcheck.rs` at 6f5af70d5 (MIT or Apache-2.0).

use frc_base::Term;

use super::{Case, Lifetimes, Role, TOO_SHORT};
use crate::collect::Abroad;
use crate::exact::BOUND;
use crate::facts::{Clause, Limit, Loader, ParamKind};
use crate::infer::{Checks, Stop};
use crate::types::{Def, Kind, Types};
use crate::written::{ItemId, Member, MemberKind, Place};

/// An item of the trait, and what was found out about its bounds until now if it is a generic associated type.
struct Item {
    id: ItemId,
    def: Def,
    kind: MemberKind,
    is_generic: bool,
    required: Vec<Limit>,
}

impl<A: Abroad + Loader> Lifetimes<'_, '_, A> {
    pub(super) fn required(&mut self, members: &[Member]) -> Checks<()> {
        let world = self.infer.world;
        let item = |member: &Member| {
            let Some(Place::Item(id)) = self.written.find(member.def) else { return None };
            let generics = world.generics(member.def);
            let is_generic = member.kind == MemberKind::Type && generics.params.len() > generics.outer;
            Some(Item { id, def: member.def, kind: member.kind, is_generic, required: Vec::new() })
        };
        let types = members.iter().filter(|member| member.kind == MemberKind::Type);
        if !types.filter_map(item).any(|item| item.is_generic) {
            return Ok(());
        }
        let items: Vec<_> = members.iter().filter_map(item).collect();
        let current = self.current;
        let result = self.find_required(items);
        self.turn_to(current);
        result
    }

    fn turn_to(&mut self, item: ItemId) {
        self.current = item;
        self.needs[1].clear();
        self.is_ready = false;
    }

    fn find_required(&mut self, mut items: Vec<Item>) -> Checks<()> {
        loop {
            let mut is_done = true;
            for n in 0..items.len() {
                if !items[n].is_generic {
                    continue;
                }
                let mut common: Option<Vec<Limit>> = None;
                for other in (0..items.len()).filter(|&other| other != n) {
                    if let Some(found) = self.known_where(&items[other], items[n].def)? {
                        match &mut common {
                            Some(common) => common.retain(|limit| found.contains(limit)),
                            None => common = Some(found),
                        }
                    }
                }
                for limit in common.into_iter().flatten() {
                    if !items[n].required.contains(&limit) {
                        items[n].required.push(limit);
                        is_done = false;
                    }
                }
            }
            if is_done {
                break;
            }
        }
        for item in items.iter().filter(|item| !item.required.is_empty()) {
            self.turn_to(item.id);
            let mut given = Vec::new();
            self.known(&mut given)?;
            for &limit in &item.required {
                if !self.follows(&given, limit)? {
                    return Err(Stop::Mismatch("a bound that a generic associated type has to have"));
                }
            }
        }
        Ok(())
    }

    /// What is known about the arguments wherever an item mentions the associated type, as limits for its parameters.
    /// Nothing at all if the item does not mention it.
    fn known_where(&mut self, item: &Item, of: Def) -> Checks<Option<Vec<Limit>>> {
        let world = self.infer.world;
        let (mut all, mut inputs) = (Vec::new(), Vec::new());
        match item.kind {
            MemberKind::Method | MemberKind::Function => {
                all = self.infer.types.args(world.signature(item.def).pointer);
                inputs = all[..all.len() - 1].to_vec();
            }
            MemberKind::Type => {
                let said = world.loader.declared(item.def);
                all.extend(said.clauses.iter().flat_map(|&clause| match clause {
                    Clause::Trait(of) => vec![of],
                    Clause::Projection(of, to) => vec![of, to],
                }));
                all.extend(said.limits.iter().flat_map(|limit| limit.terms()));
            }
            MemberKind::Const => return Ok(None),
        }
        // Lifetimes that a function declares count, and those that a type or a clause binds do not.
        let bound = if item.kind == MemberKind::Type { 0 } else { BOUND };
        let mut found = Vec::new();
        all.iter().for_each(|&term| mentions(&self.infer.types, term, of, bound, &mut found));
        if found.is_empty() {
            return Ok(None);
        }

        self.turn_to(item.id);
        let mut case = Case::default();
        for ty in inputs {
            let (needs, table) = self.needs_of_exact(ty)?;
            self.put(&needs, table, Role::Given, &mut case);
        }
        self.known(&mut case.given)?;
        case.given.extend_from_slice(&item.required);

        let forever = self.infer.types.common.forever;
        let params = &world.generics(of).params;
        let is = |place: usize, kind| params[place] == kind;
        let mut known = Vec::new();
        for &(place, than) in found.iter().filter(|one| is(one.0, ParamKind::Region) && one.1 != forever) {
            let life = self.infer.types.leaf(Kind::Life, place as u32);
            for &(other, term) in &found {
                let limit = if is(other, ParamKind::Type) {
                    let ty = self.infer.normal(term)?;
                    let param = self.infer.types.leaf(Kind::Param, other as u32);
                    (Limit::Type(ty, than), Limit::Type(param, life))
                } else if is(other, ParamKind::Region) && ![than, forever].contains(&term) {
                    (Limit::Longer(term, than), Limit::Longer(self.infer.types.leaf(Kind::Life, other as u32), life))
                } else {
                    continue;
                };
                if !known.contains(&limit.1) && self.follows(&case.given, limit.0)? {
                    known.push(limit.1);
                }
            }
        }
        Ok(Some(known))
    }

    fn follows(&mut self, given: &[Limit], limit: Limit) -> Checks<bool> {
        match self.hold(given, vec![limit]) {
            Ok(()) => Ok(true),
            Err(TOO_SHORT) => Ok(false),
            Err(stop) => Err(stop),
        }
    }
}

/// The arguments of an associated type wherever a term mentions it, each once with its place. Lifetimes from the number
/// `bound` on are left out.
fn mentions(types: &Types<'_>, term: Term, of: Def, bound: u32, found: &mut Vec<(usize, Term)>) {
    let view = types.view(term);
    if Kind::of(&view) == Kind::Alias && view.data() == of.0 {
        for one in view.args().enumerate() {
            let is_bound = types.kind(one.1) == Kind::Late && types.data(one.1) >= bound;
            if !is_bound && !found.contains(&one) {
                found.push(one);
            }
        }
    }
    view.args().for_each(|arg| mentions(types, arg, of, bound, found));
}
