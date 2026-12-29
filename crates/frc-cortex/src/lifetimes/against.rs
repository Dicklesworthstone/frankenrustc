//! Compares an item of an `impl` with what the trait declares: whoever knows only the trait has to be able to use the item,
//! whatever the lifetimes are.
//!
//! What is compared follows `rustc_hir_analysis/src/check/compare_impl_item.rs` at 6f5af70d5 (MIT or Apache-2.0).

use frc_base::Term;

use super::{Case, Lifetimes, Role};
use crate::collect::{Abroad, Fact};
use crate::exact::{BOUND, open};
use crate::facts::{Clause, Known, Limit, Loader};
use crate::home::each;
use crate::infer::{Checks, Stop};
use crate::types::{Def, Kind, LOOSE, Types};
use crate::variance::Use;
use crate::wellformed::NO_OUTLINE;
use crate::written::ItemKind;

impl<A: Abroad + Loader> Lifetimes<'_, '_, A> {
    /// Whether the current item fits what the trait declares. `is_free` says that nothing in the item needs anything.
    pub(super) fn compare(&mut self, is_free: bool) -> Checks<()> {
        let Some(declared) = self.declared else { return Ok(()) };
        let (outline, world) = (self.outline, self.infer.world);
        let item = self.written.item(self.current);
        let sized = outline.sizes.sized;
        let types = &self.infer.types;
        let is_plain = outline.clauses(item.def).ok_or(NO_OUTLINE)?.list.iter().all(|fact| match *fact {
            Fact::Trait(of) => types.def(of.term) == sized,
            _ => matches!(fact, Fact::ConstType(..)),
        });
        let pair = match item.kind {
            ItemKind::Function { .. } => {
                let regions = &outline.function(item.def).ok_or(NO_OUTLINE)?.pointer.regions;
                if regions.is_empty() && is_free && is_plain {
                    return Ok(());
                }
                Some((world.signature(item.def).pointer, world.signature(declared).pointer))
            }
            ItemKind::Const { .. } => {
                if outline.whole(item.def).ok_or(NO_OUTLINE)?.regions.is_empty() {
                    return Ok(());
                }
                Some((world.type_of(item.def), world.type_of(declared)))
            }
            _ if is_plain => return Ok(()),
            _ => None,
        };
        let (args, identity) = self.arguments_of(item.def)?;
        let types = &mut self.infer.types;
        let pair = pair.map(|(ours, theirs)| (ours, types.instantiate(theirs, &args)));
        let is_same = pair.is_none_or(|(ours, theirs)| same(types, ours, theirs, &mut Vec::new()));
        if is_same && is_plain {
            return Ok(());
        }

        let parent = item.parent.ok_or(NO_OUTLINE)?;
        let around = self.written.item(parent).def;
        let (ours, theirs) = (world.own(item.def), world.own(declared));
        let types = &mut self.infer.types;
        let says = |clause: &Clause| !matches!(*clause, Clause::Trait(of) if world.is(types.def(of), Known::Sized));
        let is_new = theirs.0.iter().chain(ours.0).any(says);
        let clauses: Vec<_> =
            theirs.0.iter().map(|&clause| each(clause, |term| types.instantiate(term, &args))).collect();
        let limits: Vec<_> = theirs.1.iter().map(|limit| limit.each(|term| types.instantiate(term, &args))).collect();
        // A clause about an associated type is of use only if the type exists.
        let follows = |clause: &Clause| {
            let is_simple = match *clause {
                Clause::Trait(_) => true,
                Clause::Projection(of, _) => world.own(types.def(of)).1.is_empty(),
            };
            is_simple && clauses.contains(clause)
        };
        if is_same && ours.0.iter().all(follows) && ours.1.iter().all(|limit| limits.contains(limit)) {
            return Ok(());
        }

        // What the item itself asks for does not hold for whoever knows only the trait.
        let needs = if is_new {
            let mut all = world.clauses(around).to_vec();
            all.extend(clauses);
            let environment = self.infer.close_over(self.rooms, &all)?;
            self.infer.next_body(environment);
            self.infer.is_special |= self.is_special;
            self.is_ready = true;
            Some(std::mem::take(&mut self.needs[1]))
        } else {
            self.ready()?;
            None
        };
        let given = [(world.limits(around), &identity[..]), (theirs.1, &args[..])];
        let result = self.fits(pair, matches!(item.kind, ItemKind::Function { .. }), ours, &identity, &given);
        if let Some(needs) = needs {
            self.needs[1] = needs;
            self.is_ready = false;
        }
        result
    }

    fn fits(
        &mut self,
        pair: Option<(Term, Term)>,
        is_function: bool,
        (clauses, limits): (&[Clause], &[Limit]),
        identity: &[Term],
        given: &[(&[Limit], &[Term])],
    ) -> Checks<()> {
        self.any.clear();
        self.infer.opened = 0;
        // Whoever calls the item chooses its lifetimes.
        let pair = pair.map(|(ours, theirs)| (self.infer.for_some([ours])[0], theirs));
        let mut normal = pair;
        let asked = self.demanded(|infer| {
            if let Some((ours, theirs)) = &mut normal {
                (*ours, *theirs) = (infer.normal(*ours)?, infer.normal(*theirs)?);
            }
            infer.register_clauses(clauses, identity)?;
            infer.register_limits(limits, identity)
        })?;
        let mut case = Case { given: Vec::new(), asked };
        if let Some((ours, theirs)) = normal {
            self.relate(ours, theirs, Use::SAME, &mut case.asked)?;
        }
        if let Some((ours, theirs)) = pair.filter(|_| is_function) {
            for (of, role) in [(ours, Role::Required), (theirs, Role::Given)] {
                for ty in self.infer.types.args(of) {
                    let (needs, table) = self.needs_of_exact(ty)?;
                    self.put(&needs, table, role, &mut case);
                }
            }
        }
        self.known_from(given, &mut case.given)?;
        self.hold(&case.given, case.asked)
    }

    /// Notes what has to hold so that a type can be used where the other one is expected.
    fn relate(&mut self, one: Term, other: Term, how: Use, asked: &mut Vec<Limit>) -> Checks<()> {
        if one == other || how == Use::NONE {
            return Ok(());
        }
        let types = &self.infer.types;
        let (view, second) = (types.view(one), types.view(other));
        let (kind, data) = (Kind::of(&view), view.data());
        if kind.is_lifetime() && Kind::of(&second).is_lifetime() {
            let is_bound = |term| types.kind(term) == Kind::Late && types.data(term) >= BOUND;
            if is_bound(one) || is_bound(other) {
                return Err(Stop::Unsupported("types that bind different lifetimes"));
            }
            asked.push(match how {
                Use::SAME => Limit::Longer(one, other),
                Use::REVERSED => Limit::Longer(other, one),
                _ => Limit::Equal(one, other),
            });
            return Ok(());
        }
        if (kind, data, view.len()) != (Kind::of(&second), second.data(), second.len()) {
            return Err(Stop::Unsupported("types that differ in more than lifetimes"));
        }
        if matches!(kind, Kind::FnPtr | Kind::Dyn) && (types.has(one, LOOSE) || types.has(other, LOOSE)) {
            // It fits if some lifetimes for its own fit any that there may be for those of the other one.
            for (is_asked, sub, sup) in [(how.is_same(), one, other), (how.is_reversed(), other, one)] {
                if is_asked {
                    let any = &mut self.any;
                    let sup = self.infer.unbind_with(sup, &mut |infer| {
                        let new = infer.types.leaf(Kind::Late, BOUND - 1 - any.len() as u32);
                        any.push((new, infer.opened));
                        new
                    });
                    let sub = self.infer.unbind(sub);
                    self.relate_args(sub, sup, Use::SAME, asked)?;
                }
            }
            return Ok(());
        }
        self.relate_args(one, other, how, asked)
    }

    fn relate_args(&mut self, one: Term, other: Term, how: Use, asked: &mut Vec<Limit>) -> Checks<()> {
        let world = self.infer.world;
        let types = &self.infer.types;
        let (kind, data) = (types.kind(one), types.data(one));
        let (args, others) = (types.args(one), types.args(other));
        let last = args.len().saturating_sub(1);
        for (n, (&one, &other)) in args.iter().zip(&others).enumerate() {
            let how = match kind {
                Kind::Adt => how.inside(world.loader.uses(Def(data))[n]),
                Kind::Ref | Kind::Ptr if n == 0 => how.behind(data == 1),
                Kind::FnPtr if n < last => how.inside(Use::REVERSED),
                Kind::Dyn if n < last => how.inside(Use::EQUAL),
                Kind::Ref | Kind::FnPtr | Kind::Dyn | Kind::Slice | Kind::Array | Kind::Tuple | Kind::Pattern => how,
                _ => how.inside(Use::EQUAL),
            };
            self.relate(one, other, how, asked)?;
        }
        Ok(())
    }

    /// What has to hold so that a method can be called on its `self`. The type is written without lifetimes in the right
    /// form already.
    pub(super) fn receiver(&mut self, method: Def, of: Def) -> Checks<Vec<Limit>> {
        let world = self.infer.world;
        let (pointer, itself) = (world.signature(method).pointer, world.type_of(of));
        let types = &self.infer.types;
        let receiver = types.arg(pointer, 0);
        let mut ty = receiver;
        while ty != itself && types.kind(ty) == Kind::Ref {
            ty = types.arg(ty, 0);
        }
        if ty == itself {
            return Ok(Vec::new());
        }
        self.ready()?;
        self.infer.opened = 0;
        self.demanded(|infer| {
            let itself = infer.normal(itself)?;
            let mut ours = Vec::new();
            let wanted = open(&mut infer.types, itself, &mut ours);
            let mut ty = infer.normal(receiver)?;
            for _ in 0..world.depth {
                let mut theirs = Vec::new();
                if open(&mut infer.types, ty, &mut theirs) == wanted {
                    infer.limits.extend(ours.iter().zip(theirs).map(|(&one, other)| Limit::Equal(one, other)));
                    return Ok(());
                }
                if infer.types.kind(ty) == Kind::Ref {
                    ty = infer.types.arg(ty, 0);
                    continue;
                }
                let target = world.known(Known::DerefTarget);
                let target = target.ok_or(Stop::Unsupported("a trait that `core` does not have"))?;
                let inner = infer.types.make(Kind::Alias, target.0, &[ty]);
                ty = infer.normal(inner)?;
            }
            Err(Stop::Unsupported("a method on something else, because of its lifetimes"))
        })
    }
}

/// Whether two signatures differ in nothing but in the names of their own lifetimes.
fn same(types: &Types<'_>, one: Term, other: Term, names: &mut Vec<(Term, Term)>) -> bool {
    let (view, second) = (types.view(one), types.view(other));
    if !view.flags().has_any(LOOSE) {
        return one == other;
    }
    let is_named = |kind, data| kind == Kind::Late && data < BOUND;
    let (kind, second_kind) = (Kind::of(&view), Kind::of(&second));
    if is_named(kind, view.data()) && is_named(second_kind, second.data()) {
        let known = names.iter().find(|name| name.0 == one || name.1 == other).copied();
        if known.is_none() {
            names.push((one, other));
        }
        return known.is_none_or(|known| known == (one, other));
    }
    (kind, view.data(), view.len()) == (second_kind, second.data(), second.len())
        && view.args().zip(second.args()).all(|(one, other)| same(types, one, other, names))
}
