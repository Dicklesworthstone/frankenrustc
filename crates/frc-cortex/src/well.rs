//! Whether types are well formed: they satisfy what the definitions of their parts ask for. The checks of items and those of
//! bodies share this.
//!
//! What has to hold follows `rustc_trait_selection/src/traits/wf.rs` at 6f5af70d5 (MIT or Apache-2.0). rustc leaves out what
//! mentions the lifetimes of a `for<'a>`, and this does not, so it may ask for more.

use std::collections::HashSet;

use frc_base::{Flags, Term};

use crate::facts::{Clause, Fast, Known, Loader, ParamKind};
use crate::home::is_sized_by_kind;
use crate::infer::{Checks, Goal, Infer, Stop};
use crate::solve::Answer;
use crate::types::{Def, Kind};

/// Types that are well formed: everywhere, because they mention no parameters, and in the current item.
pub(crate) type Fine = [HashSet<Term, Fast>; 2];

impl<L: Loader> Infer<'_, '_, L> {
    /// Something has to hold here.
    pub fn hold(&mut self, clause: Clause) -> Checks<()> {
        if self.environment.contains(&clause) {
            return Ok(());
        }
        let goal = match clause {
            Clause::Trait(goal) if !self.types.has(goal, Flags::INFER) => goal,
            _ => {
                self.register(Goal::Clause(clause));
                return Ok(());
            }
        };
        let answer = self.prove(goal)?;
        if answer != Answer::Yes {
            self.refused.push(goal);
        }
        match answer {
            Answer::Yes => Ok(()),
            Answer::No => Err(Stop::Mismatch("a clause does not hold")),
            Answer::Maybe => Err(Stop::Unknown("a clause stays open")),
        }
    }

    pub fn hold_known(&mut self, of: Known, ty: Term) -> Checks<()> {
        let of = self.world.known(of).ok_or(Stop::Unsupported("a trait that `core` does not have"))?;
        let goal = self.types.make(Kind::Trait, of.0, &[ty]);
        self.hold(Clause::Trait(goal))
    }

    /// Whether the size of a type is plain to see. All others have to be proven to have one.
    pub fn is_plainly_sized(&self, ty: Term) -> bool {
        let view = self.types.view(ty);
        match Kind::of(&view) {
            Kind::Adt => self.world.adt(Def(view.data())).sized_if.is_none(),
            Kind::Tuple => self.types.args(ty).last().is_none_or(|&last| self.is_plainly_sized(last)),
            Kind::IntVar | Kind::FloatVar => true,
            kind => is_sized_by_kind(kind),
        }
    }

    pub fn sized(&mut self, ty: Term) -> Checks<()> {
        let ty = self.normal(ty)?;
        if self.is_plainly_sized(ty) { Ok(()) } else { self.hold_known(Known::Sized, ty) }
    }

    /// Whether the arguments in a type are what its definitions ask for. Associated types may be as they are written.
    pub fn well(&mut self, ty: Term) -> Checks<()> {
        let view = self.types.view(ty);
        let (kind, def) = (Kind::of(&view), Def(view.data()));
        // What asks for nothing, or for something without parameters, which is checked where that is written.
        if view.is_empty() && !matches!(kind, Kind::Dyn | Kind::FnDef) {
            return Ok(());
        }
        let list = usize::from(self.is_special || view.flags().has_any(Flags::PARAM));
        if self.fine[list].contains(&ty) {
            return Ok(());
        }
        let args = self.types.args(ty);
        let world = self.world;
        match kind {
            // What it holds was checked in the body.
            Kind::Closure | Kind::Coroutine => return Ok(()),
            Kind::FnDef => {
                self.well_named(def, &args)?;
                for &part in &world.signature(def).unsized_parts {
                    let part = self.instance(part, &args)?;
                    self.sized(part)?;
                }
                self.fine[list].insert(ty);
                return Ok(());
            }
            Kind::Adt | Kind::Alias | Kind::Rigid | Kind::Opaque => {
                self.constants(def, &args)?;
                self.fits(world.clauses(def), &args)?;
            }
            Kind::Slice | Kind::Pattern => self.sized(args[0])?,
            Kind::Array => {
                self.sized(args[0])?;
                self.constant(args[1], self.types.common.usize)?;
            }
            Kind::Tuple => {
                for &part in &args[..args.len() - 1] {
                    self.sized(part)?;
                }
            }
            Kind::Dyn => {
                let shape = world.shape(def.0);
                if let Some(principal) = shape.principal {
                    let rules = world.dyn_rules(principal)?;
                    if !rules.is_allowed {
                        return Err(Stop::Mismatch("a trait that no `dyn` type can have"));
                    }
                    if !rules.types.iter().all(|one| shape.types.contains(one)) {
                        return Err(Stop::Mismatch("a `dyn` type without all associated types"));
                    }
                    let args = self.principal_args(ty, shape.args);
                    self.constants(principal, &args)?;
                }
            }
            _ => {}
        }
        for arg in args {
            self.well(arg)?;
        }
        self.fine[list].insert(ty);
        Ok(())
    }

    /// Whether the arguments of a function or constant that a body names are fine. Its clauses hold since it was named.
    pub fn well_named(&mut self, of: Def, args: &[Term]) -> Checks<()> {
        self.constants(of, args)?;
        if args.iter().any(|&arg| self.may_be_foreign(arg)) {
            // The type was not known when the clauses were asked for, and only `MetaSized` had an answer nevertheless.
            self.fits(self.world.clauses(of), args)?;
        }
        args.iter().try_for_each(|&arg| self.well(arg))
    }

    /// Whether a type may be an `extern` type, or a struct that ends with one.
    fn may_be_foreign(&self, ty: Term) -> bool {
        match self.types.kind(ty) {
            Kind::Foreign => true,
            Kind::Adt => self.world.adt(self.types.def(ty)).sized_if.is_some(),
            _ => false,
        }
    }

    /// Whether clauses hold for these arguments.
    pub fn fits(&mut self, clauses: &[Clause], args: &[Term]) -> Checks<()> {
        let sized = self.world.known(Known::Sized);
        for &clause in clauses {
            if let Clause::Trait(of) = clause {
                let me = self.types.view(self.types.arg(of, 0));
                if Some(self.types.def(of)) == sized && Kind::of(&me) == Kind::Param {
                    self.sized(args[me.data() as usize])?;
                    continue;
                }
            }
            let clause = self.clause(clause, args)?;
            self.hold(clause)?;
        }
        Ok(())
    }

    /// Whether the constants among the arguments for an item have the right types. Values are computed for the type that
    /// they need, so this looks at parameters.
    pub fn constants(&mut self, of: Def, args: &[Term]) -> Checks<()> {
        let world = self.world;
        let generics = world.generics(of);
        let is_const = |&(kind, _): &(&ParamKind, &Term)| *kind == ParamKind::Const;
        let given: Vec<_> = generics.params.iter().zip(args).filter(is_const).map(|(_, &arg)| arg).collect();
        if !given.iter().any(|&arg| self.types.kind(arg) == Kind::Param) {
            return Ok(());
        }
        let outer = generics.parent.map_or(&[][..], |parent| world.const_types(parent));
        let wanted = outer.iter().chain(world.const_types(of));
        given.into_iter().zip(wanted).try_for_each(|(given, &wanted)| self.constant(given, wanted))
    }

    pub fn constant(&self, given: Term, wanted: Term) -> Checks<()> {
        let view = self.types.view(given);
        if Kind::of(&view) != Kind::Param {
            return Ok(());
        }
        let number = view.data() as usize;
        let mut around = self.within;
        while let Some(item) = around {
            let generics = self.world.generics(item);
            if (generics.outer..generics.params.len()).contains(&number) {
                let before = generics.params[generics.outer..number].iter();
                let place = before.filter(|&&kind| kind == ParamKind::Const).count();
                let Some(&ty) = self.world.const_types(item).get(place) else { break };
                return if ty == wanted { Ok(()) } else { Err(Stop::Mismatch("a constant of another type")) };
            }
            around = generics.parent;
        }
        Err(Stop::Unsupported("a constant that no item here declares"))
    }
}
