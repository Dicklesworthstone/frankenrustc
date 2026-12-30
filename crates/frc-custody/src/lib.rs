//! Custody, the borrow checker (plan §12): here tiers 1 to 3, moves, mutability and the regions of signatures.
//!
//! [`Checker`] takes a [`body::Body`], in which regions are only numbered places in erased types, and
//! [`body::Facts`], which say once per type what an operation demands from them. It accepts or gives a reason, and leaves
//! messages for users to others. Spike K8 measures what it costs and compares it with `rustc` (plan §12.10).
//!
//! [`patterns`] looks whether the patterns of a type-checked function fit every value, and [`build`] makes such a body out
//! of it. Spike K10 compares both results with `rustc`'s.
//!
//! What a closure leaves to the body around it follows `rustc_borrowck/src/region_infer/region_context.rs` and
//! `rustc_borrowck/src/type_check/free_region_relations.rs` at 6f5af70d5 (MIT or Apache-2.0).

pub mod body;
pub mod build;
mod collect;
mod live;
mod loans;
mod moves;
pub mod patterns;
mod places;
mod regions;

use body::{Body, Borrow, Facts, Generic, Point, STATIC, SlotKind, Ty};
use collect::{Collected, What};
use live::Live;
use loans::Loans;
pub use loans::Tiers;
use moves::Moves;
use regions::Regions;

/// Why a body is not accepted.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Fault {
    /// Nobody told how the second type becomes the third one. The number is a [`body::Cast::kind`].
    NotRelated(u8, Ty, Ty),
    /// Nobody told what calling a value of this type demands.
    NotCallable(Ty),
    /// No regions make this action correct, because of a type with a `for`.
    Impossible(Point),
    /// Something is used that may have no value.
    Moved(Point),
    /// Something is moved that has to stay whole.
    NotMovable(Point),
    /// Something is changed that is not `mut`.
    NotMutable(Point),
    /// The first region of the signature has to outlive the second one, and the signature does not say so. Region 0 is
    /// `'static`, and the others are [`Body::universals`].
    Outlives(u32, u32),
    /// A generic parameter has to outlive a region of the signature.
    Generic(Generic, u32),
    /// The loan made at the first point is alive at the second one, which touches what is borrowed, or where a coroutine
    /// stops that may move with what is borrowed in it.
    Conflict { loan: Point, at: Point },
}

/// What a closure leaves to the body around it. Region 0 is `'static`, and the others are the closure's
/// [`Body::universals`].
#[derive(Clone, Default, PartialEq, Eq, Debug)]
pub struct Needs {
    pub outlives: Vec<(u32, u32)>,
    pub generics: Vec<(Generic, u32)>,
}

#[derive(Clone, Default, PartialEq, Eq, Debug)]
pub struct Accepted {
    pub needs: Needs,
    pub tiers: Tiers,
}

/// A loan and the points where it ends because its region does.
pub type Scope = (Point, Vec<Point>);

/// Keeps its memory from one body to the next.
#[derive(Default)]
pub struct Checker {
    /// Follows loans through the function like Polonius, as nightly compilers do. Otherwise the rule is that of stable ones.
    pub is_flow_sensitive: bool,
    collected: Collected,
    moves: Moves,
    live: Live,
    regions: Regions,
    loans: Loans,
    crowded: Vec<bool>,
}

impl Checker {
    /// Checks a body. The needs are those of the closures in it, by the numbers in [`body::Value::Closure`].
    pub fn check(&mut self, facts: &Facts, needs: &[Needs], body: &Body) -> Result<Accepted, Fault> {
        self.prepare(facts, needs, body)?;
        self.places(facts, body)?;
        let needs = self.signature(body)?;
        let Checker { is_flow_sensitive, collected, moves, live, regions, loans, .. } = self;
        let tiers = loans.check(facts, body, (collected, moves), live, regions, *is_flow_sensitive)?;
        Ok(Accepted { needs, tiers })
    }

    /// The scopes of all loans by the rule of stable compilers, whatever the verdict is.
    pub fn scopes(&mut self, facts: &Facts, needs: &[Needs], body: &Body) -> Result<Vec<Scope>, Fault> {
        self.prepare(facts, needs, body)?;
        let Checker { collected, moves, live, regions, .. } = self;
        let mut set = Vec::new();
        let scope = |loan: &collect::Loan| {
            let is_everywhere = loans::points(facts, body, (collected, moves), live, regions, loan, &mut set);
            (loan.point, if is_everywhere { Vec::new() } else { loans::ends(body, live, loan, &set) })
        };
        Ok(collected.loans.iter().map(scope).collect())
    }

    fn prepare(&mut self, facts: &Facts, needs: &[Needs], body: &Body) -> Result<(), Fault> {
        collect::collect(facts, needs, body, &mut self.collected)?;
        self.moves.check(facts, body, &self.collected.events)?;
        self.live.start(body, &self.collected.uses);
        self.regions.start(self.collected.regions(), &self.collected.outlives);
        Ok(())
    }

    /// Checks what may be moved and changed.
    fn places(&mut self, facts: &Facts, body: &Body) -> Result<(), Fault> {
        for event in &self.collected.events {
            let place = event.place;
            let needs_mut = match event.what {
                What::Move if place.len != 0 && !places::is_movable(facts, body, place) => {
                    return Err(Fault::NotMovable(event.point));
                }
                What::Assign | What::Return(_) | What::Given | What::Raw(true) => true,
                What::Borrow(borrow) if borrow.is_unique() => true,
                _ => continue,
            };
            let is_captured = event.what == What::Borrow(Borrow::Captured);
            if needs_mut && !places::is_mutable(facts, body, place, is_captured) {
                let is_first_value = place.len == 0
                    && matches!(event.what, What::Assign | What::Return(_) | What::Given)
                    && !places::is_assigned_before(body, &self.live, place.local.0, event.point);
                if !is_first_value {
                    return Err(Fault::NotMutable(event.point));
                }
            }
        }
        Ok(())
    }

    /// Checks that the body demands nothing from the regions of its signature that the caller does not know.
    ///
    /// If a class has only one of them, there is nothing to ask (plan §12.6).
    fn signature(&mut self, body: &Body) -> Result<Needs, Fault> {
        let Checker { collected, regions, crowded, .. } = self;
        let universals = collected.universals;
        crowded.clear();
        crowded.resize(universals as usize + 1, false);
        for region in 1..=universals {
            let class = regions.class(region);
            if class != region {
                crowded[class as usize] = true;
                crowded[region as usize] = true;
            }
        }

        let mut needs = Needs::default();
        let is_known =
            |longer: u32, shorter: u32| longer == 0 || longer == shorter || is_outlived(body, longer, shorter);
        // Whether the first region outlives the second one if everything holds that this body demands.
        let holds = |regions: &mut Regions, longer: u32, shorter: u32| {
            let mut inside = regions.outlived(&collected.outlives, shorter).to_vec();
            inside.retain(|&region| region <= universals);
            let around = regions.outlived(&collected.outlives, longer);
            inside.into_iter().all(|one| around.iter().any(|&two| two <= universals && is_known(two, one)))
        };
        for region in (1..=universals).filter(|&region| crowded[region as usize]) {
            let is_missing = |shorter: &u32| *shorter <= universals && !is_known(region, *shorter);
            let missing: Vec<u32> =
                regions.outlived(&collected.outlives, region).iter().copied().filter(is_missing).collect();
            let Some(&first) = missing.first() else { continue };
            let longer = outer(body, region, false);
            if longer.is_empty() {
                return Err(Fault::Outlives(region, first));
            }
            for shorter in missing {
                let shorter = outer(body, shorter, true);
                let pairs = longer.iter().flat_map(|&longer| shorter.iter().map(move |&shorter| (longer, shorter)));
                let mut pairs: Vec<_> = pairs.collect();
                // One of them is enough, but nothing says which. If some hold in this body anyway, these are the ones.
                if pairs.len() > 1 {
                    let chosen = pairs.iter().copied().filter(|&(longer, shorter)| holds(regions, longer, shorter));
                    let chosen: Vec<_> = chosen.collect();
                    if !chosen.is_empty() {
                        pairs = chosen;
                    }
                }
                for pair in pairs {
                    if !needs.outlives.contains(&pair) {
                        needs.outlives.push(pair);
                    }
                }
            }
        }
        for &(generic, region) in &collected.generics {
            if regions.class(region) > universals {
                continue;
            }
            let reached = regions.outlived(&collected.outlives, region);
            let reached: Vec<u32> = reached.iter().copied().filter(|&region| region <= universals).collect();
            let bounds = body.generics.iter().filter(|(other, _)| *other == generic).map(|&(_, slot)| number(slot));
            let is_enough = |bound: u32| reached.iter().all(|&region| is_known(bound, region));
            if reached.is_empty()
                || bounds.clone().any(is_enough)
                || bounds.clone().any(|one| holds(regions, one, region))
            {
                continue;
            }
            if body.outer.is_none() {
                return Err(Fault::Generic(generic, reached[0]));
            }
            for region in reached {
                for region in outer(body, region, true) {
                    if !needs.generics.contains(&(generic, region)) {
                        needs.generics.push((generic, region));
                    }
                }
            }
        }
        Ok(needs)
    }
}

/// The number of a region of the signature.
fn number(slot: body::Slot) -> u32 {
    match slot.kind() {
        SlotKind::Static => 0,
        SlotKind::Universal(n) => 1 + n,
        SlotKind::Local(_) => unreachable!("a signature has no other regions"),
    }
}

/// Whether the signature says that the first region outlives the second one, or even `'static`.
fn is_outlived(body: &Body, longer: u32, shorter: u32) -> bool {
    body.universals[longer as usize - 1].iter().any(|&known| known == STATIC || number(known) == shorter)
}

/// The regions that the body around a closure knows and that stand for one that only the closure knows: those that it
/// outlives, or with `longer`, those that outlive it. A region that is known outside stands for itself.
fn outer(body: &Body, region: u32, longer: bool) -> Vec<u32> {
    let known = body.outer.unwrap_or(0);
    if region <= known {
        return vec![region];
    }
    let is_near = |other: &u32| {
        if longer { is_outlived(body, *other, region) } else { is_outlived(body, region, *other) }
    };
    let found: Vec<u32> = (1..=known).filter(is_near).collect();
    if found.is_empty() && longer {
        return vec![0];
    }
    // A region that another one stands for as well is not needed.
    let stands_behind = |region: u32, other: u32| {
        let (one, two) = if longer { (region, other) } else { (other, region) };
        other != region && is_outlived(body, one, two) && !(is_outlived(body, two, one) && region < other)
    };
    found.iter().copied().filter(|&region| !found.iter().any(|&other| stands_behind(region, other))).collect()
}
