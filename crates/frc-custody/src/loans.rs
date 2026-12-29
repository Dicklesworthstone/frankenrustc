//! Whether a loan is still alive when something touches what it borrowed.
//!
//! A loan is alive as long as a region that its own region has to outlive is. The first tier takes the whole class of the
//! region instead, which is never less (plan §12.7). Only loans that it does not accept are looked at more closely: the
//! second tier asks which regions this one has to outlive. That is the rule of stable compilers. The third tier also asks
//! where in the function the loan can get from one region to the next, which is the rule of nightly compilers since they
//! use Polonius. Each tier accepts all that the one before it does.

use crate::Fault;
use crate::body::{Action, Body, Borrow, Facts, Point, Pointer, Step, TypeFacts, Variance};
use crate::collect::{Collected, Loan, NOWHERE, UseKind, What};
use crate::live::{Live, first_missing, has, insert};
use crate::moves::Moves;
use crate::places::{Clash, Depth, overlaps, step_type};
use crate::regions::Regions;

const NONE: u32 = u32::MAX;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum HitKind {
    /// The reference is used for the first time.
    Activation,
    /// Reading is a problem if the reference was used before.
    Read,
    Write,
    /// The place gets a new value, so the loan does not matter any more.
    Kill,
}

/// An action that touches what a loan borrowed.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
struct Hit {
    point: Point,
    kind: HitKind,
}

/// A loan that something touches later, or that has to end with the function.
#[derive(Clone, Copy)]
struct Candidate {
    loan: u32,
    /// Its hits, sorted by point.
    hits: (u32, u32),
    is_two_phase: bool,
    ends_with_body: bool,
    /// The body itself holds what was borrowed, and not something that it only points to.
    is_held: bool,
    /// The start of the points of its class in [`Loans::sets`], or [`NONE`] for all points.
    set: u32,
}

/// How many loans were accepted in which way.
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct Tiers {
    /// Loans that cannot be in conflict, whatever happens: of something behind a shared reference or raw pointer.
    pub ignored: u32,
    /// Nothing touches what was borrowed.
    pub untouched: u32,
    pub by_class: u32,
    pub by_direction: u32,
    pub by_flow: u32,
}

#[derive(Default)]
pub(crate) struct Loans {
    /// The first event of each variable that is borrowed.
    head: Vec<u32>,
    /// The next event of the same variable.
    next: Vec<u32>,
    borrowed: Vec<bool>,
    hits: Vec<Hit>,
    candidates: Vec<Candidate>,
    /// Points where the function ends.
    exits: Vec<Point>,
    /// Points where a coroutine stops, if it may move before it goes on.
    stops: Vec<Point>,
    /// By class: where its points are in `sets`.
    set_of: Vec<u32>,
    sets: Vec<u64>,
    seen: Vec<u32>,
    round: u32,
    stack: Vec<(u32, bool)>,
}

/// Whether anything can happen to what a loan borrowed.
fn matters(facts: &Facts, body: &Body, loan: &Loan, ends: Option<&[bool]>) -> bool {
    let local = loan.place.local.0 as usize;
    let variable = &body.locals[local];
    if ends.is_some_and(|ends| !ends[local]) && !variable.is_mutable {
        return false;
    }
    let mut ty = variable.ty;
    for (n, &step) in body.path(loan.place).iter().enumerate() {
        if step == Step::Deref
            && let Some((Pointer::Shared | Pointer::RawConst | Pointer::RawMut, _)) = facts.ty(ty).deref
            && !(n == 0 && variable.is_thread_local)
        {
            return false;
        }
        ty = step_type(facts, ty, step);
    }
    true
}

/// Where the reference of a two-phase borrow is used for the first time.
fn activation(live: &Live, loan: &Loan) -> Option<Point> {
    let is_use = |&&(point, kind): &&(Point, UseKind)| kind == UseKind::Use && point != loan.point;
    live.uses(loan.to.local.0).iter().find(is_use).map(|&(point, _)| point)
}

impl Loans {
    /// Checks all loans, and says how many were accepted in which way.
    pub fn check(
        &mut self,
        facts: &Facts,
        body: &Body,
        (collected, moves): (&Collected, &Moves),
        live: &mut Live,
        regions: &mut Regions,
        is_flow_sensitive: bool,
    ) -> Result<Tiers, Fault> {
        let mut tiers = Tiers::default();
        if collected.loans.is_empty() {
            return Ok(tiers);
        }
        self.candidates(facts, body, (collected, moves), live, &mut tiers);
        if self.candidates.is_empty() {
            return Ok(tiers);
        }
        self.classes(facts, body, (collected, moves), live, regions);
        let mut set = Vec::new();
        for n in 0..self.candidates.len() {
            let candidate = self.candidates[n];
            if self.conflict(body, live, &collected.loans[candidate.loan as usize], candidate, None).is_none() {
                tiers.by_class += 1;
                continue;
            }
            let loan = &collected.loans[candidate.loan as usize];
            let is_everywhere = points(facts, body, (collected, moves), live, regions, loan, &mut set);
            let whole = (!is_everywhere).then_some(set.as_slice());
            let Some(at) = self.conflict(body, live, loan, candidate, Some(whole)) else {
                tiers.by_direction += 1;
                continue;
            };
            if is_flow_sensitive {
                flow(facts, body, (collected, moves), live, regions, loan, &mut set);
                if self.conflict(body, live, loan, candidate, Some(Some(&set))).is_none() {
                    tiers.by_flow += 1;
                    continue;
                }
            }
            return Err(Fault::Conflict { loan: loan.point, at });
        }
        Ok(tiers)
    }

    fn candidates(
        &mut self,
        facts: &Facts,
        body: &Body,
        (collected, moves): (&Collected, &Moves),
        live: &Live,
        tiers: &mut Tiers,
    ) {
        self.hits.clear();
        self.candidates.clear();
        self.borrowed.clear();
        self.borrowed.resize(body.locals.len(), false);
        let ends = (!body.ends_locals).then(|| {
            let mut ends = vec![false; body.locals.len()];
            for event in &collected.events {
                ends[event.place.local.0 as usize] |= matches!(event.what, What::StorageDead | What::Move);
            }
            ends
        });
        let matters: Vec<bool> =
            collected.loans.iter().map(|loan| matters(facts, body, loan, ends.as_deref())).collect();
        for (loan, _) in collected.loans.iter().zip(&matters).filter(|(_, matters)| **matters) {
            self.borrowed[loan.place.local.0 as usize] = true;
        }
        self.head.clear();
        self.head.resize(body.locals.len(), NONE);
        self.next.clear();
        self.next.resize(collected.events.len(), NONE);
        for (n, event) in collected.events.iter().enumerate().rev() {
            let local = event.place.local.0 as usize;
            if self.borrowed[local] {
                self.next[n] = std::mem::replace(&mut self.head[local], n as u32);
            }
        }
        self.exits.clear();
        self.stops.clear();
        let is_movable = body.coroutine.as_ref().is_some_and(|coroutine| coroutine.is_movable);
        for point in (0..body.blocks.len()).map(|block| body.terminator(block)) {
            match body.actions[point as usize] {
                Action::Return | Action::Resume | Action::Dropped => self.exits.push(point),
                Action::Yield { .. } if is_movable => self.stops.push(point),
                _ => {}
            }
        }

        let is_two_phase = |loan: &Loan| loan.borrow == Borrow::TwoPhase;
        for (n, loan) in (0..).zip(&collected.loans) {
            if !matters[n as usize] || !moves.is_reached(live.block_of(loan.point)) {
                tiers.ignored += 1;
                continue;
            }
            let first = self.hits.len();
            let borrowed = (loan.place, loan.borrow);
            let mut is_touched = false;
            // The loan does not disturb the action that makes it, unless a loop comes back there.
            let skipped = if live.may_repeat(live.block_of(loan.point)) { None } else { Some(loan.point) };
            let mut event = self.head[loan.place.local.0 as usize];
            while event != NONE {
                let what = &collected.events[event as usize];
                event = self.next[event as usize];
                if Some(what.point) == skipped && !matches!(what.what, What::Assign) {
                    continue;
                }
                let hit = |kind| Hit { point: what.point, kind };
                let clash = what.what.clash(loan.borrow);
                if clash != Clash::Never && overlaps(facts, body, borrowed, (what.place, what.what.depth()), false) {
                    is_touched = true;
                    let kind = if clash == Clash::IfActive { HitKind::Read } else { HitKind::Write };
                    self.hits.push(hit(kind));
                }
                if matches!(what.what, What::Assign | What::StorageDead)
                    && overlaps(facts, body, borrowed, (what.place, Depth::Deep), true)
                {
                    self.hits.push(hit(HitKind::Kill));
                }
            }
            let mut is_sorted = true;
            for other in collected.loans.iter().filter(|other| is_two_phase(other)) {
                let is_own = other.point == loan.point;
                if is_own || other.place.local == loan.place.local {
                    let Some(point) = activation(live, other) else { continue };
                    if is_own {
                        self.hits.push(Hit { point, kind: HitKind::Activation });
                    } else if overlaps(facts, body, borrowed, (other.place, Depth::Deep), false) {
                        is_touched = true;
                        self.hits.push(Hit { point, kind: HitKind::Write });
                    }
                    is_sorted = false;
                }
            }
            let is_held = !body.path(loan.place).contains(&Step::Deref);
            let is_thread_local = body.locals[loan.place.local.0 as usize].is_thread_local;
            // This is so for everything that a coroutine holds.
            let ends_with_body = body.ends_locals && (is_thread_local || is_held);
            if !is_touched && !ends_with_body {
                self.hits.truncate(first);
                tiers.untouched += 1;
                continue;
            }
            if !is_sorted {
                self.hits[first..].sort_unstable();
            }
            self.candidates.push(Candidate {
                loan: n,
                hits: (first as u32, self.hits.len() as u32),
                is_two_phase: is_two_phase(loan),
                ends_with_body,
                is_held,
                set: NONE,
            });
        }
    }

    /// Finds the points of the classes of all candidates in one pass over the regions.
    fn classes(
        &mut self,
        facts: &Facts,
        body: &Body,
        (collected, moves): (&Collected, &Moves),
        live: &mut Live,
        regions: &mut Regions,
    ) {
        self.sets.clear();
        self.set_of.clear();
        self.set_of.resize(collected.regions(), NONE);
        for candidate in &mut self.candidates {
            let class = regions.class(collected.loans[candidate.loan as usize].region);
            if class > collected.universals {
                let set = &mut self.set_of[class as usize];
                if *set == NONE {
                    *set = self.sets.len() as u32;
                    self.sets.resize(self.sets.len() + live.words, 0);
                }
                candidate.set = *set;
            }
        }
        if self.sets.is_empty() {
            return;
        }
        let words = live.words;
        for (local, variable) in (0..).zip(&body.locals) {
            let first = collected.first[local as usize];
            for (n, region) in (first..collected.first[local as usize + 1]).enumerate() {
                let set = self.set_of[regions.class(region) as usize];
                if set != NONE {
                    let set = &mut self.sets[set as usize..][..words];
                    add(set, live.sets(body, moves, local), facts.ty(variable.ty), n as u32);
                }
            }
        }
        for (region, &point) in (collected.locals_end()..).zip(&collected.points) {
            if point != NOWHERE {
                let set = self.set_of[regions.class(region) as usize];
                if set != NONE {
                    insert(&mut self.sets[set as usize..][..words], point);
                }
            }
        }
    }

    /// The first point found where the loan is alive and something touches what it borrowed. Without a set, the one of the
    /// class of the loan counts.
    fn conflict(
        &mut self,
        body: &Body,
        live: &Live,
        loan: &Loan,
        candidate: Candidate,
        set: Option<Option<&[u64]>>,
    ) -> Option<Point> {
        let own = (candidate.set != NONE).then(|| &self.sets[candidate.set as usize..][..live.words]);
        let set = set.unwrap_or(own);
        let hits = &self.hits[candidate.hits.0 as usize..candidate.hits.1 as usize];
        let is_alive = |point: Point| set.is_none_or(|set| has(set, point));

        let may_clash =
            hits.iter().any(|hit| matches!(hit.kind, HitKind::Read | HitKind::Write) && is_alive(hit.point));
        let is_alive_at = |points: &[Point]| points.iter().any(|&point| is_alive(point));
        let may_outlast =
            candidate.ends_with_body && is_alive_at(&self.exits) || candidate.is_held && is_alive_at(&self.stops);
        let is_killed_at_once = hits.iter().any(|hit| hit.kind == HitKind::Kill && hit.point == loan.point);
        if !may_clash && !may_outlast || is_killed_at_once {
            return None;
        }

        self.round += 1;
        self.seen.resize(self.seen.len().max(2 * body.blocks.len()), 0);
        self.stack.clear();
        let mut start = loan.point + 1;
        let mut block = live.block_of(loan.point);
        let mut is_active = !candidate.is_two_phase;
        loop {
            let points = &body.blocks[block as usize].points;
            let end = set.and_then(|set| first_missing(set, start, points.end));
            let stop = end.unwrap_or(points.end);
            let mut is_alive = end.is_none();
            for hit in &hits[hits.partition_point(|hit| hit.point < start)..] {
                if hit.point >= stop {
                    break;
                }
                match hit.kind {
                    HitKind::Activation => is_active = true,
                    HitKind::Read if !is_active => {}
                    HitKind::Read | HitKind::Write => return Some(hit.point),
                    HitKind::Kill => {
                        is_alive = false;
                        break;
                    }
                }
            }
            if is_alive {
                let terminator = points.end - 1;
                let has_to_end = match body.actions[terminator as usize] {
                    Action::Return | Action::Resume | Action::Dropped => candidate.ends_with_body,
                    Action::Yield { .. } => candidate.is_held && !self.stops.is_empty(),
                    _ => false,
                };
                if has_to_end {
                    return Some(terminator);
                }
                for &next in body.successors(block as usize) {
                    let seen = &mut self.seen[2 * next as usize + usize::from(is_active)];
                    if std::mem::replace(seen, self.round) != self.round {
                        self.stack.push((next, is_active));
                    }
                }
            }
            (block, is_active) = self.stack.pop()?;
            start = body.blocks[block as usize].points.start;
        }
    }
}

/// The points where a region that the loan has to outlive is alive. Returns whether these are all points.
pub(crate) fn points(
    facts: &Facts,
    body: &Body,
    (collected, moves): (&Collected, &Moves),
    live: &mut Live,
    regions: &mut Regions,
    loan: &Loan,
    set: &mut Vec<u64>,
) -> bool {
    set.clear();
    set.resize(live.words, 0);
    for &region in regions.outlived(&collected.outlives, loan.region) {
        if region <= collected.universals {
            return true;
        }
        add_region(facts, body, (collected, moves), live, region, set);
    }
    false
}

/// Adds the points where a region that is not in the signature is alive, and returns how its type uses it.
fn add_region(
    facts: &Facts,
    body: &Body,
    (collected, moves): (&Collected, &Moves),
    live: &mut Live,
    region: u32,
    set: &mut [u64],
) -> Variance {
    if let Some(n) = region.checked_sub(collected.locals_end()) {
        if collected.points[n as usize] != NOWHERE {
            insert(set, collected.points[n as usize]);
        }
        return Variance::Invariant;
    }
    // Variables without slots start where the next one does.
    let local = collected.first.partition_point(|&first| first <= region) - 1;
    let slot = region - collected.first[local];
    let ty = facts.ty(body.locals[local].ty);
    add(set, live.sets(body, moves, local as u32), ty, slot);
    ty.variances[slot as usize]
}

/// The points where the loan is in a region that is alive, as in `rustc_borrowck/src/polonius/constraints.rs` at 6f5af70d5
/// (MIT or Apache-2.0). A region hands it to those that it has to outlive only at the points where something demands that,
/// and to itself at the next point only if it is alive there. If its type can also be written through, it hands it to the
/// point before as well.
///
/// `'static` hands on nothing here, because [`crate::collect`] leaves out what it has to outlive. It is alive everywhere.
fn flow(
    facts: &Facts,
    body: &Body,
    (collected, moves): (&Collected, &Moves),
    live: &mut Live,
    regions: &mut Regions,
    loan: &Loan,
    set: &mut Vec<u64>,
) {
    let words = live.words;
    set.clear();
    set.resize(words, 0);
    let reached = regions.outlived(&collected.outlives, loan.region);
    let mut number = vec![NONE; collected.regions()];
    let mut alive = vec![0; reached.len() * words];
    let mut variances = Vec::with_capacity(reached.len());
    for ((n, &region), alive) in (0..).zip(reached).zip(alive.chunks_exact_mut(words)) {
        number[region as usize] = n;
        variances.push(if region <= collected.universals {
            alive.fill(u64::MAX);
            Variance::Covariant
        } else {
            add_region(facts, body, (collected, moves), live, region, alive)
        });
    }

    let mut seen = vec![0; alive.len()];
    let mut stack = vec![(number[loan.region as usize], loan.point)];
    while let Some((n, point)) = stack.pop() {
        let own = n as usize * words;
        let alive = &alive[own..own + words];
        if has(alive, point) {
            insert(set, point);
        }
        let mut visit = |n: u32, point: Point| {
            let seen = &mut seen[n as usize * words..];
            if !has(seen, point) {
                insert(seen, point);
                stack.push((n, point));
            }
        };
        for (_, shorter) in collected.outlives_at(point).filter(|&(longer, _)| number[longer as usize] == n) {
            visit(number[shorter as usize], point);
        }
        let block = live.block_of(point);
        let points = &body.blocks[block as usize].points;
        if variances[n as usize] != Variance::Contravariant {
            if point + 1 < points.end {
                if has(alive, point + 1) {
                    visit(n, point + 1);
                }
            } else {
                let next = body.successors(block as usize).iter().map(|&next| body.blocks[next as usize].points.start);
                next.filter(|&next| has(alive, next)).for_each(|next| visit(n, next));
            }
        }
        if variances[n as usize] != Variance::Covariant && has(alive, point) {
            if point > points.start {
                visit(n, point - 1);
            } else {
                live.before(block).iter().for_each(|&before| visit(n, body.terminator(before as usize)));
            }
        }
    }
}

/// The points where a loan ends because its region does, for a comparison with `rustc`.
pub(crate) fn ends(body: &Body, live: &Live, loan: &Loan, set: &[u64]) -> Vec<Point> {
    let mut ends = Vec::new();
    let mut seen = vec![false; body.blocks.len()];
    let mut stack = vec![(live.block_of(loan.point), loan.point)];
    while let Some((block, start)) = stack.pop() {
        match first_missing(set, start, body.blocks[block as usize].points.end) {
            Some(point) => ends.push(point),
            None => {
                for &next in body.successors(block as usize) {
                    if !std::mem::replace(&mut seen[next as usize], true) {
                        stack.push((next, body.blocks[next as usize].points.start));
                    }
                }
            }
        }
    }
    ends.sort_unstable();
    ends
}

/// Adds the points where a slot of a variable is alive.
fn add(set: &mut [u64], (used, dropped): (&[u64], &[u64]), ty: &TypeFacts, slot: u32) {
    let (is_used, is_dropped) = (!ty.idle.contains(&slot), ty.drop.contains(&slot));
    for (n, word) in set.iter_mut().enumerate() {
        *word |= if is_used { used[n] } else { 0 } | if is_dropped { dropped[n] } else { 0 };
    }
}
