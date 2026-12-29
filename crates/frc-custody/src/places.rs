//! Rules about places that need nothing but their types: when two of them overlap, and what may be moved or changed.
//!
//! They follow `rustc_borrowck/src/places_conflict.rs` and `rustc_borrowck/src/lib.rs` at 6f5af70d5 (MIT or Apache-2.0).

use crate::body::{Action, Body, Borrow, Facts, Place, Point, Pointer, Shape, Step, Ty};
use crate::collect::What;
use crate::live::Live;

/// The type behind a step from a place of the given type.
pub(crate) fn step_type(facts: &Facts, ty: Ty, step: Step) -> Ty {
    match step {
        Step::Deref => facts.ty(ty).deref.as_ref().expect("only pointers are dereferenced").1.ty,
        Step::Field(_, ty) | Step::Elements { ty, .. } => ty,
        Step::Variant(_) => ty,
        Step::Index(_) | Step::Element { .. } => {
            facts.ty(ty).element.as_ref().expect("only arrays and slices have elements").ty
        }
    }
}

pub(crate) fn path_type(facts: &Facts, body: &Body, local: u32, steps: &[Step]) -> Ty {
    steps.iter().fold(body.locals[local as usize].ty, |ty, &step| step_type(facts, ty, step))
}

fn pointer(facts: &Facts, ty: Ty) -> Option<Pointer> {
    facts.ty(ty).deref.as_ref().map(|(pointer, _)| *pointer)
}

/// How much of a place an action touches.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Depth {
    /// Only what a pointer or a `match` knows about it, such as a length.
    Mark,
    /// The place itself, and not what it points to.
    Shallow,
    Deep,
    /// What a destructor can reach.
    Drop,
}

/// Whether an action on a place is a problem if a loan of the same place is alive.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Clash {
    Never,
    /// Only once the reference was used for the first time.
    IfActive,
    Always,
}

impl What {
    pub fn depth(self) -> Depth {
        match self {
            What::Borrow(Borrow::Fake { shallow: true }) | What::Length => Depth::Mark,
            What::Discriminant | What::Assign | What::StorageDead => Depth::Shallow,
            What::Drop | What::Replace => Depth::Drop,
            What::Copy | What::Move | What::Borrow(_) | What::Raw(_) | What::Look => Depth::Deep,
            What::Return(_) | What::Given => Depth::Deep,
        }
    }

    pub fn clash(self, loan: Borrow) -> Clash {
        match self {
            What::Look | What::Borrow(Borrow::Fake { shallow: true }) => Clash::Never,
            What::Copy
            | What::Borrow(Borrow::Shared | Borrow::Fake { .. })
            | What::Raw(false)
            | What::Length
            | What::Discriminant => {
                if loan.is_unique() {
                    Clash::IfActive
                } else {
                    Clash::Never
                }
            }
            What::Borrow(Borrow::TwoPhase) if !loan.is_unique() => Clash::Never,
            What::Move if loan == (Borrow::Fake { shallow: true }) => Clash::Never,
            What::Borrow(Borrow::TwoPhase | Borrow::Unique | Borrow::Captured)
            | What::Raw(true)
            | What::Move
            | What::Assign
            | What::Return(_)
            | What::Given
            | What::StorageDead
            | What::Drop
            | What::Replace => Clash::Always,
        }
    }
}

enum Overlap {
    /// The two steps overlap, whatever follows.
    Arbitrary,
    Same,
    Disjoint,
}

/// Compares steps from the same place. `sure` is for the question whether the places certainly are the same, and
/// otherwise the question is whether they may be.
fn compare(facts: &Facts, ty: Ty, one: Step, other: Step, sure: bool) -> Overlap {
    let same = |is_same| if is_same { Overlap::Same } else { Overlap::Disjoint };
    match (one, other) {
        (Step::Deref, Step::Deref) => Overlap::Same,
        (Step::Field(one, _), Step::Field(other, _)) if one == other => Overlap::Same,
        (Step::Field(..), Step::Field(..)) if facts.ty(ty).shape == Shape::Union => Overlap::Arbitrary,
        (Step::Field(..), Step::Field(..)) => Overlap::Disjoint,
        (Step::Variant(one), Step::Variant(other)) => same(one == other),
        (Step::Index(_), Step::Index(_) | Step::Element { .. } | Step::Elements { .. })
        | (Step::Element { .. } | Step::Elements { .. }, Step::Index(_)) => same(!sure),
        (
            Step::Element { offset: one, least: one_least, from_end: one_end },
            Step::Element { offset: other, least: other_least, from_end: other_end },
        ) => {
            if one_end == other_end {
                return same(one == other);
            }
            let (from_start, from_end) = if one_end { (other, one) } else { (one, other) };
            same(from_start >= one_least.max(other_least) - from_end)
        }
        (Step::Element { offset, from_end: false, .. }, Step::Elements { from, to, from_end: false, .. })
        | (Step::Elements { from, to, from_end: false, .. }, Step::Element { offset, from_end: false, .. }) => {
            same((from..to).contains(&offset))
        }
        (Step::Element { offset, from_end: false, .. }, Step::Elements { from, .. })
        | (Step::Elements { from, .. }, Step::Element { offset, from_end: false, .. }) => same(offset >= from),
        (Step::Element { offset, from_end: true, .. }, Step::Elements { to, from_end: true, .. })
        | (Step::Elements { to, from_end: true, .. }, Step::Element { offset, from_end: true, .. }) => {
            same(offset > to)
        }
        (
            Step::Elements { from: one_from, to: one_to, from_end: false, .. },
            Step::Elements { from: other_from, to: other_to, from_end: false, .. },
        ) => same(other_from < one_to && one_from < other_to),
        (Step::Elements { .. }, Step::Elements { .. }) => Overlap::Same,
        _ => Overlap::Arbitrary,
    }
}

/// Whether an action on a place touches what a loan borrowed. Both are places in the same variable.
pub(crate) fn overlaps(
    facts: &Facts,
    body: &Body,
    (loan, borrow): (Place, Borrow),
    (place, depth): (Place, Depth),
    sure: bool,
) -> bool {
    let (borrowed, touched) = (body.path(loan), body.path(place));
    let mut ty = body.locals[loan.local.0 as usize].ty;
    for (&one, &other) in borrowed.iter().zip(touched) {
        match compare(facts, ty, one, other, sure) {
            Overlap::Arbitrary => return true,
            Overlap::Same => {}
            Overlap::Disjoint => return false,
        }
        ty = step_type(facts, ty, one);
    }
    for &step in borrowed.iter().skip(touched.len()) {
        match (step, depth) {
            (_, Depth::Mark) | (Step::Deref, Depth::Shallow) => return false,
            (Step::Deref, Depth::Drop) if pointer(facts, ty) == Some(Pointer::Unique) => return false,
            (Step::Field(..), Depth::Drop) if facts.ty(ty).has_destructor => return true,
            _ => {}
        }
        ty = step_type(facts, ty, step);
    }
    borrow != (Borrow::Fake { shallow: true }) || borrowed.len() >= touched.len()
}

/// Whether the rules allow to move out of a place, whatever its value is.
pub(crate) fn is_movable(facts: &Facts, body: &Body, place: Place) -> bool {
    let mut ty = body.locals[place.local.0 as usize].ty;
    for &step in body.path(place) {
        let of = facts.ty(ty);
        let is_allowed = match step {
            Step::Deref => pointer(facts, ty) == Some(Pointer::Box),
            Step::Field(..) => !of.has_destructor,
            Step::Element { .. } | Step::Elements { .. } => of.shape != Shape::Slice,
            Step::Index(_) => false,
            Step::Variant(_) => true,
        };
        if !is_allowed {
            return false;
        }
        ty = step_type(facts, ty, step);
    }
    true
}

/// The number of what a closure captured, if the steps lead exactly there.
fn capture(facts: &Facts, body: &Body, local: u32, steps: &[Step]) -> Option<usize> {
    let (steps, by_reference) = match steps.split_last() {
        Some((Step::Deref, base)) => (base, true),
        _ => (steps, false),
    };
    let (&Step::Field(n, _), base) = steps.split_last()? else { return None };
    let n = n as usize;
    let is_capture = facts.ty(path_type(facts, body, local, base)).shape == Shape::Closure
        && (!by_reference || body.captures[n].by_reference);
    is_capture.then_some(n)
}

/// Whether a place may be changed. `even_if_immutable` is for changes that need no `mut`.
pub(crate) fn is_mutable(facts: &Facts, body: &Body, place: Place, even_if_immutable: bool) -> bool {
    let local = place.local.0;
    let mut steps = body.path(place);
    let mut is_allowed = even_if_immutable;
    while let Some((last, base)) = steps.split_last() {
        if *last == Step::Deref {
            match pointer(facts, path_type(facts, body, local, base)) {
                Some(Pointer::Shared | Pointer::RawConst) | None => return false,
                Some(Pointer::RawMut) => return true,
                Some(Pointer::Box) => {}
                Some(Pointer::Unique) => {
                    let by_reference =
                        capture(facts, body, local, steps).is_some_and(|n| body.captures[n].by_reference);
                    is_allowed |= !by_reference;
                }
            }
        } else if let Some(n) = capture(facts, body, local, steps)
            && !body.captures[n].is_mutable
            && !is_allowed
        {
            return false;
        }
        steps = base;
    }
    is_allowed || body.locals[local as usize].is_mutable
}

/// Whether a variable may have been assigned before a point that assigns it again.
pub(crate) fn is_assigned_before(body: &Body, live: &Live, local: u32, at: Point) -> bool {
    if (1..=body.arguments).contains(&local) {
        return true;
    }
    let is_whole = |place: Place| place.len == 0 && place.local.0 == local;
    let mut seen = vec![false; body.blocks.len()];
    let mut stack = vec![(live.block_of(at), at)];
    while let Some((block, end)) = stack.pop() {
        let start = body.blocks[block as usize].points.start;
        let found = body.actions[start as usize..end as usize].iter().rev().find_map(|action| match *action {
            Action::StorageLive(other) | Action::StorageDead(other) if other.0 == local => Some(false),
            Action::Assign(place, _) if is_whole(place) => Some(true),
            _ => None,
        });
        match found {
            Some(true) => return true,
            Some(false) => {}
            None => {
                for &before in live.before(block) {
                    let terminator = body.terminator(before as usize);
                    let is_assigned = match body.actions[terminator as usize] {
                        Action::Call { destination, returns: true, .. } => {
                            is_whole(destination) && body.successors(before as usize)[0] == block
                        }
                        Action::Yield { given, .. } => is_whole(given),
                        _ => false,
                    };
                    if is_assigned {
                        return true;
                    }
                    if !std::mem::replace(&mut seen[before as usize], true) {
                        stack.push((before, terminator));
                    }
                }
            }
        }
    }
    false
}
