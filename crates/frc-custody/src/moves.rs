//! Which variables and parts of them have a value at which point, and whether every use finds one.
//!
//! The rules are those of `rustc_mir_dataflow/src/move_paths` and `rustc_borrowck/src/lib.rs` at 6f5af70d5 (MIT or
//! Apache-2.0). A *path* is a variable or a part of one that is moved or assigned on its own somewhere in the body.

use std::collections::HashMap;

use crate::Fault;
use crate::body::{Body, Facts, Fast, Place, Point, Pointer, Shape, Step};
use crate::collect::{Event, What};
use crate::places::{path_type, step_type};

const NONE: u32 = u32::MAX;

#[derive(Clone, Copy)]
struct Node {
    first_child: u32,
    next_sibling: u32,
}

/// The path of the place of an event. If the place has none of its own, it is the one of the closest place around it.
#[derive(Clone, Copy)]
struct Found {
    path: u32,
    is_exact: bool,
}

#[derive(Default)]
pub(crate) struct Moves {
    nodes: Vec<Node>,
    children: HashMap<(u32, u64), u32, Fast>,
    /// One for each event.
    found: Vec<Found>,
    /// The first event of each block, and one more number for the end.
    first_event: Vec<u32>,
    /// How many words a set of paths takes. A state is two sets: paths that may have no value, and those that may have one.
    words: usize,
    /// The states at the start of blocks.
    entry: Vec<u64>,
    reached: Vec<bool>,
    waiting: Vec<bool>,
    state: Vec<u64>,
    /// For each block, the paths that may have a value before its terminator, and after it.
    around: Vec<u64>,
}

/// Steps that a path can have, as numbers.
fn code(step: Step) -> Option<u64> {
    Some(match step {
        Step::Deref => 0,
        Step::Field(n, _) => 1 << 60 | u64::from(n),
        Step::Variant(n) => 2 << 60 | u64::from(n),
        Step::Element { offset, from_end: false, .. } => 3 << 60 | offset,
        Step::Element { .. } | Step::Index(_) | Step::Elements { .. } => return None,
    })
}

#[inline]
fn has(set: &[u64], n: u32) -> bool {
    set[n as usize / 64] >> (n % 64) & 1 != 0
}

/// Whether the second point can be reached from the first one.
fn is_before(body: &Body, one: Point, other: Point) -> bool {
    let block_of = |point| body.blocks.partition_point(|block| block.points.end <= point);
    let (first, last) = (block_of(one), block_of(other));
    if first == last && one < other {
        return true;
    }
    let mut seen = vec![false; body.blocks.len()];
    let mut stack = body.successors(first).to_vec();
    while let Some(block) = stack.pop() {
        if !std::mem::replace(&mut seen[block as usize], true) {
            stack.extend(body.successors(block as usize));
        }
    }
    seen[last]
}

impl Moves {
    fn child(&mut self, parent: u32, code: u64) -> u32 {
        let new = self.nodes.len() as u32;
        let child = *self.children.entry((parent, code)).or_insert(new);
        if child == new {
            let next_sibling = std::mem::replace(&mut self.nodes[parent as usize].first_child, new);
            self.nodes.push(Node { first_child: NONE, next_sibling });
        }
        child
    }

    /// Makes the path of a place that is moved or assigned. What lies behind a reference has none.
    fn create(&mut self, facts: &Facts, body: &Body, place: Place) {
        let mut path = place.local.0;
        let mut ty = body.locals[path as usize].ty;
        for &step in body.path(place) {
            let of = facts.ty(ty);
            match (step, of.shape) {
                (Step::Deref, _) if !matches!(of.deref, Some((Pointer::Box, _))) => return,
                (Step::Field(..), Shape::Struct) if of.has_destructor => return,
                (Step::Field(..), Shape::Union) | (Step::Element { .. } | Step::Elements { .. }, Shape::Slice) => {
                    return;
                }
                (Step::Elements { from, to, from_end: false, .. }, _) => {
                    for offset in from..to {
                        self.child(path, 3 << 60 | offset);
                    }
                    return;
                }
                _ => {}
            }
            let Some(code) = code(step) else { return };
            path = self.child(path, code);
            ty = step_type(facts, ty, step);
        }
    }

    fn find(&self, local: u32, steps: &[Step]) -> Found {
        let mut path = local;
        for &step in steps {
            match code(step).and_then(|code| self.children.get(&(path, code))) {
                Some(&child) => path = child,
                None => return Found { path, is_exact: false },
            }
        }
        Found { path, is_exact: true }
    }

    fn any(&self, set: &[u64], path: u32) -> bool {
        if has(set, path) {
            return true;
        }
        let mut child = self.nodes[path as usize].first_child;
        while child != NONE {
            if self.any(set, child) {
                return true;
            }
            child = self.nodes[child as usize].next_sibling;
        }
        false
    }

    fn set(nodes: &[Node], words: usize, state: &mut [u64], path: u32, has_value: bool) {
        let (word, bit) = (path as usize / 64, 1 << (path % 64));
        let (absent, present) = state.split_at_mut(words);
        let (gains, loses) = if has_value { (present, absent) } else { (absent, present) };
        gains[word] |= bit;
        loses[word] &= !bit;
        let mut child = nodes[path as usize].first_child;
        while child != NONE {
            Moves::set(nodes, words, state, child, has_value);
            child = nodes[child as usize].next_sibling;
        }
    }

    /// The elements of an array that are moved together have a path each.
    fn elements(&self, body: &Body, event: &Event, array: u32) -> impl Iterator<Item = u32> {
        let (from, to) = match body.path(event.place).last() {
            Some(&Step::Elements { from, to, from_end: false, .. }) => (from, to),
            _ => (0, 0),
        };
        (from..to).filter_map(move |offset| self.children.get(&(array, 3 << 60 | offset)).copied())
    }

    /// Changes the state as an event does. The result of a call arrives only on the way to the next block.
    fn effect(&self, body: &Body, event: &Event, found: Found, state: &mut [u64]) {
        let has_value = match event.what {
            What::Move | What::StorageDead | What::Drop | What::Replace => false,
            What::Assign | What::Given => true,
            _ => return,
        };
        if found.is_exact {
            Moves::set(&self.nodes, self.words, state, found.path, has_value);
        } else if event.what == What::Move {
            for path in self.elements(body, event, found.path) {
                Moves::set(&self.nodes, self.words, state, path, false);
            }
        }
    }

    /// Checks all uses. Afterwards, [`Moves::may_have_value`] knows where variables may have one.
    pub fn check(&mut self, facts: &Facts, body: &Body, events: &[Event]) -> Result<(), Fault> {
        self.paths(facts, body, events);
        self.flow(body, events);
        self.uses(facts, body, events)
    }

    fn paths(&mut self, facts: &Facts, body: &Body, events: &[Event]) {
        self.nodes.clear();
        self.nodes.resize(body.locals.len(), Node { first_child: NONE, next_sibling: NONE });
        self.children.clear();
        let has_path = |what| matches!(what, What::Move | What::Assign | What::Look | What::Return(true) | What::Given);
        for event in events.iter().filter(|event| event.place.len != 0 && has_path(event.what)) {
            self.create(facts, body, event.place);
        }
        self.found.clear();
        for event in events {
            let steps = body.path(event.place);
            let mut found = self.find(event.place.local.0, steps);
            // A field of a union stands for the whole union.
            if let Some((&Step::Field(..), base)) = steps.split_last()
                && !found.is_exact
                && matches!(event.what, What::Move | What::Assign | What::Return(_) | What::Given)
                && facts.ty(path_type(facts, body, event.place.local.0, base)).shape == Shape::Union
            {
                found = self.find(event.place.local.0, base);
            }
            self.found.push(found);
        }
        self.first_event.clear();
        let mut next = 0;
        for block in &body.blocks {
            while events.get(next).is_some_and(|event| event.point < block.points.start) {
                next += 1;
            }
            self.first_event.push(next as u32);
        }
        self.first_event.push(events.len() as u32);
    }

    fn events_of(&self, block: usize) -> std::ops::Range<usize> {
        self.first_event[block] as usize..self.first_event[block + 1] as usize
    }

    fn flow(&mut self, body: &Body, events: &[Event]) {
        let words = self.nodes.len().div_ceil(64);
        let blocks = body.blocks.len();
        self.words = words;
        self.entry.clear();
        self.entry.resize(blocks * 2 * words, 0);
        self.reached.clear();
        self.reached.resize(blocks, false);
        self.waiting.clear();
        self.waiting.resize(blocks, false);

        let mut state = std::mem::take(&mut self.state);
        state.clear();
        state.resize(2 * words, 0);
        for path in 0..self.nodes.len() {
            state[path / 64] |= 1 << (path % 64);
        }
        for argument in 1..=body.arguments {
            Moves::set(&self.nodes, words, &mut state, argument, true);
        }
        self.join(0, &state);
        // Most edges go to a block with a higher number, so few rounds are needed.
        while self.waiting.contains(&true) {
            for block in 0..blocks {
                if !std::mem::take(&mut self.waiting[block]) {
                    continue;
                }
                state.copy_from_slice(&self.entry[block * 2 * words..][..2 * words]);
                let mut result = None;
                for n in self.events_of(block) {
                    self.effect(body, &events[n], self.found[n], &mut state);
                    if events[n].what == What::Return(true) && self.found[n].is_exact {
                        result = Some(self.found[n].path);
                    }
                }
                let successors = body.successors(block);
                for &next in successors.iter().skip(usize::from(result.is_some())) {
                    self.join(next as usize, &state);
                }
                if let Some(path) = result {
                    Moves::set(&self.nodes, words, &mut state, path, true);
                    self.join(successors[0] as usize, &state);
                }
            }
        }
        self.state = state;
    }

    fn join(&mut self, block: usize, state: &[u64]) {
        let mut changed = !std::mem::replace(&mut self.reached[block], true);
        for (old, new) in self.entry[block * state.len()..].iter_mut().zip(state) {
            changed |= new & !*old != 0;
            *old |= new;
        }
        self.waiting[block] |= changed;
    }

    fn uses(&mut self, facts: &Facts, body: &Body, events: &[Event]) -> Result<(), Fault> {
        let words = self.words;
        let mut state = std::mem::take(&mut self.state);
        let mut around = std::mem::take(&mut self.around);
        around.clear();
        around.resize(body.blocks.len() * 2 * words, 0);
        let mut result = Ok(());
        'blocks: for block in 0..body.blocks.len() {
            if !self.reached[block] {
                continue;
            }
            state.copy_from_slice(&self.entry[block * 2 * words..][..2 * words]);
            let terminator = body.terminator(block);
            let (before, after) = around[block * 2 * words..][..2 * words].split_at_mut(words);
            let events_here = self.events_of(block);
            let mut n = events_here.start;
            while n < events_here.end {
                let point = events[n].point;
                let end = (n..events_here.end).find(|&n| events[n].point != point).unwrap_or(events_here.end);
                for (event, &found) in events[n..end].iter().zip(&self.found[n..end]) {
                    if !self.is_valid(facts, body, events, (event, found), &state[..words]) {
                        result = Err(Fault::Moved(point));
                        break 'blocks;
                    }
                }
                if point == terminator {
                    before.copy_from_slice(&state[words..]);
                }
                for (event, &found) in events[n..end].iter().zip(&self.found[n..end]) {
                    self.effect(body, event, found, &mut state);
                }
                n = end;
            }
            after.copy_from_slice(&state[words..]);
            if events_here.end == events_here.start || events[events_here.end - 1].point != terminator {
                before.copy_from_slice(&state[words..]);
            }
        }
        self.state = state;
        self.around = around;
        result
    }

    /// Whether everything that an event needs has a value. The set has the paths that may have none.
    fn is_valid(
        &self,
        facts: &Facts,
        body: &Body,
        events: &[Event],
        (event, found): (&Event, Found),
        absent: &[u64],
    ) -> bool {
        match event.what {
            What::StorageDead | What::Drop | What::Replace => true,
            What::Assign | What::Return(_) | What::Given => {
                event.place.len == 0 || self.is_assignable(facts, body, events, event, absent)
            }
            _ if found.is_exact => !self.any_around(absent, body, event.place) && !self.any(absent, found.path),
            _ => {
                !self.any_around(absent, body, event.place)
                    && !self.elements(body, event, found.path).any(|path| self.any(absent, path))
            }
        }
    }

    /// Whether the closest path around a place may have no value.
    fn any_around(&self, absent: &[u64], body: &Body, place: Place) -> bool {
        has(absent, self.find(place.local.0, body.path(place)).path)
    }

    /// Nothing can be assigned through a pointer without a value, or to a part of something without one.
    fn is_assignable(&self, facts: &Facts, body: &Body, events: &[Event], event: &Event, absent: &[u64]) -> bool {
        let steps = body.path(event.place);
        let local = event.place.local.0;
        for len in (0..steps.len()).rev() {
            let base = &steps[..len];
            match steps[len] {
                Step::Index(_) | Step::Element { .. } | Step::Elements { .. } | Step::Variant(_) => {}
                Step::Deref => return !has(absent, self.find(local, base).path),
                Step::Field(..) => {
                    let of = facts.ty(path_type(facts, body, local, base));
                    if of.shape == Shape::Struct && of.has_destructor {
                        let found = self.find(local, base);
                        return !has(absent, found.path) && !(found.is_exact && self.any(absent, found.path));
                    }
                    if matches!(of.shape, Shape::Struct | Shape::Union | Shape::Tuple) {
                        for len in (0..=len).rev() {
                            let found = self.find(local, &steps[..len]);
                            if found.is_exact && has(absent, found.path) {
                                // A union that was moved gets its value back with any field, but not its first one.
                                return of.shape == Shape::Union
                                    && events.iter().zip(&self.found).any(|(other, moved)| {
                                        other.what == What::Move
                                            && moved.path == found.path
                                            && is_before(body, other.point, event.point)
                                    });
                            }
                            if len != 0 && steps[len - 1] == Step::Deref {
                                break;
                            }
                        }
                    }
                }
            }
        }
        true
    }

    pub fn is_reached(&self, block: u32) -> bool {
        self.reached[block as usize]
    }

    /// Whether a variable or a part of it may have a value before the terminator of a block, or after it.
    pub fn may_have_value(&self, block: usize, local: u32, after: bool) -> bool {
        let start = (block * 2 + usize::from(after)) * self.words;
        self.any(&self.around[start..start + self.words], local)
    }
}
