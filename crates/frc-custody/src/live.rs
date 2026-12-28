//! At which points a later action may still look at the regions of a variable.
//!
//! This follows `rustc_borrowck/src/type_check/liveness/trace.rs` at 6f5af70d5 (MIT or Apache-2.0). A plain use needs all
//! regions of the type. A drop needs only those that a destructor can reach, and only where the variable may have a value.

use crate::body::{Body, Point};
use crate::collect::{Use, UseKind};
use crate::moves::Moves;

const UNKNOWN: u32 = u32::MAX;

/// Works out a variable when somebody asks for it.
#[derive(Default)]
pub(crate) struct Live {
    /// How many words a set of points takes.
    pub words: usize,
    block_of: Vec<u32>,
    /// Where the blocks before each block begin in `before`.
    first_before: Vec<u32>,
    before: Vec<u32>,
    /// Blocks that could be part of a loop, going by the numbers of the blocks around them.
    may_repeat: Vec<bool>,
    /// Where the uses of each variable begin in `uses`.
    first_use: Vec<u32>,
    uses: Vec<(Point, UseKind)>,
    /// Where the two sets of a variable are in `sets`: points before a use, and points before a drop.
    known: Vec<u32>,
    sets: Vec<u64>,
    definitions: Vec<u64>,
    stack: Vec<Point>,
}

#[inline]
pub(crate) fn has(set: &[u64], point: Point) -> bool {
    set[point as usize / 64] >> (point % 64) & 1 != 0
}

#[inline]
pub(crate) fn insert(set: &mut [u64], point: Point) {
    set[point as usize / 64] |= 1 << (point % 64);
}

/// Without the last one.
fn insert_range(set: &mut [u64], from: Point, to: Point) {
    if from >= to {
        return;
    }
    let (first, last) = (from as usize / 64, (to as usize - 1) / 64);
    let (low, high) = (u64::MAX << (from % 64), u64::MAX >> (63 - (to - 1) % 64));
    if first == last {
        set[first] |= low & high;
        return;
    }
    set[first] |= low;
    set[first + 1..last].fill(u64::MAX);
    set[last] |= high;
}

/// The last member of a set that is at least `from` and less than `to`.
fn last(set: &[u64], from: Point, to: Point) -> Option<Point> {
    if from >= to {
        return None;
    }
    let mut word = (to as usize - 1) / 64;
    let mut bits = set[word] & (u64::MAX >> (63 - (to - 1) % 64));
    loop {
        if bits != 0 {
            let found = word as u32 * 64 + 63 - bits.leading_zeros();
            return (found >= from).then_some(found);
        }
        if word == from as usize / 64 {
            return None;
        }
        word -= 1;
        bits = set[word];
    }
}

/// The first point in the range that is not in the set.
pub(crate) fn first_missing(set: &[u64], from: Point, to: Point) -> Option<Point> {
    let mut point = from;
    while point < to {
        let bits = !set[point as usize / 64] >> (point % 64);
        if bits != 0 {
            return Some(point + bits.trailing_zeros()).filter(|&point| point < to);
        }
        point = (point / 64 + 1) * 64;
    }
    None
}

/// Turns numbers per key into where the items of each key end, and one more number for the last key.
fn ends(counts: &mut [u32]) {
    let mut end = 0;
    for count in counts {
        end += *count;
        *count = end;
    }
}

impl Live {
    pub fn start(&mut self, body: &Body, uses: &[Use]) {
        self.words = body.actions.len().div_ceil(64);
        self.block_of.clear();
        self.first_before.clear();
        self.first_before.resize(body.blocks.len() + 1, 0);
        for (n, block) in (0..).zip(&body.blocks) {
            self.block_of.extend(block.points.clone().map(|_| n));
            for &next in body.successors(n as usize) {
                self.first_before[next as usize] += 1;
            }
        }
        ends(&mut self.first_before);
        self.may_repeat.clear();
        self.may_repeat.resize(body.blocks.len(), false);
        for n in 0..body.blocks.len() {
            for &next in body.successors(n).iter().filter(|&&next| next as usize <= n) {
                self.may_repeat[next as usize..=n].fill(true);
            }
        }
        self.before.clear();
        self.before.resize(body.successors.len(), 0);
        for n in 0..body.blocks.len() {
            for &next in body.successors(n) {
                let first = &mut self.first_before[next as usize];
                *first -= 1;
                self.before[*first as usize] = n as u32;
            }
        }

        self.first_use.clear();
        self.first_use.resize(body.locals.len() + 1, 0);
        for found in uses {
            self.first_use[found.local as usize] += 1;
        }
        ends(&mut self.first_use);
        self.uses.clear();
        self.uses.resize(uses.len(), (0, UseKind::Use));
        for found in uses.iter().rev() {
            let first = &mut self.first_use[found.local as usize];
            *first -= 1;
            self.uses[*first as usize] = (found.point, found.kind);
        }

        self.known.clear();
        self.known.resize(body.locals.len(), UNKNOWN);
        self.sets.clear();
        self.definitions.clear();
        self.definitions.resize(self.words, 0);
    }

    pub fn block_of(&self, point: Point) -> u32 {
        self.block_of[point as usize]
    }

    pub fn may_repeat(&self, block: u32) -> bool {
        self.may_repeat[block as usize]
    }

    /// The blocks before a block.
    pub fn before(&self, block: u32) -> &[u32] {
        &self.before[self.first_before[block as usize] as usize..self.first_before[block as usize + 1] as usize]
    }

    /// The uses of a variable in the order of their points.
    pub fn uses(&self, local: u32) -> &[(Point, UseKind)] {
        &self.uses[self.first_use[local as usize] as usize..self.first_use[local as usize + 1] as usize]
    }

    /// The points from which a use can be reached, and those from which only a drop can.
    pub fn sets(&mut self, body: &Body, moves: &Moves, local: u32) -> (&[u64], &[u64]) {
        if self.known[local as usize] == UNKNOWN {
            self.known[local as usize] = self.sets.len() as u32;
            self.sets.resize(self.sets.len() + 2 * self.words, 0);
            self.trace(body, moves, local);
        }
        self.sets[self.known[local as usize] as usize..][..2 * self.words].split_at(self.words)
    }

    fn trace(&mut self, body: &Body, moves: &Moves, local: u32) {
        let start = self.known[local as usize] as usize;
        let mut sets = std::mem::take(&mut self.sets);
        let mut definitions = std::mem::take(&mut self.definitions);
        let mut stack = std::mem::take(&mut self.stack);
        let (used, dropped) = sets[start..][..2 * self.words].split_at_mut(self.words);

        for &(point, kind) in self.uses(local) {
            match kind {
                UseKind::Definition => insert(&mut definitions, point),
                UseKind::Use => stack.push(point),
                UseKind::Drop => {}
            }
        }
        let first_point = |block: u32| body.blocks[block as usize].points.start;
        while let Some(point) = stack.pop() {
            let block = self.block_of(point);
            let start = first_point(block);
            match last(&definitions, start, point + 1).max(last(used, start, point + 1)) {
                Some(last) => insert_range(used, last + 1, point + 1),
                None => {
                    insert_range(used, start, point + 1);
                    stack.extend(self.before(block).iter().map(|&before| body.terminator(before as usize)));
                }
            }
        }

        for &(point, kind) in self.uses(local) {
            if kind == UseKind::Drop && moves.may_have_value(self.block_of(point) as usize, local, false) {
                insert(dropped, point);
                stack.push(point);
            }
        }
        while let Some(point) = stack.pop() {
            let block = self.block_of(point);
            let start = first_point(block);
            let stop = last(&definitions, start, point).max(last(used, start, point)).max(last(dropped, start, point));
            if let Some(last) = stop {
                insert_range(dropped, last + 1, point);
                continue;
            }
            insert_range(dropped, start, point);
            for &before in self.before(block) {
                let point = body.terminator(before as usize);
                if moves.may_have_value(before as usize, local, true)
                    && !has(&definitions, point)
                    && !has(used, point)
                    && !has(dropped, point)
                {
                    insert(dropped, point);
                    stack.push(point);
                }
            }
        }

        for &(point, kind) in self.uses(local) {
            if kind == UseKind::Definition {
                definitions[point as usize / 64] = 0;
            }
        }
        (self.sets, self.definitions, self.stack) = (sets, definitions, stack);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ranges_cross_words() {
        let mut set = [0; 3];
        insert_range(&mut set, 60, 130);
        assert!((0..192).all(|point| has(&set, point) == (60..130).contains(&point)));
        assert_eq!([last(&set, 0, 192), last(&set, 0, 100), last(&set, 0, 60)], [Some(129), Some(99), None]);
        assert_eq!(last(&set, 130, 192), None);
        assert_eq!([first_missing(&set, 60, 192), first_missing(&set, 60, 130)], [Some(130), None]);
        assert_eq!(first_missing(&set, 0, 10), Some(0));
    }
}
