//! Which blocks of an exported body can run, in which order to import them, and which ones every way to another one goes
//! through.
//!
//! Which cleanups do nothing follows `compiler/rustc_mir_transform/src/remove_noop_landing_pads.rs` of `rustc` at
//! 6f5af70d5 (MIT or Apache-2.0).

use frc_export as x;
use frc_export::{StatementKind, TerminatorKind};

use super::Source;
use crate::NONE;

/// What is known of a block that runs on unwinding.
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
enum Pad {
    #[default]
    Unknown,
    /// It does nothing, so unwinding can go on without it.
    Idle,
    Busy,
}

#[derive(Default)]
pub(super) struct Flow {
    /// The blocks that can run. A block comes after those that every way to it goes through.
    pub order: Vec<u32>,
    /// How many ways lead to a block, or more. 0 for those that never run.
    pub ways: Vec<u32>,
    pads: Vec<Pad>,
    /// The place of a block in `order`.
    position: Vec<u32>,
    /// The blocks below this one in the tree have the numbers from `number` up to `number + size`.
    number: Vec<u32>,
    size: Vec<u32>,

    // What only `find` needs.
    /// Where the blocks that lead to a block begin in `before`.
    first: Vec<u32>,
    before: Vec<u32>,
    /// The next block up in the tree, both by their places in `order`.
    above: Vec<u32>,
    edges: Vec<(u32, u32)>,
    stack: Vec<(u32, u32)>,
    /// Where the edges of each block on the stack begin.
    next: Vec<u32>,
}

impl Flow {
    pub fn find(&mut self, s: &Source<'_, '_>) {
        let count = s.body.blocks.len();
        self.pads.clear();
        self.pads.resize(count, Pad::Unknown);
        self.walk(s, count);
        self.dominators(count);
    }

    /// The place of a block in `order`, or a number beyond it for one that never runs.
    pub fn place(&self, block: x::Block) -> usize {
        self.position[block.index()] as usize
    }

    /// Whether a cleanup does nothing, for one that a block that runs may lead to.
    pub fn is_known_idle(&self, pad: x::Block) -> bool {
        self.pads[pad.index()] == Pad::Idle
    }

    /// Whether every way to block `other` goes through block `one`. Both can run.
    pub fn dominates(&self, one: u32, other: u32) -> bool {
        let (one, other) = (one as usize, other as usize);
        self.number[other].wrapping_sub(self.number[one]) < self.size[one]
    }

    /// Whether a cleanup does nothing.
    pub fn is_idle(&mut self, s: &Source<'_, '_>, pad: x::Block) -> bool {
        // Cleanups are long rows of blocks that each lead to the next one, so this must not call itself.
        let (mut at, begin) = (pad, self.next.len());
        let result = loop {
            match self.pads[at.index()] {
                // What does not know better leads to itself.
                Pad::Unknown => self.pads[at.index()] = Pad::Busy,
                known => break known,
            }
            self.next.push(at.0);
            let block = &s.body.blocks[at.index()];
            let nothing = |statement: &x::Statement| match &statement.kind {
                StatementKind::FakeRead { .. }
                | StatementKind::StorageLive { .. }
                | StatementKind::StorageDead { .. }
                | StatementKind::StorageAlloc { .. }
                | StatementKind::Mention { .. }
                | StatementKind::Ascribe { .. }
                | StatementKind::Coverage
                | StatementKind::ConstEvalCounter
                | StatementKind::DropHint { .. }
                | StatementKind::Nop => true,
                StatementKind::Assign { to, value: x::Rvalue::Use { .. } | x::Rvalue::Discriminant { .. } } => {
                    to.projection.is_empty()
                }
                StatementKind::Assign { .. }
                | StatementKind::SetDiscriminant { .. }
                | StatementKind::Assume { .. }
                | StatementKind::CopyNonOverlapping { .. } => false,
            };
            if !block.statements.iter().all(nothing) {
                break Pad::Busy;
            }
            match &block.end.kind {
                TerminatorKind::UnwindResume => break Pad::Idle,
                TerminatorKind::Goto { to, .. } => at = *to,
                TerminatorKind::Drop { to, link, .. } if *s.link(*link) == x::Link::NoDrop => at = *to,
                _ => break Pad::Busy,
            }
        };
        for block in self.next.drain(begin..) {
            self.pads[block as usize] = result;
        }
        result == Pad::Idle
    }

    /// Notes where the end of a block may lead.
    fn leads(&mut self, s: &Source<'_, '_>, block: u32) {
        let end = &s.body.blocks[block as usize].end.kind;
        let mut push = |to: &x::Block| self.edges.push((block, to.0));
        match end {
            TerminatorKind::Switch { on, values, targets } => match s.chosen(on, values, targets) {
                Some(to) => push(&to),
                None => targets.iter().filter(|to| !s.filled.dead.contains(to)).for_each(push),
            },
            TerminatorKind::Goto { to, .. }
            | TerminatorKind::Drop { to, .. }
            | TerminatorKind::Call { to: Some(to), .. }
            | TerminatorKind::Assert { to, .. }
            | TerminatorKind::FalseEdge { real: to, .. }
            | TerminatorKind::FalseUnwind { real: to, .. }
            | TerminatorKind::Yield { resume: to, .. } => push(to),
            TerminatorKind::Asm { targets, .. } => targets.iter().for_each(push),
            TerminatorKind::UnwindResume
            | TerminatorKind::UnwindTerminate { .. }
            | TerminatorKind::Return
            | TerminatorKind::Unreachable
            | TerminatorKind::Call { to: None, .. }
            | TerminatorKind::TailCall { .. }
            | TerminatorKind::CoroutineDrop => {}
        }
        let (unwind, link) = match end {
            TerminatorKind::Drop { unwind, link, .. }
            | TerminatorKind::Call { unwind, link, .. }
            | TerminatorKind::Assert { unwind, link, .. } => (*unwind, Some(*link)),
            TerminatorKind::Asm { unwind, .. } => (*unwind, None),
            _ => return,
        };
        if let x::Unwind::Cleanup { to } = unwind
            && s.p.unwinds()
            && link.is_none_or(|link| *s.link(link) != x::Link::NoDrop)
            && !self.is_idle(s, to)
        {
            self.edges.push((block, to.0));
        }
    }

    /// Goes through all blocks that can run, depth first, and puts them in the opposite of the order in which it leaves
    /// them.
    fn walk(&mut self, s: &Source<'_, '_>, count: usize) {
        self.ways.clear();
        self.ways.resize(count, 0);
        self.position.clear();
        self.position.resize(count, NONE);
        self.order.clear();
        self.edges.clear();
        self.stack.clear();
        // The stack holds which edge of a block comes next, and where the block's edges end.
        self.position[0] = 0;
        self.leads(s, 0);
        self.stack.push((0, self.edges.len() as u32));
        self.next.clear();
        self.next.push(0);
        while let Some((next, end)) = self.stack.last_mut() {
            if next < end {
                let (_, to) = self.edges[*next as usize];
                *next += 1;
                self.ways[to as usize] += 1;
                if self.position[to as usize] == NONE {
                    self.position[to as usize] = 0;
                    let begin = self.edges.len() as u32;
                    // `next` is also the scratch of `is_idle`, which leaves it as it was.
                    self.leads(s, to);
                    self.stack.push((begin, self.edges.len() as u32));
                    self.next.push(to);
                }
            } else {
                self.stack.pop();
                self.order.push(self.next.pop().expect("as long as the stack"));
            }
        }
        self.order.reverse();
        for (n, block) in self.order.iter().enumerate() {
            self.position[*block as usize] = n as u32;
        }
    }

    /// Cooper, Harvey and Kennedy, "A Simple, Fast Dominance Algorithm".
    fn dominators(&mut self, count: usize) {
        let Flow { order, position, first, before, above, edges, number, size, next, .. } = self;
        first.clear();
        first.resize(count + 1, 0);
        for (_, to) in edges.iter() {
            first[*to as usize + 1] += 1;
        }
        for n in 0..count {
            first[n + 1] += first[n];
        }
        before.clear();
        before.resize(edges.len(), 0);
        next.clear();
        next.extend_from_slice(first);
        for (from, to) in edges.iter() {
            before[next[*to as usize] as usize] = position[*from as usize];
            next[*to as usize] += 1;
        }

        above.clear();
        above.resize(order.len(), NONE);
        above[0] = 0;
        loop {
            let mut changed = false;
            for (n, block) in order.iter().enumerate().skip(1) {
                let ways = &before[first[*block as usize] as usize..first[*block as usize + 1] as usize];
                let known = ways.iter().copied().filter(|way| above[*way as usize] != NONE);
                let new = known.reduce(|mut one, mut other| {
                    while one != other {
                        while one > other {
                            one = above[one as usize];
                        }
                        while other > one {
                            other = above[other as usize];
                        }
                    }
                    one
                });
                let new = new.expect("one block before it comes earlier in the order");
                changed |= std::mem::replace(&mut above[n], new) != new;
            }
            if !changed {
                break;
            }
        }

        size.clear();
        size.resize(count, 1);
        for (n, block) in order.iter().enumerate().skip(1).rev() {
            let up = order[above[n] as usize] as usize;
            size[up] += size[*block as usize];
        }
        number.clear();
        number.resize(count, 0);
        // The next free number below a block.
        next.clear();
        next.resize(count, 1);
        for (n, block) in order.iter().enumerate().skip(1) {
            let (up, block) = (order[above[n] as usize] as usize, *block as usize);
            number[block] = next[up];
            next[up] += size[block];
            next[block] = number[block] + 1;
        }
    }
}
