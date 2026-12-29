//! What is dropped where, on every way out of a scope: its end, `break`, a condition that does not hold, and unwinding.
//!
//! Ported from `compiler/rustc_mir_build/src/builder/scope.rs` of Rust commit 6f5af70d544a37fcfaffeca6e18b7dd13ba9deaf
//! (MIT or Apache-2.0). Drops that several ways out have in common are built once. For that, they form a tree with the last
//! drop at the root.
//!
//! A coroutine has one way out more: it is dropped where it has stopped. That happens at a `yield`, and also while it waits
//! for the end of a drop inside of it. In a coroutine, unwinding ends the storage of variables too.

use crate::body::{Action, Local, Operand, Place, Ty};

use super::graph::{At, Exit, Graph, NONE};
use super::regions::Scope;

/// The end of a variable: its value is dropped, or its storage is free again.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct End {
    local: Local,
    is_value: bool,
    /// The coroutine may be dropped while it drops this value.
    can_wait: bool,
}

impl End {
    fn storage(local: Local) -> End {
        End { local, is_value: false, can_wait: false }
    }
}

#[derive(Default)]
struct Frame {
    scope: Option<Scope>,
    ends: Vec<End>,
    /// Values that a call has taken. They are dropped only if it unwinds.
    moved: Vec<Local>,
    /// The node of [`Scopes::unwind`] where unwinding out of this scope begins, if it is known.
    unwind: Option<u32>,
    /// The same for [`Scopes::dropped`].
    dropped: Option<u32>,
}

impl Frame {
    fn forget_ways(&mut self) {
        self.unwind = None;
        self.dropped = None;
    }
}

struct Node {
    end: End,
    /// What happens after it.
    next: u32,
    // Nodes with the same `next`.
    child: u32,
    sibling: u32,
}

/// The last thing that happens, which is nothing.
const ROOT: u32 = 0;

/// How blocks get to the drops of an [`Ends`].
#[derive(Clone, Copy)]
enum Way {
    Leaves,
    Unwinds,
    IsDropped,
}

struct Ends {
    nodes: Vec<Node>,
    /// The nodes where blocks enter.
    entries: Vec<(u32, At)>,
}

impl Default for Ends {
    fn default() -> Ends {
        let mut ends = Ends { nodes: Vec::new(), entries: Vec::new() };
        ends.clear();
        ends
    }
}

impl Ends {
    fn clear(&mut self) {
        self.nodes.clear();
        self.entries.clear();
        let end = End::storage(Local(NONE));
        self.nodes.push(Node { end, next: NONE, child: NONE, sibling: NONE });
    }

    /// The node for an end with everything that follows it.
    fn add(&mut self, end: End, next: u32) -> u32 {
        let mut node = self.nodes[next as usize].child;
        while node != NONE {
            if self.nodes[node as usize].end.local == end.local {
                return node;
            }
            node = self.nodes[node as usize].sibling;
        }
        node = self.nodes.len() as u32;
        let sibling = std::mem::replace(&mut self.nodes[next as usize].child, node);
        self.nodes.push(Node { end, next, child: NONE, sibling });
        node
    }

    /// Builds a block for every node that needs one. If there is a block for the root, it is there already.
    fn build(&mut self, graph: &mut Graph, root: At, way: Way, blocks: &mut Vec<At>, needs: &mut Vec<u32>) {
        // What a node needs: nothing yet, its own block, or that of the only node before it.
        const OWN: u32 = NONE - 1;
        blocks.clear();
        blocks.resize(self.nodes.len(), NONE);
        needs.clear();
        needs.resize(self.nodes.len(), NONE);
        blocks[ROOT as usize] = root;
        if root != NONE {
            needs[ROOT as usize] = OWN;
        }
        for &(node, from) in &self.entries {
            let node = node as usize;
            if blocks[node] == NONE {
                blocks[node] = graph.block();
            }
            needs[node] = OWN;
            match (way, graph.exit(from)) {
                (Way::Unwinds, _) => unwind_to(graph, from, blocks[node]),
                (Way::Leaves, exit @ Exit::Leaves) => *exit = Exit::Jump(blocks[node]),
                (Way::IsDropped, Exit::Drop { dropped, .. } | Exit::Yield { dropped, .. }) => *dropped = blocks[node],
                (_, other) => unreachable!("nothing leaves from {other:?}"),
            }
        }
        self.entries.clear();
        for (number, node) in self.nodes.iter().enumerate().rev() {
            match needs[number] {
                NONE => continue,
                OWN if blocks[number] == NONE => blocks[number] = graph.block(),
                OWN => {}
                shared => blocks[number] = blocks[shared as usize],
            }
            if node.end.is_value {
                needs[node.next as usize] = OWN;
            } else if number != ROOT as usize {
                let next = &mut needs[node.next as usize];
                *next = if *next == NONE { number as u32 } else { OWN };
            }
        }
        for (number, node) in self.nodes.iter().enumerate().skip(1).rev() {
            let at = blocks[number];
            if at == NONE {
                continue;
            }
            let target = blocks[node.next as usize];
            if node.end.is_value {
                graph.end(at, drop_whole(node.end.local, target));
            } else {
                graph.push(at, Action::StorageDead(node.end.local));
                if target != at {
                    graph.jump(at, target);
                }
            }
        }
    }
}

/// Where unwinding and a dropped coroutine go on is not known yet.
fn drop_whole(local: Local, target: At) -> Exit {
    let place = Place { local, first: 0, len: 0 };
    Exit::Drop { place, is_replaced: false, target, unwind: NONE, dropped: NONE }
}

fn unwind_to(graph: &mut Graph, from: At, to: At) {
    let after = match graph.exit(from) {
        // The place got its new value on this way too.
        Exit::Drop { unwind, .. } if *unwind != NONE => *unwind,
        Exit::Drop { unwind, .. }
        | Exit::Call { unwind, .. }
        | Exit::Assert { unwind, .. }
        | Exit::FalseUnwind { unwind, .. } => {
            *unwind = to;
            return;
        }
        other => unreachable!("nothing unwinds from {other:?}"),
    };
    graph.jump(after, to);
}

/// A loop, a labelled block or the whole function.
struct Target {
    /// The number of the scope that stays.
    frame: usize,
    to: (Place, Ty),
    breaks: Ends,
    continues: Option<Ends>,
}

/// A condition that may not hold.
struct Choice {
    frame: usize,
    otherwise: Ends,
}

#[derive(Default)]
pub struct Scopes {
    /// The ones behind [`Scopes::len`] keep their memory for later.
    frames: Vec<Frame>,
    len: usize,
    targets: Vec<Target>,
    choices: Vec<Choice>,
    unwind: Ends,
    is_coroutine: bool,
    /// What happens to a coroutine that is dropped where it has stopped.
    dropped: Ends,
    spare: Vec<Ends>,
    // Room for `Ends::build`.
    blocks: Vec<At>,
    needs: Vec<u32>,
}

impl Scopes {
    pub fn clear(&mut self, is_coroutine: bool) {
        self.len = 0;
        self.targets.clear();
        self.choices.clear();
        self.unwind.clear();
        self.is_coroutine = is_coroutine;
        self.dropped.clear();
    }

    #[inline]
    pub fn push(&mut self, scope: Scope) {
        if self.len == self.frames.len() {
            self.frames.push(Frame::default());
        }
        let frame = &mut self.frames[self.len];
        frame.scope = Some(scope);
        frame.ends.clear();
        frame.moved.clear();
        frame.forget_ways();
        self.len += 1;
    }

    /// The innermost scope.
    #[inline]
    pub fn top(&self) -> Scope {
        self.frames[self.len - 1].scope.expect("scopes in use have a name")
    }

    fn find(&self, scope: Scope) -> usize {
        self.frames[..self.len].iter().rposition(|frame| frame.scope == Some(scope)).expect("the scope is open")
    }

    /// Leaves the innermost scope.
    #[inline]
    pub fn pop(&mut self, graph: &mut Graph, scope: Scope, at: &mut At) {
        debug_assert_eq!(self.top(), scope);
        if !self.frames[self.len - 1].ends.is_empty() {
            self.end_all(graph, at);
        }
        self.len -= 1;
    }

    fn end_all(&mut self, graph: &mut Graph, at: &mut At) {
        let top = self.len - 1;
        let has_values = self.frames[top].ends.iter().any(|end| end.is_value);
        let can_wait = self.frames[top].ends.iter().any(|end| end.can_wait);
        let mut unwind = if has_values { self.diverge(top) } else { ROOT };
        let mut dropped = if can_wait { self.way_if_dropped(top) } else { ROOT };
        let frame = &self.frames[top];
        for end in frame.ends.iter().rev() {
            if has_values && (end.is_value || self.is_coroutine) {
                debug_assert_eq!(self.unwind.nodes[unwind as usize].end, *end);
                unwind = self.unwind.nodes[unwind as usize].next;
            }
            if can_wait {
                debug_assert_eq!(self.dropped.nodes[dropped as usize].end, *end);
                dropped = self.dropped.nodes[dropped as usize].next;
            }
            if !end.is_value {
                graph.push(*at, Action::StorageDead(end.local));
                continue;
            }
            if frame.moved.contains(&end.local) {
                continue;
            }
            self.unwind.entries.push((unwind, *at));
            if end.can_wait {
                self.dropped.entries.push((dropped, *at));
            }
            let target = graph.block();
            graph.end(*at, drop_whole(end.local, target));
            *at = target;
        }
    }

    fn schedule(&mut self, scope: Scope, end: End) {
        if scope == Scope::FOREVER {
            return;
        }
        for frame in self.frames[..self.len].iter_mut().rev() {
            if end.is_value || self.is_coroutine {
                frame.forget_ways();
            }
            if frame.scope == Some(scope) {
                frame.ends.push(end);
                return;
            }
        }
        unreachable!("{scope:?} is not open, and {:?} ends with it", end.local);
    }

    /// The storage of a variable ends with a scope.
    pub fn end_storage(&mut self, scope: Scope, local: Local) {
        self.schedule(scope, End::storage(local));
    }

    /// The value of a variable is dropped at the end of a scope. Only for types that need it. `can_wait` counts only in a
    /// coroutine: whether that can be dropped itself in the meantime.
    pub fn end_value(&mut self, scope: Scope, local: Local, can_wait: bool) {
        self.schedule(scope, End { local, is_value: true, can_wait });
    }

    /// A call takes these values, which are whole variables of the innermost scope.
    pub fn moved(&mut self, operands: &[Operand]) {
        let frame = &mut self.frames[self.len - 1];
        for operand in operands {
            if let &Operand::Move(Place { local, len: 0, .. }) = operand
                && frame.ends.iter().any(|end| end.is_value && end.local == local)
            {
                frame.moved.push(local);
            }
        }
    }

    /// Where unwinding begins in one of the scopes.
    fn diverge(&mut self, frame: usize) -> u32 {
        let frames = &mut self.frames[..=frame];
        let known = frames.iter().rposition(|frame| frame.unwind.is_some());
        let mut node = known.and_then(|known| frames[known].unwind).unwrap_or(ROOT);
        for frame in &mut frames[known.map_or(0, |known| known + 1)..] {
            for end in frame.ends.iter().filter(|end| end.is_value || self.is_coroutine) {
                node = self.unwind.add(*end, node);
            }
            frame.unwind = Some(node);
        }
        node
    }

    /// Where it begins if a coroutine is dropped in one of the scopes.
    fn way_if_dropped(&mut self, frame: usize) -> u32 {
        let frames = &mut self.frames[..=frame];
        let known = frames.iter().rposition(|frame| frame.dropped.is_some());
        let mut node = known.and_then(|known| frames[known].dropped).unwrap_or(ROOT);
        for frame in &mut frames[known.map_or(0, |known| known + 1)..] {
            for end in &frame.ends {
                node = self.dropped.add(*end, node);
            }
            frame.dropped = Some(node);
        }
        node
    }

    /// The end of this block is a `yield`.
    pub fn may_be_dropped(&mut self, at: At) {
        let node = self.way_if_dropped(self.len - 1);
        self.dropped.entries.push((node, at));
    }

    /// The end of this block may unwind.
    pub fn may_unwind(&mut self, at: At) {
        let node = self.diverge(self.len - 1);
        self.unwind.entries.push((node, at));
    }

    /// Something can now leave the innermost scope early, and leaves its value in this place. If it is a loop, it can also
    /// start again.
    pub fn enter_target(&mut self, to: (Place, Ty), is_loop: bool) {
        let breaks = self.spare.pop().unwrap_or_default();
        let continues = is_loop.then(|| self.spare.pop().unwrap_or_default());
        self.targets.push(Target { frame: self.len - 1, to, breaks, continues });
    }

    /// Nothing leaves it early any more. `normal` is the block at the end, if the end is ever reached.
    pub fn leave_target(&mut self, graph: &mut Graph, normal: At, again: At) -> At {
        let Target { frame, breaks, continues, .. } = self.targets.pop().expect("it was entered");
        debug_assert_eq!(frame, self.len - 1);
        let broken = self.leave(graph, breaks, frame, NONE);
        if let Some(continues) = continues {
            self.leave(graph, continues, frame, again);
        }
        match (normal, broken) {
            (NONE, NONE) => graph.block(),
            (NONE, at) | (at, NONE) => at,
            _ => {
                let both = graph.block();
                graph.jump(normal, both);
                graph.jump(broken, both);
                both
            }
        }
    }

    /// The number of the target with this scope, and where its value goes.
    pub fn target(&self, scope: Scope) -> (usize, (Place, Ty)) {
        let is_wanted = |target: &Target| self.frames[target.frame].scope == Some(scope);
        let number = self.targets.iter().rposition(is_wanted).expect("something can be left");
        (number, self.targets[number].to)
    }

    /// The function itself, for `return`.
    pub fn function(&self) -> (usize, (Place, Ty)) {
        (0, self.targets[0].to)
    }

    /// Leaves a target early, or starts it again.
    pub fn leave_early(&mut self, graph: &mut Graph, at: At, target: usize, is_again: bool) {
        let Target { frame, breaks, continues, .. } = &mut self.targets[target];
        let ends = if is_again { continues.as_mut().expect("only loops start again") } else { breaks };
        let mut node = ROOT;
        for end in self.frames[*frame + 1..self.len].iter().flat_map(|frame| &frame.ends) {
            node = ends.add(*end, node);
        }
        ends.entries.push((node, at));
        graph.end(at, Exit::Leaves);
    }

    /// Begins a condition. If it does not hold, all scopes above this one are left.
    pub fn enter_choice(&mut self, scope: Scope) {
        let frame = if self.top() == scope { self.len - 1 } else { self.find(scope) };
        let otherwise = self.spare.pop().unwrap_or_default();
        self.choices.push(Choice { frame, otherwise });
    }

    /// The condition does not hold.
    pub fn refuse(&mut self, graph: &mut Graph, at: At) {
        let Choice { frame, otherwise } = self.choices.last_mut().expect("this is a condition");
        let mut node = ROOT;
        for end in self.frames[*frame + 1..self.len].iter().flat_map(|frame| &frame.ends) {
            node = otherwise.add(*end, node);
        }
        otherwise.entries.push((node, at));
        graph.end(at, Exit::Leaves);
    }

    /// Ends a condition and returns the block for when it does not hold.
    pub fn leave_choice(&mut self, graph: &mut Graph) -> At {
        let Choice { frame, otherwise } = self.choices.pop().expect("this is a condition");
        match self.leave(graph, otherwise, frame, NONE) {
            NONE => graph.block(),
            at => at,
        }
    }

    /// Builds the ways out of some scopes, down to this one, and returns the block where they meet, if there are any.
    fn leave(&mut self, graph: &mut Graph, mut ends: Ends, frame: usize, root: At) -> At {
        let mut met = root;
        if !ends.entries.is_empty() {
            let mut blocks = std::mem::take(&mut self.blocks);
            ends.build(graph, root, Way::Leaves, &mut blocks, &mut self.needs);
            met = blocks[ROOT as usize];
            if ends.nodes.iter().any(|node| node.end.is_value) {
                // The same drops may unwind. For each node: where unwinding goes on behind it.
                self.needs.clear();
                let start = self.diverge(frame);
                self.needs.push(start);
                for (number, node) in ends.nodes.iter().enumerate().skip(1) {
                    let mut behind = self.needs[node.next as usize];
                    if node.end.is_value {
                        self.unwind.entries.push((behind, blocks[number]));
                    }
                    if node.end.is_value || self.is_coroutine {
                        behind = self.unwind.add(node.end, behind);
                    }
                    self.needs.push(behind);
                }
            }
            if ends.nodes.iter().any(|node| node.end.can_wait) {
                self.needs.clear();
                let start = self.way_if_dropped(frame);
                self.needs.push(start);
                for (number, node) in ends.nodes.iter().enumerate().skip(1) {
                    let behind = self.needs[node.next as usize];
                    if node.end.can_wait {
                        self.dropped.entries.push((behind, blocks[number]));
                    }
                    let own = self.dropped.add(node.end, behind);
                    self.needs.push(own);
                }
            }
            self.blocks = blocks;
        }
        ends.clear();
        self.spare.push(ends);
        met
    }

    /// Forgets everything that ends with the innermost two scopes, an arm of a `match` and its guard.
    pub fn clear_arm(&mut self) {
        for frame in &mut self.frames[self.len - 2..self.len] {
            frame.ends.clear();
            frame.forget_ways();
        }
    }

    /// Builds what happens when the body unwinds, and when it is a coroutine that is dropped where it has stopped.
    pub fn finish(&mut self, graph: &mut Graph) {
        let Scopes { unwind, dropped, blocks, needs, .. } = self;
        if self.is_coroutine {
            dropped.build(graph, NONE, Way::IsDropped, blocks, needs);
            if blocks[ROOT as usize] != NONE {
                graph.end(blocks[ROOT as usize], Exit::Dropped);
            }
            // The drops there may unwind themselves. That has blocks of its own, so that the coroutine does not have to
            // remember which values are still there while it waits.
            for (number, node) in dropped.nodes.iter().enumerate().filter(|(_, node)| node.end.is_value) {
                if blocks[number] != NONE {
                    dropped.entries.push((node.next, blocks[number]));
                }
            }
        }
        unwind.build(graph, NONE, Way::Unwinds, blocks, needs);
        let mut resume = blocks[ROOT as usize];
        if self.is_coroutine {
            dropped.build(graph, resume, Way::Unwinds, blocks, needs);
            resume = blocks[ROOT as usize];
        }
        if resume != NONE {
            graph.end(resume, Exit::Resume);
        }
    }
}
