//! What is dropped where, on every way out of a scope: its end, `break`, a condition that does not hold, and unwinding.
//!
//! Ported from `compiler/rustc_mir_build/src/builder/scope.rs` of Rust commit 6f5af70d544a37fcfaffeca6e18b7dd13ba9deaf
//! (MIT or Apache-2.0). Drops that several ways out have in common are built once. For that, they form a tree with the last
//! drop at the root.

use crate::body::{Action, Local, Operand, Place, Ty};

use super::graph::{At, Exit, Graph, NONE};
use super::regions::Scope;

/// The end of a variable: its value is dropped, or its storage is free again.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct End {
    local: Local,
    is_value: bool,
}

#[derive(Default)]
struct Frame {
    scope: Option<Scope>,
    ends: Vec<End>,
    /// Values that a call has taken. They are dropped only if it unwinds.
    moved: Vec<Local>,
    /// The node of [`Scopes::unwind`] where unwinding out of this scope begins, if it is known.
    unwind: Option<u32>,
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
        let end = End { local: Local(NONE), is_value: false };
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
    fn build(&mut self, graph: &mut Graph, root: At, is_unwinding: bool, blocks: &mut Vec<At>, needs: &mut Vec<u32>) {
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
            if is_unwinding {
                unwind_to(graph, from, blocks[node]);
            } else {
                debug_assert!(matches!(graph.exit(from), Exit::Leaves));
                *graph.exit(from) = Exit::Jump(blocks[node]);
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
                let place = Place { local: node.end.local, first: 0, len: 0 };
                graph.end(at, Exit::Drop { place, is_replaced: false, target, unwind: NONE });
            } else {
                graph.push(at, Action::StorageDead(node.end.local));
                if target != at {
                    graph.jump(at, target);
                }
            }
        }
    }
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
    spare: Vec<Ends>,
    // Room for `Ends::build`.
    blocks: Vec<At>,
    needs: Vec<u32>,
}

impl Scopes {
    pub fn clear(&mut self) {
        self.len = 0;
        self.targets.clear();
        self.choices.clear();
        self.unwind.clear();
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
        frame.unwind = None;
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
        let mut unwind = if has_values { self.diverge(top) } else { ROOT };
        let frame = &self.frames[top];
        for end in frame.ends.iter().rev() {
            if !end.is_value {
                graph.push(*at, Action::StorageDead(end.local));
                continue;
            }
            debug_assert_eq!(self.unwind.nodes[unwind as usize].end, *end);
            unwind = self.unwind.nodes[unwind as usize].next;
            if frame.moved.contains(&end.local) {
                continue;
            }
            self.unwind.entries.push((unwind, *at));
            let target = graph.block();
            let place = Place { local: end.local, first: 0, len: 0 };
            graph.end(*at, Exit::Drop { place, is_replaced: false, target, unwind: NONE });
            *at = target;
        }
    }

    fn schedule(&mut self, scope: Scope, end: End) {
        if scope == Scope::FOREVER {
            return;
        }
        for frame in self.frames[..self.len].iter_mut().rev() {
            if end.is_value {
                frame.unwind = None;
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
        self.schedule(scope, End { local, is_value: false });
    }

    /// The value of a variable is dropped at the end of a scope. Only for types that need it.
    pub fn end_value(&mut self, scope: Scope, local: Local) {
        self.schedule(scope, End { local, is_value: true });
    }

    /// A call takes these values, which are whole variables of the innermost scope.
    pub fn moved(&mut self, operands: &[Operand]) {
        let frame = &mut self.frames[self.len - 1];
        for operand in operands {
            if let &Operand::Move(Place { local, len: 0, .. }) = operand
                && frame.ends.contains(&End { local, is_value: true })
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
            for end in frame.ends.iter().filter(|end| end.is_value) {
                node = self.unwind.add(*end, node);
            }
            frame.unwind = Some(node);
        }
        node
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
            ends.build(graph, root, false, &mut blocks, &mut self.needs);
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
                        behind = self.unwind.add(node.end, behind);
                    }
                    self.needs.push(behind);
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
            frame.unwind = None;
        }
    }

    /// Builds what happens when the body unwinds.
    pub fn finish(&mut self, graph: &mut Graph) {
        self.unwind.build(graph, NONE, true, &mut self.blocks, &mut self.needs);
        let root = self.blocks[ROOT as usize];
        if root != NONE {
            graph.end(root, Exit::Resume);
        }
    }
}
