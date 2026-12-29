//! The blocks of a body while it is built. Several of them grow at the same time, so what happens in a block is a chain. At
//! the end, everything that can be reached is laid out in order.
//!
//! What is left out there follows `rustc_mir_transform/src/simplify.rs` and
//! `rustc_mir_transform/src/lint_and_remove_uninhabited.rs` of Rust commit 6f5af70d544a37fcfaffeca6e18b7dd13ba9deaf (MIT or
//! Apache-2.0): chains of jumps, blocks with one predecessor, and what follows a call that cannot return.

use crate::body::{self, Action, Ascription, Body, Local, Operand, Operands, Place, Step, Ty, Value, Variable};

use super::tree::Operator;

/// The number of a block.
pub type At = u32;

pub const NONE: u32 = u32::MAX;

/// How a block ends.
#[derive(Clone, Copy, Debug)]
pub enum Exit {
    /// Not known yet.
    Open,
    /// Through the drops of some scopes, which are not built yet.
    Leaves,
    Jump(At),
    Unreachable,
    Return,
    /// Unwinding goes on in the caller.
    Resume,
    /// Some of [`Graph::cases`], and where all other values go.
    Switch {
        on: Operand,
        cases: (u32, u32),
        otherwise: At,
    },
    /// The second successor is there only so that the borrow checker does not see what can never happen.
    FalseEdge {
        real: At,
        imaginary: At,
    },
    FalseUnwind {
        real: At,
        unwind: At,
    },
    Call {
        callee: Operand,
        arguments: Operands,
        destination: (Place, Ty),
        target: At,
        unwind: At,
    },
    Drop {
        place: Place,
        is_replaced: bool,
        target: At,
        unwind: At,
        /// Where a coroutine goes on that is dropped while it waits for the end of this drop.
        dropped: At,
    },
    /// See [`Action::Yield`].
    Yield {
        value: Operand,
        given: Place,
        target: At,
        dropped: At,
    },
    /// See [`Action::Dropped`].
    Dropped,
    Assert {
        /// The condition, then what the message shows.
        operands: Operands,
        fault: Fault,
        target: At,
        unwind: At,
    },
}

/// What an assertion prevents.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum Fault {
    Bounds,
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Shl,
    Shr,
    Negate,
    DivideByZero,
    RemainderByZero,
}

impl Fault {
    /// The value of the condition with which everything is fine.
    pub fn expected(self) -> bool {
        matches!(self, Fault::Bounds | Fault::Shl | Fault::Shr)
    }
}

/// Why a place is looked at.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum Reason {
    Match,
    Let,
    Guard,
    GuardBinding,
    Index,
}

struct Draft {
    first: u32,
    last: u32,
    exit: Exit,
}

struct Link {
    action: Action,
    note: u32,
    next: u32,
}

#[derive(Default)]
pub struct Graph {
    links: Vec<Link>,
    blocks: Vec<Draft>,
    pub cases: Vec<(u128, At)>,
    pub steps: Vec<Step>,
    pub operands: Vec<Operand>,
    pub locals: Vec<Variable>,
    /// See [`Built::named`].
    pub named: Vec<Local>,
    /// See [`Built::written`].
    written: Vec<u32>,
    /// The ascriptions that belong to declarations of variables. In [`Body::ascriptions`], they come first.
    pub declared: Vec<Ascription>,
    /// The ones that belong to an [`Action::Ascribe`], which has the number that they have here.
    pub ascriptions: Vec<Ascription>,
    // Room for the layout.
    edges: Vec<u32>,
    order: Vec<At>,
    numbers: Vec<u32>,
}

/// A finished body.
#[derive(Default)]
pub struct Built {
    pub body: Body,
    /// What the borrow checker does not need to know about each action: the operator, the fault or the reason, plus one. For
    /// a switch, where its values begin.
    pub notes: Vec<u32>,
    /// The values for all successors of the switches but the last one.
    pub values: Vec<u128>,
    /// The variables that the program can name, except for arguments.
    pub named: Vec<Local>,
    /// The types that the program wrote, by their numbers in the [`super::tree::Tree`]. The body refers to them by their
    /// places in this list, and so do the promoted constants. The same type stands here again for each place where it is
    /// written, because the regions that it leaves open are others each time. What a type demands counts even if no action
    /// refers to it: the program never gets there, or it is the type of a `_`.
    pub written: Vec<u32>,
    /// What [`Operand::Promoted`] stands for, see [`super::promote`].
    pub promoted: Vec<Built>,
}

impl Graph {
    pub fn clear(&mut self) {
        self.links.clear();
        self.blocks.clear();
        self.cases.clear();
        self.steps.clear();
        self.operands.clear();
        self.locals.clear();
        self.named.clear();
        self.written.clear();
        self.declared.clear();
        self.ascriptions.clear();
    }

    /// Enters a type that the program wrote at one place, and says what the body calls it.
    #[inline]
    pub fn write(&mut self, ty: u32) -> u32 {
        self.written.push(ty);
        self.written.len() as u32 - 1
    }

    #[inline]
    pub fn block(&mut self) -> At {
        self.blocks.push(Draft { first: NONE, last: NONE, exit: Exit::Open });
        self.blocks.len() as u32 - 1
    }

    #[inline]
    pub fn local(&mut self, ty: Ty, is_mutable: bool) -> Local {
        self.locals.push(Variable { ty, is_mutable, is_thread_local: false });
        Local(self.locals.len() as u32 - 1)
    }

    pub fn place(&mut self, local: Local, steps: &[Step]) -> Place {
        let first = if steps.is_empty() { 0 } else { self.steps.len() as u32 };
        self.steps.extend_from_slice(steps);
        Place { local, first, len: steps.len() as u32 }
    }

    pub fn is_same(&self, one: Place, other: Place) -> bool {
        let steps = |place: Place| &self.steps[place.first as usize..][..place.len as usize];
        one.local == other.local && one.len == other.len && (one.first == other.first || steps(one) == steps(other))
    }

    #[inline]
    pub fn push(&mut self, at: At, action: Action) {
        self.push_noted(at, action, 0);
    }

    #[inline]
    pub fn push_noted(&mut self, at: At, action: Action, note: u32) {
        let link = self.links.len() as u32;
        self.links.push(Link { action, note, next: NONE });
        let block = &mut self.blocks[at as usize];
        debug_assert!(matches!(block.exit, Exit::Open));
        if block.first == NONE {
            block.first = link;
        } else {
            self.links[block.last as usize].next = link;
        }
        block.last = link;
    }

    #[inline]
    pub fn assign(&mut self, at: At, to: Place, value: Value) {
        self.push(at, Action::Assign(to, value));
    }

    #[inline]
    pub fn compute(&mut self, at: At, to: Place, operator: Operator, operands: &[Operand]) {
        let operands = self.operands(operands);
        self.push_noted(at, Action::Assign(to, Value::Compute(operands)), operator as u32 + 1);
    }

    #[inline]
    pub fn look(&mut self, at: At, place: Place, reason: Reason) {
        self.push_noted(at, Action::Look(place), reason as u32 + 1);
    }

    pub fn operands(&mut self, operands: &[Operand]) -> Operands {
        let first = self.operands.len() as u32;
        self.operands.extend_from_slice(operands);
        (first, operands.len() as u32)
    }

    #[inline]
    pub fn end(&mut self, at: At, exit: Exit) {
        let block = &mut self.blocks[at as usize];
        debug_assert!(matches!(block.exit, Exit::Open), "a block ends twice");
        block.exit = exit;
    }

    #[inline]
    pub fn jump(&mut self, from: At, to: At) {
        self.end(from, Exit::Jump(to));
    }

    #[inline]
    pub fn exit(&mut self, at: At) -> &mut Exit {
        &mut self.blocks[at as usize].exit
    }

    /// Past blocks that only jump on.
    fn past(&self, mut at: At) -> At {
        let mut steps = 0;
        while let Draft { first: NONE, exit: Exit::Jump(to), .. } = self.blocks[at as usize] {
            at = to;
            steps += 1;
            if steps > self.blocks.len() {
                break;
            }
        }
        at
    }

    fn successors(&self, exit: Exit, mut each: impl FnMut(At)) {
        let all = match exit {
            Exit::Open | Exit::Leaves => unreachable!("a block without an end is reached"),
            Exit::Unreachable | Exit::Return | Exit::Resume | Exit::Dropped => return,
            Exit::Jump(to) => [to, NONE, NONE],
            Exit::FalseEdge { real, imaginary } => [real, imaginary, NONE],
            Exit::FalseUnwind { real, unwind } => [real, unwind, NONE],
            Exit::Call { target, unwind, .. } | Exit::Assert { target, unwind, .. } => [target, unwind, NONE],
            Exit::Drop { target, unwind, dropped, .. } => [target, unwind, dropped],
            Exit::Yield { target, dropped, .. } => [target, dropped, NONE],
            Exit::Switch { cases: (first, len), otherwise, .. } => {
                self.cases[first as usize..][..len as usize].iter().for_each(|&(_, to)| each(to));
                [otherwise, NONE, NONE]
            }
        };
        for at in all {
            if at != NONE {
                each(at);
            }
        }
    }

    /// Lays out what can be reached. A call whose result nobody can have does not return.
    pub fn finish(&mut self, arguments: u32, mut can_exist: impl FnMut(Ty) -> bool, out: &mut Built) {
        const SEEN: u32 = 1 << 31;
        let count = self.blocks.len();
        let mut edges = std::mem::take(&mut self.edges);
        let mut order = std::mem::take(&mut self.order);
        let mut numbers = std::mem::take(&mut self.numbers);
        edges.clear();
        edges.resize(count, 0);
        order.clear();
        numbers.clear();
        numbers.resize(count, NONE);

        // Which blocks are reached, and by how many edges. The top bit says that a jump leads there.
        edges[0] = 1;
        order.push(0);
        let mut next = 0;
        while let Some(&at) = order.get(next) {
            next += 1;
            let exit = &mut self.blocks[at as usize].exit;
            if let Exit::Call { destination: (_, ty), target, .. } = exit
                && *target != NONE
                && !can_exist(*ty)
            {
                *target = NONE;
            }
            let exit = *exit;
            let is_jump = matches!(exit, Exit::Jump(_));
            self.successors(exit, |to| {
                let to = self.past(to);
                let edges = &mut edges[to as usize];
                if *edges & !SEEN == 0 {
                    order.push(to);
                }
                *edges += 1;
                if is_jump {
                    *edges |= SEEN;
                }
            });
        }
        let is_joined = |edges: &[u32], at: At| edges[at as usize] == SEEN | 1 && at != 0;

        // Every block that is not joined to its only predecessor gets a number. Those with nothing in them that cannot be
        // reached at run time share one.
        let mut kept = 0;
        let mut dead = NONE;
        for &at in &order {
            if is_joined(&edges, at) {
                continue;
            }
            let block = &self.blocks[at as usize];
            if block.first == NONE && matches!(block.exit, Exit::Unreachable) {
                if dead == NONE {
                    dead = kept;
                    kept += 1;
                    numbers[at as usize] = dead;
                } else {
                    numbers[at as usize] = dead | SEEN;
                }
                continue;
            }
            numbers[at as usize] = kept;
            kept += 1;
        }

        let Built { body, notes, values, named, written, promoted } = out;
        promoted.clear();
        std::mem::swap(named, &mut self.named);
        std::mem::swap(written, &mut self.written);
        body.blocks.clear();
        body.successors.clear();
        body.actions.clear();
        notes.clear();
        values.clear();
        body.arguments = arguments;
        body.declared = self.declared.len() as u32;
        body.ascriptions.clear();
        body.ascriptions.append(&mut self.declared);
        body.ascriptions.append(&mut self.ascriptions);
        for &start in &order {
            if is_joined(&edges, start) || numbers[start as usize] & SEEN != 0 {
                continue;
            }
            let (first, first_successor) = (body.actions.len() as u32, body.successors.len() as u32);
            let mut at = start;
            let exit = loop {
                let block = &self.blocks[at as usize];
                let mut link = block.first;
                while link != NONE {
                    let &Link { mut action, note, next } = &self.links[link as usize];
                    if let Action::Ascribe(number) = &mut action {
                        *number += body.declared;
                    }
                    body.actions.push(action);
                    notes.push(note);
                    link = next;
                }
                if let Exit::Jump(to) = block.exit {
                    let to = self.past(to);
                    if is_joined(&edges, to) {
                        at = to;
                        continue;
                    }
                }
                break block.exit;
            };
            let (action, note) = match exit {
                Exit::Open | Exit::Leaves => unreachable!("a block without an end is reached"),
                Exit::Jump(_) => (Action::Nothing, 1),
                Exit::Unreachable => (Action::Nothing, 2),
                Exit::FalseEdge { .. } => (Action::Nothing, 3),
                Exit::FalseUnwind { .. } => (Action::Nothing, 4),
                Exit::Return => (Action::Return, 0),
                Exit::Resume => (Action::Resume, 0),
                Exit::Switch { on, cases: (first, len), .. } => {
                    let start = values.len() as u32;
                    values.extend(self.cases[first as usize..][..len as usize].iter().map(|&(value, _)| value));
                    (Action::Switch(on), start)
                }
                Exit::Call { callee, arguments, destination: (destination, _), target, .. } => {
                    (Action::Call { callee, arguments, destination, returns: target != NONE }, 0)
                }
                Exit::Drop { place, is_replaced, dropped, .. } => {
                    (Action::Drop { place, is_replaced, has_way_out: dropped != NONE }, 0)
                }
                Exit::Yield { value, given, .. } => (Action::Yield { value, given }, 0),
                Exit::Dropped => (Action::Dropped, 0),
                Exit::Assert { operands, fault, .. } => (Action::Assert(operands), fault as u32 + 1),
            };
            body.actions.push(action);
            notes.push(note);
            self.successors(exit, |to| body.successors.push(numbers[self.past(to) as usize] & !SEEN));
            body.blocks.push(body::Block {
                points: first..body.actions.len() as u32,
                successors: first_successor..body.successors.len() as u32,
            });
        }
        std::mem::swap(&mut body.locals, &mut self.locals);
        std::mem::swap(&mut body.steps, &mut self.steps);
        std::mem::swap(&mut body.operands, &mut self.operands);
        (self.edges, self.order, self.numbers) = (edges, order, numbers);
    }
}
