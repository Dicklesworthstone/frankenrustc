//! Moves constants that a finished body borrows into bodies of their own, so that `&[1, 2]` lives as long as the program
//! (plan §11.5).
//!
//! Which values may leave a body, and in which order they do, is a decision of `rustc`: this module is a port of
//! `compiler/rustc_mir_transform/src/promote_consts.rs` and, for what a value has in it, of
//! `compiler/rustc_const_eval/src/check_consts/qualifs.rs` of Rust commit 6f5af70d544a37fcfaffeca6e18b7dd13ba9deaf (MIT
//! or Apache-2.0). Spike K10 compares the results.

use crate::body::{Action, Block, Body, Borrow, Constant, Local, Operand, Operands, Place, Point, Pointer, Step, Ty};
use crate::body::{Value, Variable};

use super::expr::whole;
use super::graph::{Built, NONE};
use super::tree::Operator;
use super::{Number, Types};

/// What keeps a value from living as long as the program.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Flaw {
    /// Something happens when it goes away.
    Drop,
    /// It can change behind a shared reference.
    Cell,
}

/// What a body is for. The value of a constant is computed only once, so more of it can be moved.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Purpose {
    /// Also a `const fn`, a closure and `const { … }`.
    Function,
    Constant,
    Static,
}

/// Whether a call can move together with its result.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Calls {
    /// The function promises that it always returns the same.
    Always,
    /// Only out of a constant, and only if the constant always makes this call.
    InConstants,
    Never,
}

/// The value of an integer constant.
#[derive(Clone, Copy, Debug)]
pub struct Integer {
    pub bits: u128,
    /// How many bits its type has.
    pub width: u32,
}

/// Knows the constants that the numbers stand for, and more about types.
pub trait Constants: Types {
    fn constant_type(&mut self, constant: Constant) -> Ty;
    /// `&mut T`.
    fn unique_reference(&mut self, ty: Ty) -> Ty;
    /// Whether some value of the type has the flaw.
    fn can_have(&mut self, ty: Ty, flaw: Flaw) -> bool;
    /// Whether the fields of a value do not tell if it has the flaw. That is so for unions, and if the type has the flaw
    /// itself.
    fn hides(&mut self, ty: Ty, flaw: Flaw) -> bool;
    fn is_union(&mut self, ty: Ty) -> bool;
    /// A raw pointer or a pointer to a function.
    fn is_address(&mut self, ty: Ty) -> bool;
    /// Whether the constant may have the flaw, as far as its own body tells.
    fn constant_has(&mut self, constant: Constant, flaw: Flaw) -> bool;
    /// If the constant is the address of a `static`: whether another `static` can read what is there.
    fn static_behind(&mut self, constant: Constant) -> Option<bool>;
    /// Nothing if it is known only after other bodies are checked.
    fn integer(&mut self, constant: Constant) -> Option<Integer>;
    fn calls(&mut self, callee: Ty) -> Calls;
    /// Whether this kind of [`crate::body::Cast`] makes a number out of an address.
    fn exposes(&mut self, kind: u8) -> bool;
}

/// What is known about a variable.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum State {
    /// The program can name it, or it is an argument.
    Named,
    Unseen,
    /// It gets its value here and nowhere else, and is only read after that.
    Set {
        at: Point,
        uses: u32,
        /// The value can live as long as the program.
        is_fine: bool,
    },
    Stays,
    /// Its value has left the body.
    Moved,
}

/// Memory for this work, used by one body after the other.
#[derive(Default)]
pub struct Room {
    states: Vec<State>,
    candidates: Vec<Point>,
    /// The blocks, each after all from which it can be reached except by a loop.
    order: Vec<u32>,
    /// Blocks on the way there, and how many of their successors are left.
    open: Vec<(u32, u32)>,
    is_seen: Vec<bool>,
    pending: Vec<Operand>,
    /// Before which action a variable gets the address of which promoted value.
    inserted: Vec<(Point, Local, u32)>,
    spare: Layout,
    edges: Vec<u32>,
    numbers: Vec<u32>,
}

/// What a new order of blocks changes.
#[derive(Default)]
struct Layout {
    actions: Vec<Action>,
    notes: Vec<u32>,
    blocks: Vec<Block>,
    successors: Vec<u32>,
}

impl Room {
    /// Fills [`Built::promoted`]. In the body, [`Operand::Promoted`] stands for the values.
    pub fn promote(&mut self, built: &mut Built, purpose: Purpose, types: &mut impl Constants) {
        built.promoted.clear();
        if !self.look(built) {
            return;
        }
        let Built { body, notes, .. } = &*built;
        let mut judge = Judge { body, notes, states: &mut self.states, types, purpose, is_certain: None };
        self.candidates.retain(|&at| judge.accepts(at));
        if self.candidates.is_empty() {
            return;
        }
        self.inserted.clear();
        // One candidate can be part of another one, which is further back.
        while let Some(at) = self.candidates.pop() {
            let Action::Assign(to, Value::Ref(how, place)) = built.body.actions[at as usize] else {
                unreachable!("only borrows are candidates");
            };
            if to.len == 0 && self.states[to.local.0 as usize] == State::Moved {
                continue;
            }
            let ty = built.body.locals[place.local.0 as usize].ty;
            let reference = if how.is_unique() { types.unique_reference(ty) } else { types.reference(ty) };
            let mut out = Built::default();
            let variable = Variable { ty: reference, is_mutable: true, is_thread_local: false };
            out.body.locals.push(variable);
            let states = &mut self.states;
            let mut mover = Mover { from: built, states, out: &mut out, pending: &mut self.pending, first: 0 };
            let value = whole(mover.local(place.local, false));
            mover.push(Action::Assign(whole(Local(0)), Value::Ref(how, value)), 0);
            mover.push(Action::Return, 0);
            mover.end_block(false);

            let body = &mut built.body;
            let local = Local(body.locals.len() as u32);
            body.locals.push(variable);
            self.states.push(State::Stays);
            let first = body.steps.len() as u32;
            body.steps.push(Step::Deref);
            body.steps.extend_from_within(place.first as usize..(place.first + place.len) as usize);
            let behind = Place { local, first, len: place.len + 1 };
            body.actions[at as usize] = Action::Assign(to, Value::Ref(how, behind));
            self.inserted.push((at, local, built.promoted.len() as u32));
            built.promoted.push(out);
        }
        self.replace(built);
        self.join(built);
    }

    /// Finds out where each temporary gets its value and how often it is read, and all borrows. Without a borrow of a
    /// temporary there is nothing to do.
    fn look(&mut self, built: &Built) -> bool {
        let body = &built.body;
        let is_temp = |local: Local| local.0 > body.arguments || local.0 == 0;
        let is_borrow = |action: &Action| {
            matches!(action, Action::Assign(_, Value::Ref(how, place))
                if is_temp(place.local) && !matches!(how, Borrow::Fake { .. } | Borrow::Captured))
        };
        if !body.actions.iter().any(is_borrow) {
            return false;
        }
        let states = &mut self.states;
        states.clear();
        states.resize(body.locals.len(), State::Unseen);
        states[1..=body.arguments as usize].fill(State::Named);
        built.named.iter().for_each(|local| states[local.0 as usize] = State::Named);
        self.candidates.clear();
        self.sort(body);
        let mut looker = Looker { body, states: &mut self.states, candidates: &mut self.candidates };
        for &block in &self.order {
            body.blocks[block as usize].points.clone().for_each(|at| looker.action(at));
        }
        !self.candidates.is_empty()
    }

    /// The order is the one of `Postorder` in rustc, backwards. It numbers the promoted values.
    fn sort(&mut self, body: &Body) {
        self.order.clear();
        self.is_seen.clear();
        self.is_seen.resize(body.blocks.len(), false);
        self.is_seen[0] = true;
        self.open.push((0, body.successors(0).len() as u32));
        while let Some((block, left)) = self.open.last_mut() {
            if *left == 0 {
                self.order.push(*block);
                self.open.pop();
                continue;
            }
            *left -= 1;
            let next = body.successors(*block as usize)[*left as usize];
            if !std::mem::replace(&mut self.is_seen[next as usize], true) {
                self.open.push((next, body.successors(next as usize).len() as u32));
            }
        }
        self.order.reverse();
    }

    /// Puts in where the promoted values are used, and takes out what made them.
    fn replace(&mut self, built: &mut Built) {
        self.inserted.sort_unstable_by_key(|&(at, ..)| at);
        let mut inserted = self.inserted.iter().peekable();
        let states = &self.states;
        let is_moved = |local: Local| states[local.0 as usize] == State::Moved;
        let Built { body, notes, .. } = built;
        let Layout { actions: new, notes: new_notes, .. } = &mut self.spare;
        new.clear();
        new_notes.clear();
        for block in &mut body.blocks {
            let first = new.len() as Point;
            for at in block.points.clone() {
                if let Some(&(_, local, n)) = inserted.next_if(|&&(before, ..)| before == at) {
                    new.push(Action::Assign(whole(local), Value::Use(Operand::Promoted(n))));
                    new_notes.push(0);
                }
                let action = body.actions[at as usize];
                match action {
                    Action::Assign(to, _) if to.len == 0 && is_moved(to.local) => continue,
                    Action::StorageLive(local) | Action::StorageDead(local) if is_moved(local) => continue,
                    Action::Call { destination: of, .. } | Action::Drop { place: of, .. }
                        if of.len == 0 && is_moved(of.local) =>
                    {
                        new.push(Action::Nothing);
                        new_notes.push(JUMP);
                        block.successors.end = block.successors.start + 1;
                    }
                    _ => {
                        new.push(action);
                        new_notes.push(notes[at as usize]);
                    }
                }
            }
            block.points = first..new.len() as Point;
        }
        std::mem::swap(&mut body.actions, new);
        std::mem::swap(notes, new_notes);
    }

    /// Joins blocks and leaves out those that nothing reaches any more. The rules are those of
    /// [`super::graph::Graph::finish`].
    fn join(&mut self, built: &mut Built) {
        const BY_JUMP: u32 = 1 << 31;
        let Built { body, notes, .. } = built;
        let (edges, order, numbers) = (&mut self.edges, &mut self.order, &mut self.numbers);
        let jump = |block: u32| {
            let last = body.terminator(block as usize);
            let is_jump = matches!(body.actions[last as usize], Action::Nothing) && notes[last as usize] == JUMP;
            is_jump.then(|| body.successors(block as usize)[0])
        };
        let past = |mut block: u32| {
            let mut steps = 0;
            while let Some(next) = jump(block).filter(|_| body.blocks[block as usize].points.len() == 1) {
                block = next;
                steps += 1;
                if steps > body.blocks.len() {
                    break;
                }
            }
            block
        };
        edges.clear();
        edges.resize(body.blocks.len(), 0);
        edges[0] = 1;
        order.clear();
        order.push(0);
        let mut next = 0;
        while let Some(&block) = order.get(next) {
            next += 1;
            let by_jump = if jump(block).is_some() { BY_JUMP } else { 0 };
            for &to in body.successors(block as usize) {
                let to = past(to);
                let edges = &mut edges[to as usize];
                if *edges & !BY_JUMP == 0 {
                    order.push(to);
                }
                *edges = (*edges + 1) | by_jump;
            }
        }
        let is_joined = |block: u32| block != 0 && edges[block as usize] == BY_JUMP | 1;

        numbers.clear();
        numbers.resize(body.blocks.len(), NONE);
        let mut count = 0;
        for &block in order.iter().filter(|&&block| !is_joined(block)) {
            numbers[block as usize] = count;
            count += 1;
        }
        let Layout { actions: new, notes: new_notes, blocks, successors } = &mut self.spare;
        new.clear();
        new_notes.clear();
        blocks.clear();
        successors.clear();
        for &start in order.iter().filter(|&&block| !is_joined(block)) {
            let (first, first_successor) = (new.len() as Point, successors.len() as u32);
            let mut block = start;
            loop {
                let points = body.blocks[block as usize].points.clone();
                let next = jump(block).map(past).filter(|&next| is_joined(next));
                let last = if next.is_some() { points.end - 1 } else { points.end };
                let points = points.start as usize..last as usize;
                new.extend_from_slice(&body.actions[points.clone()]);
                new_notes.extend_from_slice(&notes[points]);
                let Some(next) = next else { break };
                block = next;
            }
            successors.extend(body.successors(block as usize).iter().map(|&to| numbers[past(to) as usize]));
            let successors = first_successor..successors.len() as u32;
            blocks.push(Block { points: first..new.len() as Point, successors });
        }
        std::mem::swap(&mut body.actions, new);
        std::mem::swap(&mut body.blocks, blocks);
        std::mem::swap(&mut body.successors, successors);
        std::mem::swap(notes, new_notes);
    }
}

/// The note of an [`Action::Nothing`] that only jumps.
const JUMP: u32 = 1;

/// How something happens to a variable.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Use {
    /// All of it gets a value.
    Write,
    Read,
    /// It may change in another way.
    Change,
}

struct Looker<'a> {
    body: &'a Body,
    states: &'a mut [State],
    candidates: &'a mut Vec<Point>,
}

impl Looker<'_> {
    fn local(&mut self, local: Local, how: Use, at: Point) {
        let state = &mut self.states[local.0 as usize];
        *state = match *state {
            State::Named => State::Named,
            State::Unseen if how == Use::Write => State::Set { at, uses: 0, is_fine: false },
            State::Set { at, uses, is_fine } if how == Use::Read => State::Set { at, uses: uses + 1, is_fine },
            _ => State::Stays,
        };
    }

    fn place(&mut self, place: Place, how: Use, at: Point) {
        let how = if place.len > 0 && how == Use::Write { Use::Change } else { how };
        self.local(place.local, how, at);
        self.indices(place, at);
    }

    fn indices(&mut self, place: Place, at: Point) {
        let body = self.body;
        for step in body.path(place) {
            if let Step::Index(local) = *step {
                self.local(local, Use::Read, at);
            }
        }
    }

    fn operand(&mut self, operand: Operand, at: Point) {
        if let Operand::Copy(place) | Operand::Move(place) = operand {
            self.place(place, Use::Read, at);
        }
    }

    fn operands(&mut self, operands: Operands, at: Point) {
        let body = self.body;
        body.operands(operands).iter().for_each(|&operand| self.operand(operand, at));
    }

    fn action(&mut self, at: Point) {
        match self.body.actions[at as usize] {
            Action::Assign(to, value) => {
                self.place(to, Use::Write, at);
                self.value(value, at);
            }
            Action::Look(place) | Action::Mention(place) => self.place(place, Use::Read, at),
            Action::StorageLive(_) | Action::StorageDead(_) | Action::Nothing | Action::Resume => {}
            Action::Ascribe(number) => self.indices(self.body.ascriptions[number as usize].place, at),
            Action::Consume(operand) | Action::Switch(operand) => self.operand(operand, at),
            Action::Return => self.local(Local(0), Use::Read, at),
            // A value that can be promoted does nothing when it goes away.
            Action::Drop { place, .. } if place.len == 0 => {}
            Action::Drop { place, .. } => self.place(place, Use::Change, at),
            Action::Call { callee, arguments, destination, .. } => {
                self.operand(callee, at);
                self.operands(arguments, at);
                self.place(destination, Use::Write, at);
            }
            Action::Assert(operands) => self.operands(operands, at),
        }
    }

    fn value(&mut self, value: Value, at: Point) {
        match value {
            Value::Use(operand) | Value::Repeat(operand) | Value::Cast(_, operand, _) => self.operand(operand, at),
            Value::Ref(how, place) => {
                // `&mut []` can be promoted.
                let is_read = !how.is_unique() || place.len == 0;
                self.place(place, if is_read { Use::Read } else { Use::Change }, at);
                self.candidates.push(at);
            }
            Value::Raw(is_mutable, place) => {
                self.place(place, if is_mutable { Use::Change } else { Use::Read }, at);
            }
            Value::Length(place) | Value::Discriminant(place) => self.place(place, Use::Read, at),
            Value::Compute(operands) | Value::Aggregate { operands, .. } | Value::Closure { operands, .. } => {
                self.operands(operands, at);
            }
            Value::ThreadLocal => {}
        }
    }
}

/// Decides what can be moved.
struct Judge<'a, T> {
    body: &'a Body,
    notes: &'a [u32],
    states: &'a mut [State],
    types: &'a mut T,
    purpose: Purpose,
    /// Which blocks run whenever the body has a result. Only constants need it.
    is_certain: Option<Vec<bool>>,
}

fn before_last(place: Place) -> Place {
    Place { len: place.len - 1, ..place }
}

impl<T: Constants> Judge<'_, T> {
    fn accepts(&mut self, at: Point) -> bool {
        let Action::Assign(_, Value::Ref(how, place)) = self.body.actions[at as usize] else {
            unreachable!("only borrows are candidates");
        };
        self.local(place.local) && self.borrow(how, place) && !self.body.path(place).contains(&Step::Deref)
    }

    fn type_of(&mut self, place: Place) -> Ty {
        let mut ty = self.body.locals[place.local.0 as usize].ty;
        for step in self.body.path(place) {
            ty = match *step {
                Step::Deref => self.types.behind(ty),
                Step::Field(_, ty) | Step::Elements { ty, .. } => ty,
                Step::Variant(_) => ty,
                Step::Index(_) | Step::Element { .. } => self.types.element(ty),
            };
        }
        ty
    }

    fn type_of_operand(&mut self, operand: Operand) -> Ty {
        match operand {
            Operand::Copy(place) | Operand::Move(place) => self.type_of(place),
            Operand::Constant(constant, _) => self.types.constant_type(constant),
            Operand::Promoted(_) => unreachable!("nothing is promoted yet"),
        }
    }

    /// The place of a reference, if this is all that is behind it. Borrowing that is like a copy of the reference.
    fn reborrowed(&mut self, place: Place) -> Option<Place> {
        if self.body.path(place).last() != Some(&Step::Deref) {
            return None;
        }
        let reference = before_last(place);
        let ty = self.type_of(reference);
        matches!(self.types.of(ty).pointer, Some(Pointer::Shared | Pointer::Unique)).then_some(reference)
    }

    // What a value has in it.

    fn local_has(&mut self, local: Local, flaw: Flaw) -> bool {
        let State::Set { at, .. } = self.states[local.0 as usize] else { return false };
        let ty = self.body.locals[local.0 as usize].ty;
        match self.body.actions[at as usize] {
            Action::Assign(_, value) => self.value_has(value, ty, flaw),
            _ => self.types.can_have(ty, flaw),
        }
    }

    fn value_has(&mut self, value: Value, ty: Ty, flaw: Flaw) -> bool {
        match value {
            Value::ThreadLocal => self.types.can_have(ty, flaw),
            Value::Discriminant(place) => self.place_has(place, flaw),
            Value::Use(operand) | Value::Repeat(operand) | Value::Cast(_, operand, _) => {
                self.operand_has(operand, flaw)
            }
            Value::Ref(_, place) | Value::Raw(_, place) | Value::Length(place) => {
                let place = self.reborrowed(place).unwrap_or(place);
                self.place_has(place, flaw)
            }
            Value::Aggregate { .. } if self.types.hides(ty, flaw) => self.types.can_have(ty, flaw),
            Value::Compute(operands) | Value::Aggregate { operands, .. } | Value::Closure { operands, .. } => {
                let body = self.body;
                body.operands(operands).iter().any(|&operand| self.operand_has(operand, flaw))
            }
        }
    }

    fn place_has(&mut self, mut place: Place, flaw: Flaw) -> bool {
        while let Some(&step) = self.body.path(place).last() {
            if let Step::Index(local) = step
                && self.local_has(local, flaw)
            {
                return true;
            }
            let ty = self.type_of(place);
            if !self.types.can_have(ty, flaw) {
                return false;
            }
            if step == Step::Deref {
                return true;
            }
            place = before_last(place);
        }
        self.local_has(place.local, flaw)
    }

    fn operand_has(&mut self, operand: Operand, flaw: Flaw) -> bool {
        match operand {
            Operand::Copy(place) | Operand::Move(place) => self.place_has(place, flaw),
            Operand::Constant(constant, _) => self.types.constant_has(constant, flaw),
            Operand::Promoted(_) => unreachable!("nothing is promoted yet"),
        }
    }

    // Whether something can be computed ahead of time, without a new error.

    fn local(&mut self, local: Local) -> bool {
        let State::Set { at, uses, is_fine } = self.states[local.0 as usize] else { return false };
        if self.local_has(local, Flaw::Drop) {
            return false;
        }
        if is_fine {
            return true;
        }
        let is_fine = match self.body.actions[at as usize] {
            Action::Assign(_, value) => self.value(value, self.notes[at as usize]),
            Action::Call { callee, arguments, .. } => self.call(callee, arguments, at),
            _ => unreachable!("nothing else gives a variable its value"),
        };
        self.states[local.0 as usize] = if is_fine { State::Set { at, uses, is_fine } } else { State::Stays };
        is_fine
    }

    fn borrow(&mut self, how: Borrow, place: Place) -> bool {
        match how {
            Borrow::Fake { .. } | Borrow::Captured => false,
            Borrow::Shared => !self.local_has(place.local, Flaw::Cell),
            Borrow::Unique | Borrow::TwoPhase => {
                let ty = self.type_of(place);
                self.types.length(ty).is_some_and(|length| length.number == Some(0))
            }
        }
    }

    fn place(&mut self, mut place: Place) -> bool {
        while let Some(&step) = self.body.path(place).last() {
            let base = before_last(place);
            let is_fine = match step {
                Step::Element { .. } | Step::Elements { .. } => true,
                Step::Variant(_) => false,
                Step::Deref => base.len == 0 && self.reads_static(base.local),
                Step::Index(index) => self.is_within(base, index) && self.local(index),
                Step::Field(..) => {
                    let ty = self.type_of(base);
                    !self.types.is_union(ty)
                }
            };
            if !is_fine {
                return false;
            }
            place = base;
        }
        self.local(place.local)
    }

    /// The constant that is all of a variable's value.
    fn constant_in(&self, local: Local) -> Option<Constant> {
        let State::Set { at, .. } = self.states[local.0 as usize] else { return None };
        match self.body.actions[at as usize] {
            Action::Assign(_, Value::Use(Operand::Constant(constant, _))) => Some(constant),
            _ => None,
        }
    }

    /// Using a `static` reads what is behind its address. Only other ones can do that ahead of time.
    fn reads_static(&mut self, local: Local) -> bool {
        let Some(constant) = self.constant_in(local) else { return false };
        self.purpose == Purpose::Static && self.types.static_behind(constant) == Some(true)
    }

    fn is_within(&mut self, array: Place, index: Local) -> bool {
        let Some(constant) = self.constant_in(index) else { return false };
        let Some(Integer { bits, .. }) = self.types.integer(constant) else { return false };
        let ty = self.type_of(array);
        let length = self.types.length(ty).and_then(|length| length.number);
        length.is_some_and(|length| bits < length.into())
    }

    fn operand(&mut self, operand: Operand) -> bool {
        match operand {
            Operand::Copy(place) | Operand::Move(place) => self.place(place),
            Operand::Constant(constant, _) => {
                self.types.static_behind(constant).is_none() || self.purpose == Purpose::Static
            }
            Operand::Promoted(_) => unreachable!("nothing is promoted yet"),
        }
    }

    fn operands(&mut self, operands: Operands) -> bool {
        let body = self.body;
        body.operands(operands).iter().all(|&operand| self.operand(operand))
    }

    fn value(&mut self, value: Value, note: u32) -> bool {
        match value {
            Value::Use(operand) | Value::Repeat(operand) => self.operand(operand),
            Value::Cast(kind, operand, _) => !self.types.exposes(kind) && self.operand(operand),
            Value::Ref(how, place) => {
                let simple = self.reborrowed(place).unwrap_or(place);
                self.place(simple) && self.borrow(how, place)
            }
            // Making a raw pointer is no problem, only using it is.
            Value::Raw(_, place) | Value::Length(place) => {
                self.reborrowed(place).is_some_and(|reference| self.place(reference))
            }
            Value::Discriminant(place) => self.place(place),
            Value::Compute(operands) => {
                let is_possible = match *self.body.operands(operands) {
                    [left, right] => self.is_possible(note, left, right),
                    _ => true,
                };
                is_possible && self.operands(operands)
            }
            Value::Aggregate { operands, .. } | Value::Closure { operands, .. } => self.operands(operands),
            Value::ThreadLocal => false,
        }
    }

    /// Whether an operator has a result for any left value. Nobody can compare addresses ahead of time.
    fn is_possible(&mut self, note: u32, left: Operand, right: Operand) -> bool {
        let ty = self.type_of_operand(left);
        if self.types.is_address(ty) {
            return false;
        }
        let is_division = note == Operator::Div as u32 + 1 || note == Operator::Rem as u32 + 1;
        let number = self.types.of(ty).number;
        if !is_division || number == Number::Other {
            return true;
        }
        let mut integer = |operand| match operand {
            Operand::Constant(constant, _) => self.types.integer(constant),
            _ => None,
        };
        let Some(Integer { bits, width }) = integer(right).filter(|right| right.bits != 0) else { return false };
        let is_minus_one = number == Number::Signed && bits == u128::MAX >> (128 - width);
        !is_minus_one || integer(left).is_some_and(|left| left.bits != 1 << (width - 1))
    }

    fn call(&mut self, callee: Operand, arguments: Operands, at: Point) -> bool {
        if !self.operand(callee) || !self.operands(arguments) {
            return false;
        }
        let ty = self.type_of_operand(callee);
        match self.types.calls(ty) {
            Calls::Always => true,
            // The call may panic. That must not become an error if nothing ever reaches it.
            Calls::InConstants => self.purpose != Purpose::Function && self.is_certain(at),
            Calls::Never => false,
        }
    }

    /// Whether this action runs whenever the body has a result.
    fn is_certain(&mut self, at: Point) -> bool {
        let body = self.body;
        let is_certain = self.is_certain.get_or_insert_with(|| {
            let mut is_certain = vec![false; body.blocks.len()];
            let mut block = 0;
            loop {
                is_certain[block] = true;
                let last = body.terminator(block) as usize;
                let goes_on = match body.actions[last] {
                    Action::Nothing => self.notes[last] == JUMP,
                    Action::Call { returns, .. } => returns,
                    Action::Drop { .. } | Action::Assert(_) => true,
                    _ => false,
                };
                // It could be a loop that never ends.
                let next = body.successors(block).first().filter(|&&next| goes_on && !is_certain[next as usize]);
                let Some(&next) = next else { break is_certain };
                block = next as usize;
            }
        });
        is_certain[body.blocks.partition_point(|block| block.points.end <= at)]
    }
}

/// Copies a value and all that it consists of into a body of its own.
struct Mover<'a> {
    from: &'a Built,
    states: &'a mut [State],
    out: &'a mut Built,
    /// Operands that wait for the rest of their list.
    pending: &'a mut Vec<Operand>,
    /// Where the block that grows begins.
    first: Point,
}

impl Mover<'_> {
    fn push(&mut self, action: Action, note: u32) {
        self.out.body.actions.push(action);
        self.out.notes.push(note);
    }

    fn end_block(&mut self, goes_on: bool) {
        let body = &mut self.out.body;
        let first = body.successors.len() as u32;
        if goes_on {
            body.successors.push(body.blocks.len() as u32 + 1);
        }
        let end = body.actions.len() as Point;
        body.blocks.push(Block { points: self.first..end, successors: first..body.successors.len() as u32 });
        self.first = end;
    }

    /// The variable that has the value of this one there. If something else needs the value too, it is computed twice.
    fn local(&mut self, local: Local, is_kept: bool) -> Local {
        let State::Set { at, uses, .. } = self.states[local.0 as usize] else {
            unreachable!("only what is fine is moved");
        };
        let is_kept = is_kept || uses > 1;
        if !is_kept {
            self.states[local.0 as usize] = State::Moved;
        }
        let ty = self.from.body.locals[local.0 as usize].ty;
        let new = Local(self.out.body.locals.len() as u32);
        self.out.body.locals.push(Variable { ty, is_mutable: true, is_thread_local: false });
        match self.from.body.actions[at as usize] {
            Action::Assign(_, value) => {
                let value = self.value(value, is_kept);
                self.push(Action::Assign(whole(new), value), self.from.notes[at as usize]);
            }
            Action::Call { callee, arguments, .. } => {
                let callee = self.operand(callee, is_kept);
                let arguments = self.operands(arguments, is_kept);
                self.push(Action::Call { callee, arguments, destination: whole(new), returns: true }, 0);
                self.end_block(true);
            }
            _ => unreachable!("nothing else gives a variable its value"),
        }
        new
    }

    fn place(&mut self, place: Place, is_kept: bool) -> Place {
        let local = self.local(place.local, is_kept);
        let from = self.from;
        let step = |step: &Step| match *step {
            Step::Index(index) => Step::Index(self.local(index, is_kept)),
            other => other,
        };
        let steps: Vec<Step> = from.body.path(place).iter().map(step).collect();
        let body = &mut self.out.body;
        let first = if steps.is_empty() { 0 } else { body.steps.len() as u32 };
        body.steps.extend_from_slice(&steps);
        Place { local, first, len: place.len }
    }

    fn operand(&mut self, operand: Operand, is_kept: bool) -> Operand {
        match operand {
            Operand::Copy(place) => Operand::Copy(self.place(place, is_kept)),
            Operand::Move(place) => Operand::Move(self.place(place, is_kept)),
            other => other,
        }
    }

    fn operands(&mut self, operands: Operands, is_kept: bool) -> Operands {
        let start = self.pending.len();
        let from = self.from;
        for &operand in from.body.operands(operands) {
            let operand = self.operand(operand, is_kept);
            self.pending.push(operand);
        }
        let all = &mut self.out.body.operands;
        let first = all.len() as u32;
        all.extend(self.pending.drain(start..));
        (first, operands.1)
    }

    fn value(&mut self, value: Value, is_kept: bool) -> Value {
        match value {
            Value::Use(operand) => Value::Use(self.operand(operand, is_kept)),
            Value::Repeat(operand) => Value::Repeat(self.operand(operand, is_kept)),
            Value::Ref(how, place) => Value::Ref(how, self.place(place, is_kept)),
            Value::Raw(is_mutable, place) => Value::Raw(is_mutable, self.place(place, is_kept)),
            Value::Length(place) => Value::Length(self.place(place, is_kept)),
            Value::Cast(kind, operand, ty) => Value::Cast(kind, self.operand(operand, is_kept), ty),
            Value::Compute(operands) => Value::Compute(self.operands(operands, is_kept)),
            Value::Discriminant(place) => Value::Discriminant(self.place(place, is_kept)),
            Value::Aggregate { variant, field, operands, written } => {
                let operands = self.operands(operands, is_kept);
                Value::Aggregate { variant, field, operands, written }
            }
            Value::Closure { body, operands } => {
                let operands = self.operands(operands, is_kept);
                Value::Closure { body, operands }
            }
            Value::ThreadLocal => Value::ThreadLocal,
        }
    }
}
