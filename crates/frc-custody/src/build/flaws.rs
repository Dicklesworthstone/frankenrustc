//! What a value has in it that keeps it from living as long as the program (plan §11.5). A type alone says too much:
//! nothing in `None::<Cell<u32>>` can change, and nothing happens when it goes away.
//!
//! Ported from Rust commit 6f5af70d544a37fcfaffeca6e18b7dd13ba9deaf (MIT or Apache-2.0):
//! `compiler/rustc_const_eval/src/check_consts/qualifs.rs` says what a value has, given what its variables have, and
//! `compiler/rustc_const_eval/src/check_consts/resolver.rs` and `compiler/rustc_const_eval/src/check_consts/check.rs`
//! follow the variables of a constant to its result. Spike K10 compares the answers.

use crate::body::{Action, Body, Local, Operand, Operands, Place, Point, Pointer, Step, Ty, Value};

use super::Types;
use super::graph::Built;
use super::promote::Constants;

/// What keeps a value from living as long as the program.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Flaw {
    /// Something happens when it goes away.
    Drop,
    /// It can change behind a shared reference.
    Cell,
}

/// A place without its last step.
pub(super) fn before_last(place: Place) -> Place {
    Place { len: place.len - 1, ..place }
}

/// Answers for values, for somebody who knows the answers for variables.
pub(super) trait Insight<'a> {
    type Types: Constants;

    fn body(&self) -> &'a Body;
    fn types(&mut self) -> &mut Self::Types;
    fn local_has(&mut self, local: Local, flaw: Flaw) -> bool;

    fn type_of(&mut self, place: Place) -> Ty {
        let body = self.body();
        let mut ty = body.locals[place.local.0 as usize].ty;
        for step in body.path(place) {
            ty = match *step {
                Step::Deref => self.types().behind(ty),
                Step::Field(_, ty) | Step::Elements { ty, .. } => ty,
                Step::Variant(_) => ty,
                Step::Index(_) | Step::Element { .. } => self.types().element(ty),
            };
        }
        ty
    }

    /// The place of a reference, if this is all that is behind it. Borrowing that is like a copy of the reference.
    fn reborrowed(&mut self, place: Place) -> Option<Place> {
        if self.body().path(place).last() != Some(&Step::Deref) {
            return None;
        }
        let reference = before_last(place);
        let ty = self.type_of(reference);
        matches!(self.types().of(ty).pointer, Some(Pointer::Shared | Pointer::Unique)).then_some(reference)
    }

    fn value_has(&mut self, value: Value, ty: Ty, flaw: Flaw) -> bool {
        match value {
            Value::ThreadLocal => self.types().can_have(ty, flaw),
            Value::Discriminant(place) => self.place_has(place, flaw),
            Value::Use(operand) | Value::Repeat { operand, .. } | Value::Cast(_, operand, _) => {
                self.operand_has(operand, flaw)
            }
            Value::Ref(_, place) | Value::Raw(_, place) | Value::Length(place) => {
                let place = self.reborrowed(place).unwrap_or(place);
                self.place_has(place, flaw)
            }
            Value::Aggregate { .. } if self.types().hides(ty, flaw) => self.types().can_have(ty, flaw),
            Value::Compute(operands) | Value::Aggregate { operands, .. } | Value::Closure { operands, .. } => {
                self.body().operands(operands).iter().any(|&operand| self.operand_has(operand, flaw))
            }
        }
    }

    fn place_has(&mut self, mut place: Place, flaw: Flaw) -> bool {
        while let Some(&step) = self.body().path(place).last() {
            if let Step::Index(local) = step
                && self.local_has(local, flaw)
            {
                return true;
            }
            let ty = self.type_of(place);
            if !self.types().can_have(ty, flaw) {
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
            Operand::Constant(constant, _) => self.types().constant_has(constant, flaw),
            Operand::Promoted(_) => unreachable!("nothing is promoted yet"),
        }
    }
}

/// Memory for [`Room::result_has`], used by one constant after the other.
#[derive(Default)]
pub struct Room {
    /// What is known at the start of each block, laid out like [`Room::now`].
    starts: Vec<u64>,
    /// A bit for each variable that may have the flaw, then one for each that can get it through a pointer.
    now: Vec<u64>,
    is_seen: Vec<bool>,
    /// Blocks to look at, some of them again.
    waiting: Vec<u32>,
}

impl Room {
    /// Whether the value of a constant may have the flaw. This is about its body as it was built, before constants move
    /// out of it.
    pub fn result_has(&mut self, built: &Built, flaw: Flaw, types: &mut impl Constants) -> bool {
        let body = &built.body;
        let ty = body.locals[0].ty;
        // An `impl Trait` does not tell. rustc looks at the body then, even if the type is a reference to one.
        if !types.is_hidden(ty) && !types.can_have(ty, flaw) {
            return false;
        }
        let returns = |block: &usize| matches!(body.actions[body.terminator(*block) as usize], Action::Return);
        // One that never has a result could have any.
        let Some(end) = (0..body.blocks.len()).find(returns) else { return types.can_have(ty, flaw) };
        let words = body.locals.len().div_ceil(64);
        let of = |block: u32| block as usize * 2 * words..(block as usize + 1) * 2 * words;
        self.starts.clear();
        self.starts.resize(body.blocks.len() * 2 * words, 0);
        for local in 1..=body.arguments as usize {
            if types.can_have(body.locals[local].ty, flaw) {
                self.starts[local / 64] |= 1 << (local % 64);
            }
        }
        self.is_seen.clear();
        self.is_seen.resize(body.blocks.len(), false);
        self.is_seen[0] = true;
        self.waiting.push(0);
        while let Some(block) = self.waiting.pop() {
            self.now.clear();
            self.now.extend_from_slice(&self.starts[of(block)]);
            let (has, escaped) = self.now.split_at_mut(words);
            let mut flow = Flow { body, types, flaw, has, escaped };
            body.blocks[block as usize].points.clone().for_each(|at| flow.action(at));
            let Some((&first, others)) = body.successors(block as usize).split_first() else { continue };
            others.iter().for_each(|&next| self.arrive(next, of(next)));
            // A call has a result only where it goes on, and all that is known about it is its type.
            if let Action::Call { destination, returns: true, .. } =
                body.actions[body.terminator(block as usize) as usize]
            {
                let (has, escaped) = self.now.split_at_mut(words);
                let mut flow = Flow { body, types, flaw, has, escaped };
                let ty = flow.type_of(destination);
                let has_it = flow.types.can_have(ty, flaw);
                flow.assign(destination, has_it);
            }
            self.arrive(first, of(first));
        }
        self.now.clear();
        self.now.extend_from_slice(&self.starts[of(end as u32)]);
        let (has, escaped) = self.now.split_at_mut(words);
        let mut flow = Flow { body, types, flaw, has, escaped };
        body.blocks[end].points.clone().for_each(|at| flow.action(at));
        flow.local_has(Local(0), flaw)
    }

    /// What is known now is so at the start of a block too.
    fn arrive(&mut self, block: u32, start: std::ops::Range<usize>) {
        let mut is_new = !std::mem::replace(&mut self.is_seen[block as usize], true);
        for (known, &now) in self.starts[start].iter_mut().zip(&self.now) {
            is_new |= now & !*known != 0;
            *known |= now;
        }
        if is_new {
            self.waiting.push(block);
        }
    }
}

/// Follows what variables have in them.
struct Flow<'a, 'b, T> {
    body: &'a Body,
    types: &'b mut T,
    flaw: Flaw,
    has: &'b mut [u64],
    /// Somebody could change the variable through a pointer.
    escaped: &'b mut [u64],
}

impl<'a, T: Constants> Insight<'a> for Flow<'a, '_, T> {
    type Types = T;

    fn body(&self) -> &'a Body {
        self.body
    }

    fn types(&mut self) -> &mut T {
        self.types
    }

    fn local_has(&mut self, local: Local, _: Flaw) -> bool {
        self.has[local.0 as usize / 64] & 1 << (local.0 % 64) != 0
    }
}

impl<T: Constants> Flow<'_, '_, T> {
    fn action(&mut self, at: Point) {
        match self.body.actions[at as usize] {
            Action::Assign(to, value) => {
                let ty = self.type_of(to);
                let has = self.value_has(value, ty, self.flaw);
                self.assign(to, has);
                self.value(value);
            }
            Action::StorageDead(local) => {
                let (word, bit) = (local.0 as usize / 64, 1 << (local.0 % 64));
                self.has[word] &= !bit;
                self.escaped[word] &= !bit;
            }
            Action::Consume(operand) | Action::Switch(operand) => self.operand(operand),
            Action::Call { callee, arguments, .. } => {
                self.operand(callee);
                self.operands(arguments);
            }
            Action::Assert(operands) => self.operands(operands),
            // Constants have no `Drop` of their own to run.
            Action::Drop { .. } => {}
            Action::Look(_) | Action::Mention(_) | Action::Ascribe(_) | Action::StorageLive(_) => {}
            Action::Nothing | Action::Return | Action::Resume | Action::Dropped => {}
            Action::Yield { value, given } => {
                self.operand(value);
                self.assign(given, true);
            }
        }
    }

    /// A variable that gets another value keeps the flaw. That is so for its fields, and rustc does the same for all of it.
    fn assign(&mut self, to: Place, mut has: bool) {
        let path = self.body.path(to);
        if path.contains(&Step::Deref) {
            return;
        }
        for len in 0..to.len {
            let ty = self.type_of(Place { len, ..to });
            has |= self.types.is_union(ty) && self.types.can_have(ty, self.flaw);
        }
        if has {
            self.has[to.local.0 as usize / 64] |= 1 << (to.local.0 % 64);
        }
    }

    /// A variable that is moved out of needs no drop any more.
    fn operand(&mut self, operand: Operand) {
        if let (Flaw::Drop, Operand::Move(Place { local, len: 0, .. })) = (self.flaw, operand) {
            let word = local.0 as usize / 64;
            self.has[word] &= !(1 << (local.0 % 64)) | self.escaped[word];
        }
    }

    fn operands(&mut self, operands: Operands) {
        self.body.operands(operands).iter().for_each(|&operand| self.operand(operand));
    }

    /// What evaluating it does to the variables in it.
    fn value(&mut self, value: Value) {
        match value {
            Value::Use(operand) | Value::Repeat { operand, .. } | Value::Cast(_, operand, _) => self.operand(operand),
            Value::Compute(operands) | Value::Aggregate { operands, .. } | Value::Closure { operands, .. } => {
                self.operands(operands);
            }
            Value::Ref(how, place) => self.borrow(place, how.is_unique()),
            Value::Raw(_, place) => self.borrow(place, true),
            Value::Length(_) | Value::Discriminant(_) | Value::ThreadLocal => {}
        }
    }

    /// Behind a pointer that allows it, the variable can get any value.
    fn borrow(&mut self, place: Place, allows_change: bool) {
        if self.body.path(place).contains(&Step::Deref) {
            return;
        }
        let ty = self.type_of(place);
        if (allows_change || self.types.can_have(ty, Flaw::Cell)) && self.types.can_have(ty, self.flaw) {
            let (word, bit) = (place.local.0 as usize / 64, 1 << (place.local.0 % 64));
            self.has[word] |= bit;
            self.escaped[word] |= bit;
        }
    }
}
