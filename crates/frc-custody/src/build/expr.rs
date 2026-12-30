//! From expressions to actions.
//!
//! The order in which things are evaluated, and which of them get a temporary, are decisions of `rustc`. This is ported from
//! Rust commit 6f5af70d544a37fcfaffeca6e18b7dd13ba9deaf (MIT or Apache-2.0):
//! `rustc_mir_build/src/builder/block.rs`, `rustc_mir_build/src/builder/misc.rs`,
//! `rustc_mir_build/src/builder/expr/into.rs`, `rustc_mir_build/src/builder/expr/as_place.rs`,
//! `rustc_mir_build/src/builder/expr/as_rvalue.rs`, `rustc_mir_build/src/builder/expr/as_operand.rs`,
//! `rustc_mir_build/src/builder/expr/as_temp.rs`, `rustc_mir_build/src/builder/expr/stmt.rs` and
//! `rustc_mir_build/src/builder/expr/category.rs`.

use crate::body::{Action, Borrow, Constant, Local, Operand, Place, Pointer, Step, Ty, Value, Variance};

use super::graph::{At, Exit, Fault, NONE, Reason};
use super::regions::Scope;
use super::tree::{
    BlockId, Borrowing, Callee, Capture, CaptureStep, Casting, ExprId, Kind, List, Node, Operator, Statement,
    StatementId, Tree, Var, View,
};
use super::{Builder, Name, Number, Types};

/// A place for a value, and its type.
pub(super) type Target = (Place, Ty);

/// A place that may still get more steps: the top of [`Builder::path`], from `first` on.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) struct Open {
    pub base: Base,
    pub first: usize,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Base {
    Local(Local),
    /// A variable of the function around this closure. Only with its steps can we tell what the closure captured.
    Captured(Var),
}

/// Whether an operand gets a variable of its own, even if it is a constant.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Needs {
    /// If it has to be dropped.
    Maybe,
    Nothing,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Category {
    Place,
    Constant,
    /// It is built right in the place for it.
    Into,
    /// It is one operation on operands.
    Value,
}

fn category(view: &View) -> Category {
    match view {
        View::Scope(_) => unreachable!("whoever asks has opened the scope"),
        View::Deref(_) | View::Ascribed(..) => Category::Place,
        View::NeverToAny(_) | View::Borrow(..) | View::RawBorrow(..) | View::CallDeref(..) | View::CallPlace(..) => {
            Category::Into
        }
        View::Address(_) => Category::Constant,
        View::Pointer(..) | View::ThreadLocal | View::Arguments(_) => Category::Value,
        View::Is(kind) => match kind {
            Kind::Variable(_) | Kind::Deref(_) | Kind::Field(..) | Kind::Index(..) => Category::Place,
            Kind::Constant(..) => Category::Constant,
            Kind::Tuple(_)
            | Kind::Array(_)
            | Kind::Closure { .. }
            | Kind::Unary(..)
            | Kind::Binary(..)
            | Kind::AddOffsets(..)
            | Kind::Repeat { .. }
            | Kind::Assign(..)
            | Kind::AssignOperator(..)
            | Kind::Cast(Casting::Plain(_) | Casting::Enum(..), ..) => Category::Value,
            Kind::Static(..)
            | Kind::ThreadLocal(_)
            | Kind::Overloaded { .. }
            | Kind::Call(..)
            | Kind::CallValue { .. }
            | Kind::Write { .. }
            | Kind::Struct { .. }
            | Kind::Logical { .. }
            | Kind::Cast(Casting::Coercion, ..)
            | Kind::Group(_)
            | Kind::Borrow(..)
            | Kind::RawBorrow(..)
            | Kind::Let(..)
            | Kind::If { .. }
            | Kind::Loop(_)
            | Kind::Match { .. }
            | Kind::Block(_)
            | Kind::Break(..)
            | Kind::Continue(_)
            | Kind::Return(_)
            | Kind::Yield(_) => Category::Into,
        },
    }
}

pub(super) fn borrow(kind: Borrowing) -> Borrow {
    match kind {
        Borrowing::Shared => Borrow::Shared,
        Borrowing::Unique => Borrow::Unique,
        Borrowing::TwoPhase => Borrow::TwoPhase,
        Borrowing::Captured => Borrow::Captured,
    }
}

pub(super) fn whole(local: Local) -> Place {
    Place { local, first: 0, len: 0 }
}

/// The place after the first steps.
pub(super) fn prefix(place: Place, len: u32) -> Place {
    if len == 0 { whole(place.local) } else { Place { len, ..place } }
}

fn copy(operand: Operand) -> Operand {
    if let Operand::Move(place) = operand { Operand::Copy(place) } else { operand }
}

impl<T: Types> Builder<'_, T> {
    /// Evaluates an expression into a place.
    pub(super) fn into(&mut self, at: &mut At, to: Target, node: Node) {
        let view = self.tree.view(node);
        match view {
            View::Scope(inner) => {
                let scope = Scope::expr(node.expr);
                self.scopes.push(scope);
                self.into(at, to, inner);
                self.scopes.pop(self.graph, scope, at);
            }
            View::NeverToAny(source) => {
                let scope = self.scopes.top();
                self.temp(at, scope, source, true);
                let is_call = matches!(
                    self.tree.view(source),
                    View::CallDeref(..) | View::CallPlace(..) | View::Is(Kind::Call(..) | Kind::CallValue { .. })
                );
                if !is_call {
                    self.graph.end(*at, Exit::Unreachable);
                    *at = self.graph.block();
                }
            }
            View::Borrow(kind, on) => self.borrow(at, to, kind, on),
            View::RawBorrow(is_mutable, on) => self.raw_borrow(at, to, is_mutable, on),
            View::CallDeref(callee, argument) => {
                let first = self.pending.len();
                let scope = self.scopes.top();
                let argument = self.operand(at, scope, argument, Needs::Maybe);
                self.pending.push(argument);
                self.call(at, to, Operand::Constant(callee, None), first);
            }
            View::CallPlace(callee, arguments) => {
                let first = self.arguments(at, arguments);
                self.call(at, to, Operand::Constant(callee, None), first);
            }
            View::Is(kind) => self.kind_into(at, to, node, kind),
            View::Deref(_)
            | View::Ascribed(..)
            | View::Address(_)
            | View::Pointer(..)
            | View::ThreadLocal
            | View::Arguments(_) => self.simple_into(at, to, node, &view),
        }
    }

    /// Places, constants and single operations.
    fn simple_into(&mut self, at: &mut At, to: Target, node: Node, view: &View) {
        if category(view) == Category::Place {
            let place = self.whole_place(at, node, true);
            let operand = self.consume(place, self.tree.type_at(node));
            self.graph.assign(*at, to.0, Value::Use(operand));
        } else {
            let scope = self.scopes.top();
            let (value, note) = self.value(at, scope, node);
            self.graph.push_noted(*at, Action::Assign(to.0, value), note);
        }
    }

    fn borrow(&mut self, at: &mut At, to: Target, kind: Borrowing, on: Node) {
        let place = self.whole_place(at, on, kind != Borrowing::Shared);
        self.graph.assign(*at, to.0, Value::Ref(borrow(kind), place));
    }

    fn raw_borrow(&mut self, at: &mut At, to: Target, is_mutable: bool, on: Node) {
        let place = self.whole_place(at, on, is_mutable);
        self.graph.assign(*at, to.0, Value::Raw(is_mutable, place));
    }

    fn kind_into(&mut self, at: &mut At, to: Target, node: Node, kind: Kind) {
        match kind {
            Kind::Block(block) => self.block(at, to, block),
            Kind::Match { value, arms, .. } => self.matches(at, to, value, arms),
            Kind::If { condition, then, otherwise, .. } => {
                let outer = self.scopes.top();
                let scope = Scope::then(then);
                self.scopes.push(scope);
                self.scopes.enter_choice(outer);
                self.condition(at, Node::of(condition), Some(outer), true);
                self.into(at, to, Node::of(then));
                let mut no = self.scopes.leave_choice(self.graph);
                self.scopes.pop(self.graph, scope, at);
                match otherwise {
                    Some(otherwise) => self.into(&mut no, to, Node::of(otherwise)),
                    None => self.assign_unit(no, to.0),
                }
                *at = self.join(*at, no);
            }
            Kind::Logical { is_and, left, right } => {
                let scope = self.scopes.top();
                self.scopes.enter_choice(scope);
                self.condition(at, Node::of(left), Some(scope), false);
                let no = self.scopes.leave_choice(self.graph);
                let (short, mut rest) = if is_and { (no, *at) } else { (*at, no) };
                let known = if is_and { self.common.no } else { self.common.yes };
                self.graph.assign(short, to.0, Value::Use(Operand::Constant(known, None)));
                self.into(&mut rest, to, Node::of(right));
                *at = self.join(rest, short);
            }
            Kind::Loop(body) => {
                let again = self.graph.block();
                self.graph.jump(*at, again);
                self.scopes.enter_target(to, true);
                let mut inside = self.graph.block();
                self.graph.end(again, Exit::FalseUnwind { real: inside, unwind: NONE });
                self.scopes.may_unwind(again);
                let unit = self.unit_place();
                self.block(&mut inside, unit, body);
                self.graph.jump(inside, again);
                *at = self.scopes.leave_target(self.graph, NONE, again);
            }
            Kind::Call(callee, arguments) => {
                let callee = match callee {
                    Callee::Named(constant, written) => self.constant(constant, written),
                    Callee::Value(callee) => {
                        let scope = self.scopes.top();
                        self.operand(at, scope, Node::of(callee), Needs::Maybe)
                    }
                };
                let first = self.arguments(at, arguments);
                self.call(at, to, callee, first);
            }
            Kind::CallValue { callee, on, .. } => {
                let first = self.pending.len();
                let scope = self.scopes.top();
                for argument in [Node::of(on), node.inside()] {
                    let operand = self.argument(at, scope, argument);
                    self.pending.push(operand);
                }
                self.call(at, to, Operand::Constant(callee, None), first);
            }
            Kind::Write { pointer, value, fields } => {
                let scope = self.scopes.top();
                let pointer = self.operand(at, scope, Node::of(pointer), Needs::Maybe);
                let (Operand::Copy(place) | Operand::Move(place)) = pointer else {
                    unreachable!("a pointer that a value moves to is in a variable")
                };
                let inside = match fields {
                    Some((outer, inner)) => self.graph.place(place.local, &[Step::Deref, outer, inner]),
                    None => self.graph.place(place.local, &[Step::Deref]),
                };
                self.into(at, (inside, self.tree.type_of(value)), Node::of(value));
                match fields {
                    Some(_) => self.graph.assign(*at, to.0, Value::Use(Operand::Move(place))),
                    None => self.assign_unit(*at, to.0),
                }
            }
            Kind::Group(on) | Kind::Cast(Casting::Coercion, on, _) => self.into(at, to, Node::of(on)),
            Kind::Borrow(kind, on) => self.borrow(at, to, kind, Node::of(on)),
            Kind::RawBorrow(is_mutable, on) => self.raw_borrow(at, to, is_mutable, Node::of(on)),
            Kind::Struct { .. } => self.structure(at, to, kind),
            Kind::Assign(..) | Kind::AssignOperator(..) => {
                self.statement(at, node, None);
                self.assign_unit(*at, to.0);
            }
            Kind::Break(..) | Kind::Continue(_) | Kind::Return(_) => self.statement(at, node, None),
            Kind::Yield(value) => {
                let scope = self.scopes.top();
                let value = self.operand(at, scope, Node::of(value), Needs::Nothing);
                let target = self.graph.block();
                self.graph.end(*at, Exit::Yield { value, given: to.0, target, dropped: NONE });
                self.scopes.may_be_dropped(*at);
                *at = target;
            }
            Kind::Let(..) => unreachable!("`let` stands only in conditions"),
            Kind::Static(..) | Kind::ThreadLocal(_) | Kind::Overloaded { .. } => {
                unreachable!("the view of it is something else")
            }
            Kind::Constant(..)
            | Kind::Variable(_)
            | Kind::Deref(_)
            | Kind::Field(..)
            | Kind::Index(..)
            | Kind::Tuple(_)
            | Kind::Array(_)
            | Kind::Closure { .. }
            | Kind::Unary(..)
            | Kind::Binary(..)
            | Kind::AddOffsets(..)
            | Kind::Repeat { .. }
            | Kind::Cast(..) => self.simple_into(at, to, node, &View::Is(kind)),
        }
    }

    /// Evaluates arguments. They are what [`Builder::pending`] holds from the returned number on.
    fn arguments(&mut self, at: &mut At, arguments: List) -> usize {
        let first = self.pending.len();
        let scope = self.scopes.top();
        for &argument in arguments.of(&self.tree.values) {
            let operand = self.argument(at, scope, Node::of(argument));
            self.pending.push(operand);
        }
        first
    }

    /// Without a size, a value cannot move to a variable. The call takes it from where it is.
    fn argument(&mut self, at: &mut At, ends: Scope, node: Node) -> Operand {
        if self.tree.has_unsized_arguments {
            let below = match self.tree.view(node) {
                View::Scope(inner) => {
                    let scope = Scope::expr(node.expr);
                    self.scopes.push(scope);
                    let operand = self.argument(at, ends, inner);
                    self.scopes.pop(self.graph, scope, at);
                    return operand;
                }
                View::Deref(on) => Some(on),
                View::Is(Kind::Deref(on)) => Some(Node::of(on)),
                _ => None,
            };
            if let Some(on) = below
                && !self.types.is_sized(self.tree.type_at(node))
            {
                let pointer = self.temp(at, ends, on, true);
                return Operand::Move(self.graph.place(pointer, &[Step::Deref]));
            }
        }
        self.operand(at, ends, node, Needs::Maybe)
    }

    pub(super) fn call(&mut self, at: &mut At, to: Target, callee: Operand, first: usize) {
        self.scopes.moved(&self.pending[first..]);
        let arguments = self.graph.operands(&self.pending[first..]);
        self.pending.truncate(first);
        let target = self.graph.block();
        self.graph.end(*at, Exit::Call { callee, arguments, destination: to, target, unwind: NONE });
        self.scopes.may_unwind(*at);
        *at = target;
    }

    fn structure(&mut self, at: &mut At, to: Target, kind: Kind) {
        let Kind::Struct { variant, fields, base, types, written, is_union, .. } = kind else { unreachable!() };
        let tree = self.tree;
        let scope = self.scopes.top();
        let first = self.pending_fields.len();
        for &(field, value) in fields.of(&tree.fields) {
            let operand = self.operand(at, scope, Node::of(value), Needs::Maybe);
            self.pending_fields.push((field, operand));
        }
        self.pending_fields[first..].sort_by_key(|&(field, _)| field);
        let first_operand;
        if let Some(base) = base {
            let place = self.place(at, Node::of(base), true, false);
            let mut next = first;
            first_operand = self.graph.operands.len() as u32;
            for (number, &ty) in (0..).zip(types.of(&tree.types)) {
                let operand = match self.pending_fields.get(next) {
                    Some(&(field, operand)) if field == number => {
                        next += 1;
                        operand
                    }
                    _ => {
                        self.path.push(Step::Field(number, ty));
                        let place = self.close(place);
                        self.path.pop();
                        self.consume(place, ty)
                    }
                };
                self.graph.operands.push(operand);
            }
            self.path.truncate(place.first);
        } else {
            first_operand = self.graph.operands.len() as u32;
            self.graph.operands.extend(self.pending_fields[first..].iter().map(|&(_, operand)| operand));
        }
        let field = is_union.then(|| self.pending_fields[first].0);
        self.pending_fields.truncate(first);
        let operands = (first_operand, self.graph.operands.len() as u32 - first_operand);
        let written = written.map(|ty| self.graph.write(ty));
        self.graph.assign(*at, to.0, Value::Aggregate { variant, field, operands, written });
    }

    pub(super) fn assign_unit(&mut self, at: At, to: Place) {
        self.graph.assign(at, to, Value::Use(Operand::Constant(self.common.unit_value, None)));
    }

    pub(super) fn join(&mut self, one: At, other: At) -> At {
        let both = self.graph.block();
        self.graph.jump(one, both);
        self.graph.jump(other, both);
        both
    }

    /// A place for the unit value that nobody reads.
    fn unit_place(&mut self) -> Target {
        let local = match self.unit {
            Some(local) => local,
            None => {
                let local = self.graph.local(self.common.unit, true);
                self.unit = Some(local);
                local
            }
        };
        (whole(local), self.common.unit)
    }

    pub(super) fn consume(&mut self, place: Place, ty: Ty) -> Operand {
        if self.types.is_copy(ty) { Operand::Copy(place) } else { Operand::Move(place) }
    }

    /// Evaluates an expression into a new variable that ends with a scope.
    pub(super) fn temp(&mut self, at: &mut At, ends: Scope, node: Node, is_mutable: bool) -> Local {
        let view = self.tree.view(node);
        if let View::Scope(inner) = view {
            let scope = Scope::expr(node.expr);
            self.scopes.push(scope);
            let local = self.temp(at, ends, inner, is_mutable);
            self.scopes.pop(self.graph, scope, at);
            return local;
        }
        let ty = self.tree.type_at(node);
        // A guard may be built several times. Its temporaries are the same variables each time.
        let is_shared = self.shared_temps == Some(ends);
        let known =
            is_shared.then(|| self.temps.iter().find(|&&(temp, _)| temp == node)).flatten().map(|&(_, local)| local);
        let local = known.unwrap_or_else(|| {
            let local = self.graph.local(ty, is_mutable);
            self.graph.locals[local.0 as usize].is_thread_local = matches!(view, View::ThreadLocal);
            if is_shared {
                self.temps.push((node, local));
            }
            local
        });
        let has_storage = match view {
            View::Is(Kind::Break(..) | Kind::Continue(_) | Kind::Return(_)) => false,
            View::Is(Kind::Block(block)) => {
                let block = &self.tree.blocks[block.index()];
                block.value.is_some() || block.is_target || ty != self.common.never
            }
            _ => true,
        };
        if has_storage {
            self.graph.push(*at, Action::StorageLive(local));
            self.scopes.end_storage(ends, local);
        }
        self.into(at, (whole(local), ty), node);
        self.end_value(ends, local, ty);
        local
    }

    /// Evaluates an expression for one operation. Temporaries end with a scope.
    pub(super) fn operand(&mut self, at: &mut At, ends: Scope, node: Node, needs: Needs) -> Operand {
        let constant = match self.tree.view(node) {
            View::Scope(inner) => {
                let scope = Scope::expr(node.expr);
                self.scopes.push(scope);
                let operand = self.operand(at, ends, inner, needs);
                self.scopes.pop(self.graph, scope, at);
                return operand;
            }
            View::Is(Kind::Constant(constant, written)) => Some((constant, written)),
            View::Address(constant) => Some((constant, None)),
            _ => None,
        };
        if let Some((constant, written)) = constant
            && (needs == Needs::Nothing || !self.types.needs_drop(self.tree.type_at(node)))
        {
            return self.constant(constant, written);
        }
        Operand::Move(whole(self.temp(at, ends, node, true)))
    }

    /// Finds the place that an expression names. If it names none, its value gets a new variable.
    pub(super) fn place(&mut self, at: &mut At, node: Node, is_mutable: bool, is_indexed: bool) -> Open {
        match self.tree.view(node) {
            View::Scope(inner) => {
                let scope = Scope::expr(node.expr);
                self.scopes.push(scope);
                let place = self.place(at, inner, is_mutable, is_indexed);
                self.scopes.pop(self.graph, scope, at);
                place
            }
            View::Deref(on) => {
                let place = self.place(at, on, is_mutable, is_indexed);
                self.path.push(Step::Deref);
                place
            }
            View::Is(Kind::Deref(on)) => {
                let place = self.place(at, Node::of(on), is_mutable, is_indexed);
                self.path.push(Step::Deref);
                place
            }
            View::Is(Kind::Field(on, field)) => {
                let place = self.place(at, Node::of(on), is_mutable, is_indexed);
                self.path.push(Step::Field(field, self.tree.type_at(node)));
                place
            }
            View::Is(Kind::Variable(var)) => self.variable(var),
            View::Is(Kind::Index(on, index)) => self.index(at, on, index, is_mutable, is_indexed),
            View::Ascribed(written, on) => {
                let ends = self.regions.exprs[node.expr.index()];
                let local = self.temp(at, ends, on, is_mutable);
                self.ascribe(*at, whole(local), written, Variance::Invariant);
                Open { base: Base::Local(local), first: self.path.len() }
            }
            _ => {
                let ends = self.regions.exprs[node.expr.index()];
                let local = self.temp(at, ends, node, is_mutable);
                Open { base: Base::Local(local), first: self.path.len() }
            }
        }
    }

    fn variable(&mut self, var: Var) -> Open {
        let first = self.path.len();
        let base = match self.names[var.index()] {
            None => Base::Captured(var),
            Some(Name { guard: Some(guard), is_in_guard: true, .. }) => {
                self.path.push(Step::Deref);
                Base::Local(guard)
            }
            Some(name) => Base::Local(name.local),
        };
        Open { base, first }
    }

    /// Like [`Builder::place`], when nothing is added to it.
    pub(super) fn whole_place(&mut self, at: &mut At, node: Node, is_mutable: bool) -> Place {
        let open = self.place(at, node, is_mutable, false);
        let place = self.close(open);
        self.path.truncate(open.first);
        place
    }

    /// The innermost open place as it is now.
    pub(super) fn close(&mut self, open: Open) -> Place {
        self.try_close(open).expect("a closure uses only what it captured")
    }

    /// Nothing if it is a place that this closure did not capture.
    pub(super) fn try_close(&mut self, open: Open) -> Option<Place> {
        let path = &self.path[open.first..];
        let var = match open.base {
            Base::Local(local) => return Some(self.graph.place(local, path)),
            Base::Captured(var) => var,
        };
        let tree = self.tree;
        let (number, used) = capture_of(tree, var, path)?;
        let capture = &tree.captured.of(&tree.captures)[number as usize];
        let steps = &mut self.graph.steps;
        let first = steps.len() as u32;
        if tree.is_captured_by_reference {
            steps.push(Step::Deref);
        }
        steps.push(Step::Field(number, capture.borrow.map_or(capture.ty, |(_, reference)| reference)));
        if capture.borrow.is_some() {
            steps.push(Step::Deref);
        }
        steps.extend_from_slice(&path[used..]);
        Some(Place { local: Local(1), first, len: steps.len() as u32 - first })
    }

    pub(super) fn type_of_place(&mut self, place: Place) -> Ty {
        let mut ty = self.graph.locals[place.local.0 as usize].ty;
        for number in place.first..place.first + place.len {
            ty = match self.graph.steps[number as usize] {
                Step::Deref => self.types.behind(ty),
                Step::Field(_, ty) | Step::Elements { ty, .. } => ty,
                Step::Variant(_) => ty,
                Step::Index(_) | Step::Element { .. } => self.types.element(ty),
            };
        }
        ty
    }

    /// A constant for which the program may have written types, as in `size_of::<&str>`.
    fn constant(&mut self, constant: Constant, written: Option<u32>) -> Operand {
        Operand::Constant(constant, written.map(|ty| self.graph.write(ty)))
    }

    pub(super) fn ascribe(&mut self, at: At, place: Place, written: u32, variance: Variance) {
        let written = self.graph.write(written);
        let number = self.graph.ascriptions.len() as u32;
        self.graph.ascriptions.push(crate::body::Ascription { place, variance, written, first: 0, len: 0 });
        self.graph.push(at, Action::Ascribe(number));
    }

    fn index(&mut self, at: &mut At, on: ExprId, index: ExprId, is_mutable: bool, is_indexed: bool) -> Open {
        let first_fake = self.fakes.len();
        let place = self.place(at, Node::of(on), is_mutable, true);
        let ends = self.regions.exprs[index.index()];
        let local = self.temp(at, ends, Node::of(index), false);
        let on = self.tree.type_of(on);

        // The bounds check.
        let closed = self.close(place);
        let length = self.length(*at, closed, on);
        let is_less = self.graph.local(self.common.bool, true);
        let index = Operand::Copy(whole(local));
        self.graph.compute(*at, whole(is_less), Operator::Less, &[index, copy(length)]);
        self.assert(at, &[Operand::Move(whole(is_less)), length, index], Fault::Bounds);

        // Nothing may change the slice between the check and its use.
        if !is_indexed {
            for n in first_fake..self.fakes.len() {
                let fake = self.fakes[n];
                self.graph.look(*at, whole(fake), Reason::Index);
            }
            self.fakes.truncate(first_fake);
        } else if self.types.length(on).is_none() {
            self.fake_borrows(*at, closed);
        }
        self.path.push(Step::Index(local));
        place
    }

    /// The length of an array or a slice.
    pub(super) fn length(&mut self, at: At, place: Place, ty: Ty) -> Operand {
        if let Some(length) = self.types.length(ty) {
            self.graph.look(at, place, Reason::Index);
            return Operand::Constant(length.constant, None);
        }
        let mut pointer = None;
        if let &[Step::Deref] = &self.graph.steps[place.first as usize..][..place.len as usize] {
            let base = self.graph.locals[place.local.0 as usize].ty;
            if matches!(self.types.of(base).pointer, Some(Pointer::Shared | Pointer::RawConst | Pointer::RawMut)) {
                pointer = Some(Operand::Copy(whole(place.local)));
            }
        }
        let pointer = pointer.unwrap_or_else(|| {
            let raw = self.types.pointer(ty);
            let raw = self.graph.local(raw, true);
            self.graph.assign(at, whole(raw), Value::Length(place));
            Operand::Move(whole(raw))
        });
        let length = self.graph.local(self.common.usize, true);
        self.graph.compute(at, whole(length), Operator::Metadata, &[pointer]);
        Operand::Move(whole(length))
    }

    /// Shallow borrows of all pointers on the way to a slice, for as long as its bounds check counts.
    fn fake_borrows(&mut self, at: At, slice: Place) {
        for len in (0..slice.len).rev() {
            let place = prefix(slice, len);
            let ty = self.type_of_place(place);
            match self.graph.steps[(slice.first + len) as usize] {
                Step::Deref => {
                    let reference = self.types.reference(ty);
                    let fake = self.graph.local(reference, true);
                    self.graph.assign(at, whole(fake), Value::Ref(Borrow::Fake { shallow: true }, place));
                    self.fakes.push(fake);
                }
                // The check of that index has seen to the rest.
                Step::Index(_) if self.types.length(ty).is_none() => break,
                _ => {}
            }
        }
    }

    pub(super) fn assert(&mut self, at: &mut At, operands: &[Operand], fault: Fault) {
        let operands = self.graph.operands(operands);
        let target = self.graph.block();
        self.graph.end(*at, Exit::Assert { operands, fault, target, unwind: NONE });
        self.scopes.may_unwind(*at);
        *at = target;
    }

    /// Evaluates an expression as one operation, and returns it with the number of its operator plus one.
    fn value(&mut self, at: &mut At, ends: Scope, node: Node) -> (Value, u32) {
        let view = self.tree.view(node);
        let ty = self.tree.type_at(node);
        let value = match view {
            View::Scope(inner) => {
                let scope = Scope::expr(node.expr);
                self.scopes.push(scope);
                let value = self.value(at, ends, inner);
                self.scopes.pop(self.graph, scope, at);
                return value;
            }
            View::ThreadLocal => Value::ThreadLocal,
            View::Pointer(kind, on) => Value::Cast(kind, self.operand(at, ends, on, Needs::Nothing), ty),
            View::Arguments(values) | View::Is(Kind::Tuple(values) | Kind::Array(values)) => {
                let first = self.pending.len();
                for &value in values.of(&self.tree.values) {
                    let operand = self.operand(at, ends, Node::of(value), Needs::Maybe);
                    self.pending.push(operand);
                }
                self.aggregate(first)
            }
            View::Address(constant) => Value::Use(Operand::Constant(constant, None)),
            View::Is(Kind::Constant(constant, written)) => Value::Use(self.constant(constant, written)),
            View::Is(Kind::Cast(Casting::Plain(kind), on, _)) => {
                Value::Cast(kind, self.operand(at, ends, Node::of(on), Needs::Nothing), ty)
            }
            View::Is(Kind::Cast(Casting::Enum(kind, discriminant), on, _)) => {
                let on = self.temp(at, ends, Node::of(on), false);
                let number = self.graph.local(discriminant, true);
                self.graph.assign(*at, whole(number), Value::Discriminant(whole(on)));
                Value::Cast(kind, Operand::Move(whole(number)), ty)
            }
            View::Is(Kind::Repeat { value, len: Some(0) }) => {
                self.evaluate_for_nothing(at, ends, value);
                self.aggregate(self.pending.len())
            }
            View::Is(Kind::Repeat { value, len }) => {
                let operand = self.operand(at, ends, Node::of(value), Needs::Nothing);
                Value::Repeat { operand, has_copies: len != Some(1) }
            }
            View::Is(Kind::Unary(operator, on)) => {
                let on = self.operand(at, ends, Node::of(on), Needs::Nothing);
                if operator == Operator::Negate
                    && self.tree.checks_overflow
                    && self.types.of(ty).number == Number::Signed
                {
                    let least = Operand::Constant(self.types.limits(ty).least, None);
                    let is_least = self.graph.local(self.common.bool, true);
                    self.graph.compute(*at, whole(is_least), Operator::Equal, &[copy(on), least]);
                    self.assert(at, &[Operand::Move(whole(is_least)), copy(on)], Fault::Negate);
                }
                let operands = self.graph.operands(&[on]);
                return (Value::Compute(operands), operator as u32 + 1);
            }
            View::Is(Kind::AddOffsets(left, right)) => {
                let right_ty = self.tree.type_of(right);
                let left = self.operand(at, ends, Node::bare(left), Needs::Maybe);
                let right = self.operand(at, ends, Node::bare(right), Needs::Nothing);
                return self.binary(at, Operator::Add, ty, right_ty, left, right);
            }
            View::Is(Kind::Binary(operator, left, right)) => {
                let left = self.operand(at, ends, Node::of(left), Needs::Maybe);
                let right_ty = self.tree.type_of(right);
                let right = self.operand(at, ends, Node::of(right), Needs::Nothing);
                return self.binary(at, operator, ty, right_ty, left, right);
            }
            View::Is(Kind::Closure { body, captures, looks }) => {
                for &look in looks.of(&self.tree.looks) {
                    let open = self.captured_place(look.var, look.steps);
                    if let Some(place) = self.try_close(open) {
                        let reason = if look.is_let { Reason::Let } else { Reason::Match };
                        self.graph.look(*at, place, reason);
                    }
                    self.path.truncate(open.first);
                }
                let first = self.pending.len();
                for capture in captures.of(&self.tree.captures) {
                    let operand = self.capture(*at, ends, capture);
                    self.pending.push(operand);
                }
                let operands = self.graph.operands(&self.pending[first..]);
                self.pending.truncate(first);
                Value::Closure { body, operands }
            }
            View::Is(Kind::Assign(..) | Kind::AssignOperator(..)) => {
                self.statement(at, node, None);
                Value::Use(Operand::Constant(self.common.unit_value, None))
            }
            _ => Value::Use(self.operand(at, ends, node, Needs::Nothing)),
        };
        (value, 0)
    }

    /// A tuple or an array of what [`Builder::pending`] holds from this number on.
    fn aggregate(&mut self, first: usize) -> Value {
        let operands = self.graph.operands(&self.pending[first..]);
        self.pending.truncate(first);
        Value::Aggregate { variant: 0, field: None, operands, written: None }
    }

    /// The element of an array with no elements.
    fn evaluate_for_nothing(&mut self, at: &mut At, ends: Scope, value: ExprId) {
        let mut node = Node::of(value);
        loop {
            node = match self.tree.view(node) {
                View::Scope(inner) | View::Ascribed(_, inner) => inner,
                View::Pointer(kind, inner) if kind == self.common.unsize => inner,
                View::Is(Kind::Group(on) | Kind::Cast(Casting::Coercion, on, _)) => Node::of(on),
                View::Is(Kind::Constant(..)) | View::Address(_) => return,
                _ => break,
            };
        }
        let operand = self.operand(at, ends, Node::of(value), Needs::Nothing);
        if let Operand::Move(place) = operand {
            let target = self.graph.block();
            self.graph.end(*at, Exit::Drop { place, is_replaced: false, target, unwind: NONE, dropped: NONE });
            self.scopes.may_unwind(*at);
            *at = target;
        }
        self.scopes.moved(&[operand]);
    }

    /// The place outside of a closure that it captures or looks at.
    fn captured_place(&mut self, var: Var, steps: List) -> Open {
        let open = self.variable(var);
        for &step in steps.of(&self.tree.capture_steps) {
            match step {
                CaptureStep::Deref => self.path.push(Step::Deref),
                CaptureStep::Field { variant, field, ty } => {
                    self.path.extend(variant.map(Step::Variant));
                    self.path.push(Step::Field(field, ty));
                }
            }
        }
        open
    }

    fn capture(&mut self, at: At, ends: Scope, capture: &Capture) -> Operand {
        let tree = self.tree;
        let open = self.captured_place(capture.var, capture.steps);
        let place = self.close(open);
        let Some((kind, reference)) = capture.borrow else {
            self.path.truncate(open.first);
            return self.consume(place, capture.ty);
        };
        let mut kind = borrow(kind);
        if kind == Borrow::Unique {
            let is_mutable = match open.base {
                Base::Local(local) => self.graph.locals[local.0 as usize].is_mutable,
                Base::Captured(var) => {
                    let known = capture_of(tree, var, &self.path[open.first..]);
                    let (number, _) = known.expect("a closure uses only what it captured");
                    tree.captured.of(&tree.captures)[number as usize].is_mutable
                }
            };
            if !is_mutable {
                kind = Borrow::Captured;
            }
        }
        self.path.truncate(open.first);
        let local = self.graph.local(reference, true);
        self.graph.push(at, Action::StorageLive(local));
        self.scopes.end_storage(ends, local);
        self.graph.assign(at, whole(local), Value::Ref(kind, place));
        Operand::Move(whole(local))
    }

    fn binary(
        &mut self,
        at: &mut At,
        operator: Operator,
        ty: Ty,
        right_ty: Ty,
        left: Operand,
        right: Operand,
    ) -> (Value, u32) {
        let number = self.types.of(ty).number;
        if number != Number::Other {
            let checks = self.tree.checks_overflow;
            match operator {
                Operator::Add | Operator::Sub | Operator::Mul if checks => {
                    let (flagged, fault) = match operator {
                        Operator::Add => (Operator::AddFlagged, Fault::Add),
                        Operator::Sub => (Operator::SubFlagged, Fault::Sub),
                        _ => (Operator::MulFlagged, Fault::Mul),
                    };
                    let both = self.types.flagged(ty);
                    let both = self.graph.local(both, true);
                    self.graph.compute(*at, whole(both), flagged, &[copy(left), copy(right)]);
                    let is_wrong = self.graph.place(both, &[Step::Field(1, self.common.bool)]);
                    let result = self.graph.place(both, &[Step::Field(0, ty)]);
                    self.assert(at, &[Operand::Move(is_wrong), left, right], fault);
                    return (Value::Use(Operand::Move(result)), 0);
                }
                Operator::Shl | Operator::Shr if checks => {
                    let shift = self.types.shift(ty, right_ty);
                    let mut amount = copy(right);
                    if let Some(unsigned) = shift.unsigned {
                        let local = self.graph.local(unsigned, true);
                        let cast = Value::Cast(self.common.int_to_int, amount, unsigned);
                        self.graph.assign(*at, whole(local), cast);
                        amount = Operand::Move(whole(local));
                    }
                    let is_fine = self.graph.local(self.common.bool, true);
                    let bits = Operand::Constant(shift.bits, None);
                    self.graph.compute(*at, whole(is_fine), Operator::Less, &[amount, bits]);
                    let fault = if operator == Operator::Shl { Fault::Shl } else { Fault::Shr };
                    self.assert(at, &[Operand::Move(whole(is_fine)), copy(left), copy(right)], fault);
                }
                Operator::Div | Operator::Rem => {
                    let limits = self.types.limits(ty);
                    let (by_zero, fault) = match operator {
                        Operator::Div => (Fault::DivideByZero, Fault::Div),
                        _ => (Fault::RemainderByZero, Fault::Rem),
                    };
                    let is_zero = self.is_equal(*at, right, limits.zero);
                    self.assert(at, &[Operand::Move(is_zero), copy(left)], by_zero);
                    if number == Number::Signed {
                        let is_minus_one = self.is_equal(*at, right, limits.minus_one);
                        let is_least = self.is_equal(*at, left, limits.least);
                        let is_wrong = whole(self.graph.local(self.common.bool, true));
                        let both = [Operand::Move(is_minus_one), Operand::Move(is_least)];
                        self.graph.compute(*at, is_wrong, Operator::BitAnd, &both);
                        self.assert(at, &[Operand::Move(is_wrong), copy(left), copy(right)], fault);
                    }
                }
                _ => {}
            }
        }
        let operands = self.graph.operands(&[left, right]);
        (Value::Compute(operands), operator as u32 + 1)
    }

    fn is_equal(&mut self, at: At, value: Operand, constant: crate::body::Constant) -> Place {
        let result = whole(self.graph.local(self.common.bool, true));
        self.graph.compute(at, result, Operator::Equal, &[copy(value), Operand::Constant(constant, None)]);
        result
    }

    /// Evaluates an expression for what it does. `scope` is that of the statement, if it is one.
    pub(super) fn statement(&mut self, at: &mut At, node: Node, scope: Option<Scope>) {
        let tree = self.tree;
        match tree.view(node) {
            View::Scope(inner) => {
                let own = Scope::expr(node.expr);
                self.scopes.push(own);
                self.statement(at, inner, scope);
                self.scopes.pop(self.graph, own, at);
            }
            View::Is(Kind::Assign(left, right)) => {
                let ty = tree.type_of(left);
                let ends = self.scopes.top();
                let (value, note) = self.value(at, ends, Node::of(right));
                let place = self.whole_place(at, Node::of(left), true);
                if self.types.needs_drop(ty) {
                    let (target, unwind) = (self.graph.block(), self.graph.block());
                    self.graph.push_noted(target, Action::Assign(place, value), note);
                    self.graph.push_noted(unwind, Action::Assign(place, value), note);
                    self.graph.end(*at, Exit::Drop { place, is_replaced: true, target, unwind, dropped: NONE });
                    self.scopes.may_unwind(*at);
                    *at = target;
                } else {
                    self.graph.push_noted(*at, Action::Assign(place, value), note);
                }
            }
            View::Is(Kind::AssignOperator(operator, left, right)) => {
                let ends = self.scopes.top();
                let (ty, right_ty) = (tree.type_of(left), tree.type_of(right));
                let right = self.operand(at, ends, Node::of(right), Needs::Maybe);
                let place = self.whole_place(at, Node::of(left), true);
                let (value, note) = self.binary(at, operator, ty, right_ty, Operand::Copy(place), right);
                self.graph.push_noted(*at, Action::Assign(place, value), note);
            }
            View::Is(Kind::Continue(target)) => {
                let (number, _) = self.scopes.target(self.target_scope(target));
                self.leave(at, number, None, None, true);
            }
            View::Is(Kind::Break(target, value)) => {
                let (number, to) = self.scopes.target(self.target_scope(target));
                self.leave(at, number, Some(to), value, false);
            }
            View::Is(Kind::Return(value)) => {
                let (number, to) = self.scopes.function();
                self.leave(at, number, Some(to), value, false);
            }
            _ => {
                let scope = scope.expect("only a statement has a value that nobody wants");
                self.temp(at, scope, node, false);
            }
        }
    }

    fn target_scope(&self, target: ExprId) -> Scope {
        match self.tree.expr(target).kind {
            Kind::Block(block) => Scope::block(block),
            _ => Scope::expr(target),
        }
    }

    fn leave(&mut self, at: &mut At, number: usize, to: Option<Target>, value: Option<ExprId>, is_again: bool) {
        match (to, value) {
            (Some(to), Some(value)) => self.into(at, to, Node::of(value)),
            (Some((place, _)), None) => self.assign_unit(*at, place),
            (None, _) => {}
        }
        self.scopes.leave_early(self.graph, *at, number, is_again);
        *at = self.graph.block();
    }

    fn block(&mut self, at: &mut At, to: Target, id: BlockId) {
        let is_target = self.tree.blocks[id.index()].is_target;
        let scope = Scope::block(id);
        self.scopes.push(scope);
        if is_target {
            self.scopes.enter_target(to, false);
            self.statements(at, to, id);
            *at = self.scopes.leave_target(self.graph, *at, NONE);
        } else {
            self.statements(at, to, id);
        }
        self.scopes.pop(self.graph, scope, at);
    }

    fn statements(&mut self, at: &mut At, to: Target, id: BlockId) {
        let tree = self.tree;
        let block = tree.blocks[id.index()];
        let mut last = Scope::block(id);
        let numbers = block.statements.numbers().map(StatementId);
        for (number, statement) in numbers.clone().zip(block.statements.of(&tree.statements)) {
            let scope = Scope::statement(number);
            match *statement {
                Statement::Expr(value) => {
                    self.scopes.push(scope);
                    self.statement(at, Node::of(value), Some(scope));
                    self.scopes.pop(self.graph, scope, at);
                }
                Statement::Let { pat, value, otherwise, .. } => {
                    let variables = self.regions.lets[number.index()];
                    let mut failure = NONE;
                    if let Some(otherwise) = otherwise {
                        let nothing = self.graph.local(self.common.never, true);
                        failure = self.graph.block();
                        let mut end = failure;
                        self.block(&mut end, (whole(nothing), self.common.never), otherwise);
                        self.graph.end(end, Exit::Unreachable);
                    }
                    self.scopes.push(Scope::rest(number));
                    self.declare(pat, variables, false);
                    if let Some(value) = value {
                        self.scopes.push(scope);
                        if otherwise.is_some() {
                            self.scopes.enter_choice(last);
                            self.fallible_let(at, pat, Node::of(value), None);
                            let no = self.scopes.leave_choice(self.graph);
                            self.scopes.pop(self.graph, scope, at);
                            self.graph.jump(no, failure);
                        } else {
                            self.store_in_pattern(at, pat, Node::of(value));
                            self.scopes.pop(self.graph, scope, at);
                        }
                    } else {
                        self.declare_without_value(*at, pat);
                    }
                    last = Scope::rest(number);
                }
            }
        }
        if let Some(value) = block.value {
            self.into(at, to, Node::of(value));
        } else if to.1 == self.common.unit || self.types.of(to.1).is_opaque {
            self.assign_unit(*at, to.0);
        }
        for number in numbers.rev() {
            if matches!(tree.statements[number.index()], Statement::Let { .. }) {
                self.scopes.pop(self.graph, Scope::rest(number), at);
            }
        }
    }
}

/// Finds what this closure captured that leads to a place in a variable: its number, and how many of the steps it covers.
fn capture_of(tree: &Tree, var: Var, path: &[Step]) -> Option<(u32, usize)> {
    let covers = |capture: &Capture| {
        let mut path = path.iter().copied().enumerate();
        let mut used = 0;
        for step in capture.steps.of(&tree.capture_steps) {
            let mut next = path.next()?;
            let is_same = match *step {
                CaptureStep::Deref => next.1 == Step::Deref,
                CaptureStep::Field { variant, field, .. } => {
                    let is_there = variant.is_none_or(|variant| next.1 == Step::Variant(variant));
                    if variant.is_some() {
                        next = path.next()?;
                    }
                    is_there && matches!(next.1, Step::Field(other, _) if field == other)
                }
            };
            if !is_same {
                return None;
            }
            used = next.0 + 1;
        }
        Some(used)
    };
    let mut captures = (0..).zip(tree.captured.of(&tree.captures)).filter(|(_, capture)| capture.var == var);
    captures.find_map(|(number, capture)| Some((number, covers(capture)?)))
}
