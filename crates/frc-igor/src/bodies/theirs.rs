//! A body that rustc has built, in the form in which Custody builds one.

use frc_custody::body::{self, Action, Ascription, Block, Body, Borrow, Local, Operand, Place, Step, Value, Variable};
use frc_custody::build::graph::{Built, Fault, Reason};
use frc_custody::build::tree::Operator;
use rustc_index::{IndexSlice, IndexVec};
use rustc_middle::mir::{self, PlaceTy, Rvalue, StatementKind, TerminatorKind, UnwindAction};
use rustc_middle::ty::{self, TyCtxt};

use super::convert::{Result, operator, variance};
use super::table::{self, Table};

struct Reader<'a, 'tcx> {
    tcx: TyCtxt<'tcx>,
    mir: &'a mir::Body<'tcx>,
    /// The types that the program wrote. A constant that has moved out of a body still refers to those of the body.
    written: &'a ty::CanonicalUserTypeAnnotations<'tcx>,
    table: &'a mut Table<'tcx>,
    /// The numbers of rustc's blocks here, see [`Reader::behind_notes`].
    numbers: IndexVec<mir::BasicBlock, u32>,
    /// Where each action is.
    places: Vec<mir::Location>,
    out: &'a mut Built,
}

/// What it says is laid out as in [`Built`], notes and all. The result says where each action is in rustc's body.
pub fn read<'tcx>(
    tcx: TyCtxt<'tcx>,
    mir: &mir::Body<'tcx>,
    table: &mut Table<'tcx>,
    out: &mut Built,
) -> Result<Vec<mir::Location>> {
    *out = Built::default();
    let written = &mir.user_type_annotations;
    out.written.extend(written.iter().map(|one| table.written(&one.user_ty, one.inferred_ty)));
    Reader { tcx, mir, written, table, numbers: IndexVec::new(), places: Vec::new(), out }.body()
}

/// The same after constants have been moved out of the body. The second part are their own bodies.
pub fn read_promoted<'tcx>(
    tcx: TyCtxt<'tcx>,
    (mir, promoted): (&mir::Body<'tcx>, &IndexSlice<mir::Promoted, mir::Body<'tcx>>),
    table: &mut Table<'tcx>,
    out: &mut Built,
) -> Result<Vec<mir::Location>> {
    let places = read(tcx, mir, table, out)?;
    let written = &mir.user_type_annotations;
    for mir in promoted {
        let mut one = Built::default();
        Reader { tcx, mir, written, table, numbers: IndexVec::new(), places: Vec::new(), out: &mut one }.body()?;
        out.promoted.push(one);
    }
    Ok(places)
}

fn left_out<T>(why: &str) -> Result<T> {
    Err(why.to_owned())
}

fn local(local: mir::Local) -> Local {
    Local(local.as_u32())
}

impl<'tcx> Reader<'_, 'tcx> {
    fn body(mut self) -> Result<Vec<mir::Location>> {
        let mir = self.mir;
        self.out.body.arguments = mir.arg_count as u32;
        for declaration in &mir.local_decls {
            let variable = Variable {
                ty: self.table.number(declaration.ty),
                is_mutable: declaration.mutability.is_mut(),
                is_thread_local: declaration.is_ref_to_thread_local(),
            };
            self.out.body.locals.push(variable);
        }
        for (local, declaration) in mir.local_decls.iter_enumerated() {
            for written in declaration.user_ty.iter().flat_map(|all| all.projections()) {
                let mut place = mir::Place::from(local);
                if !declaration.is_nonref_binding() {
                    place = place.project_deeper(&[mir::ProjectionElem::Deref], self.tcx);
                }
                self.ascribe(place, written, ty::Invariant)?;
            }
        }
        self.out.body.declared = self.out.body.ascriptions.len() as u32;
        let mut count = 0;
        for block in mir.basic_blocks.indices() {
            self.numbers.push(count);
            count += u32::from(self.behind_notes(block).is_none());
        }
        for (block, data) in mir.basic_blocks.iter_enumerated() {
            if self.behind_notes(block).is_some() {
                continue;
            }
            let first = self.out.body.actions.len() as u32;
            let first_successor = self.out.body.successors.len() as u32;
            for (statement_index, statement) in data.statements.iter().enumerate() {
                if let Some(action) = self.statement(&statement.kind)? {
                    self.push(action, mir::Location { block, statement_index });
                }
            }
            let action = self.terminator(&data.terminator.kind)?;
            self.push(action, mir.terminator_loc(block));
            let body = &mut self.out.body;
            body.blocks.push(Block {
                points: first..body.actions.len() as u32,
                successors: first_successor..body.successors.len() as u32,
            });
        }
        Ok(self.places)
    }

    fn push(&mut self, (action, note): (Action, u32), place: mir::Location) {
        self.out.body.actions.push(action);
        self.out.notes.push(note);
        self.places.push(place);
    }

    fn ascribe(
        &mut self,
        place: mir::Place<'tcx>,
        written: &mir::UserTypeProjection<'tcx>,
        how: ty::Variance,
    ) -> Result<u32> {
        let number = written.base.as_u32();
        let place = self.place(place)?;
        let mut ty = PlaceTy::from_ty(self.written[written.base].inferred_ty);
        let mut steps = Vec::with_capacity(written.projs.len());
        for step in &written.projs {
            let of = ty;
            ty = match *step {
                mir::ProjectionElem::Field(field, ()) => {
                    let ty = PlaceTy::field_ty(self.tcx, of.ty, of.variant_index, field);
                    PlaceTy::from_ty(self.table.normal(ty))
                }
                ref other => of.projection_ty_core(self.tcx, other, |ty, _, _, ()| ty, |()| of.ty),
            };
            steps.push(match *step {
                mir::ProjectionElem::Field(field, ()) => Step::Field(field.as_u32(), self.table.number(ty.ty)),
                // Some element: for a type, it does not matter which.
                mir::ProjectionElem::Index(()) => Step::Element { offset: 0, least: 0, from_end: false },
                ref other => self.step(other, ty)?,
            });
        }
        let body: &mut Body = &mut self.out.body;
        let first = body.steps.len() as u32;
        let len = steps.len() as u32;
        body.steps.extend(steps);
        body.ascriptions.push(Ascription { place, variance: variance(how), written: number, first, len });
        Ok(body.ascriptions.len() as u32 - 1)
    }

    /// A step that is no field and no index, and the type behind it.
    fn step<V, T>(&mut self, step: &mir::ProjectionElem<'tcx, V, T>, ty: PlaceTy<'tcx>) -> Result<Step> {
        Ok(match *step {
            mir::ProjectionElem::Deref => Step::Deref,
            mir::ProjectionElem::Downcast(_, variant) => Step::Variant(variant.as_u32()),
            mir::ProjectionElem::ConstantIndex { offset, min_length, from_end } => {
                Step::Element { offset, least: min_length, from_end }
            }
            mir::ProjectionElem::Subslice { from, to, from_end } => {
                Step::Elements { from, to, from_end, ty: self.table.number(ty.ty) }
            }
            mir::ProjectionElem::OpaqueCast(_) => return left_out("a place behind an opaque type"),
            mir::ProjectionElem::UnwrapUnsafeBinder(_) => return left_out("an unsafe binder"),
            mir::ProjectionElem::PhantomDeref => return left_out("a reborrow through a trait"),
            mir::ProjectionElem::Wrap(_) => return left_out("a place of later forms"),
            mir::ProjectionElem::View(_) => return left_out("a view"),
            mir::ProjectionElem::Field(..) | mir::ProjectionElem::Index(_) => unreachable!("handled before"),
        })
    }

    fn place(&mut self, place: mir::Place<'tcx>) -> Result<Place> {
        let mut ty = PlaceTy::from_ty(self.mir.local_decls[place.local].ty);
        let first = self.out.body.steps.len() as u32;
        for step in place.projection {
            ty = ty.projection_ty(self.tcx, step);
            let step = match step {
                mir::ProjectionElem::Field(field, wanted) => Step::Field(field.as_u32(), self.table.number(wanted)),
                mir::ProjectionElem::Index(index) => Step::Index(local(index)),
                ref other => self.step(other, ty)?,
            };
            self.out.body.steps.push(step);
        }
        Ok(Place { local: local(place.local), first, len: self.out.body.steps.len() as u32 - first })
    }

    fn operand(&mut self, operand: &mir::Operand<'tcx>) -> Result<Operand> {
        Ok(match operand {
            mir::Operand::Copy(place) => Operand::Copy(self.place(*place)?),
            mir::Operand::Move(place) => Operand::Move(self.place(*place)?),
            mir::Operand::Constant(constant) => {
                if let mir::Const::Unevaluated(mir::UnevaluatedConst { promoted: Some(n), .. }, _) = constant.const_ {
                    return Ok(Operand::Promoted(n.as_u32()));
                }
                Operand::Constant(self.table.constant(constant.const_), constant.user_ty.map(|n| n.as_u32()))
            }
            mir::Operand::RuntimeChecks(_) => return left_out("a check that only the standard library asks for"),
        })
    }

    fn operands<'o>(&mut self, operands: impl IntoIterator<Item = &'o mir::Operand<'tcx>>) -> Result<body::Operands>
    where
        'tcx: 'o,
    {
        let first = self.out.body.operands.len() as u32;
        for operand in operands {
            let operand = self.operand(operand)?;
            self.out.body.operands.push(operand);
        }
        Ok((first, self.out.body.operands.len() as u32 - first))
    }

    fn statement(&mut self, statement: &StatementKind<'tcx>) -> Result<Option<(Action, u32)>> {
        Ok(Some(match statement {
            StatementKind::Assign(assignment) => {
                let (to, value) = &**assignment;
                let to = self.place(*to)?;
                let (value, note) = self.value(value)?;
                (Action::Assign(to, value), note)
            }
            StatementKind::FakeRead(read) => {
                let reason = match read.0 {
                    mir::FakeReadCause::ForMatchedPlace(_) => Reason::Match,
                    mir::FakeReadCause::ForLet(_) => Reason::Let,
                    mir::FakeReadCause::ForMatchGuard => Reason::Guard,
                    mir::FakeReadCause::ForGuardBinding => Reason::GuardBinding,
                    mir::FakeReadCause::ForIndex => Reason::Index,
                };
                (Action::Look(self.place(read.1)?), reason as u32 + 1)
            }
            StatementKind::PlaceMention(place) => (Action::Mention(self.place(**place)?), 0),
            StatementKind::StorageLive(of) => (Action::StorageLive(local(*of)), 0),
            StatementKind::StorageDead(of) => (Action::StorageDead(local(*of)), 0),
            StatementKind::AscribeUserType(ascription, how) => {
                let (place, written) = &**ascription;
                (Action::Ascribe(self.ascribe(*place, written, *how)?), 0)
            }
            StatementKind::Intrinsic(intrinsic) => match &**intrinsic {
                mir::NonDivergingIntrinsic::Assume(operand) => (Action::Consume(self.operand(operand)?), 0),
                mir::NonDivergingIntrinsic::CopyNonOverlapping(_) => return left_out("a copy of memory"),
            },
            StatementKind::Coverage(_)
            | StatementKind::ConstEvalCounter
            | StatementKind::Nop
            | StatementKind::BackwardIncompatibleDropHint { .. } => return Ok(None),
            StatementKind::SetDiscriminant { .. } | StatementKind::StorageAlloc(_) => {
                return left_out("a statement of later forms");
            }
        }))
    }

    fn value(&mut self, value: &Rvalue<'tcx>) -> Result<(Value, u32)> {
        let noted = |operator: Operator| operator as u32 + 1;
        Ok(match value {
            Rvalue::Use(operand, _) => (Value::Use(self.operand(operand)?), 0),
            Rvalue::Repeat(operand, len) => {
                let has_copies = len.try_to_target_usize(self.tcx).is_none_or(|len| len > 1);
                (Value::Repeat { operand: self.operand(operand)?, has_copies }, 0)
            }
            Rvalue::Ref(_, kind, place) => {
                let borrow = match kind {
                    mir::BorrowKind::Shared => Borrow::Shared,
                    mir::BorrowKind::Fake(kind) => Borrow::Fake { shallow: *kind == mir::FakeBorrowKind::Shallow },
                    mir::BorrowKind::Mut { kind: mir::MutBorrowKind::Default } => Borrow::Unique,
                    mir::BorrowKind::Mut { kind: mir::MutBorrowKind::TwoPhaseBorrow } => Borrow::TwoPhase,
                    mir::BorrowKind::Mut { kind: mir::MutBorrowKind::ClosureCapture } => Borrow::Captured,
                };
                (Value::Ref(borrow, self.place(*place)?), 0)
            }
            Rvalue::RawPtr(kind, place) => {
                let place = self.place(*place)?;
                let value = match kind {
                    mir::RawPtrKind::Mut => Value::Raw(true, place),
                    mir::RawPtrKind::Const => Value::Raw(false, place),
                    mir::RawPtrKind::FakeForPtrMetadata => Value::Length(place),
                };
                (value, 0)
            }
            Rvalue::ThreadLocalRef(_) => (Value::ThreadLocal, 0),
            Rvalue::Cast(kind, operand, ty) => {
                (Value::Cast(table::cast(*kind), self.operand(operand)?, self.table.number(*ty)), 0)
            }
            Rvalue::BinaryOp(kind, operands) => {
                (Value::Compute(self.operands([&operands.0, &operands.1])?), noted(operator(*kind)?))
            }
            Rvalue::UnaryOp(kind, operand) => {
                let operator = match kind {
                    mir::UnOp::Not => Operator::Not,
                    mir::UnOp::Neg => Operator::Negate,
                    mir::UnOp::PtrMetadata => Operator::Metadata,
                };
                (Value::Compute(self.operands([operand])?), noted(operator))
            }
            Rvalue::Discriminant(place) => (Value::Discriminant(self.place(*place)?), 0),
            Rvalue::Aggregate(kind, operands) => {
                let operands = self.operands(operands)?;
                let value = match **kind {
                    mir::AggregateKind::Array(_) | mir::AggregateKind::Tuple => {
                        Value::Aggregate { variant: 0, field: None, operands, written: None }
                    }
                    mir::AggregateKind::Adt(_, variant, _, written, field) => Value::Aggregate {
                        variant: variant.as_u32(),
                        field: field.map(|field| field.as_u32()),
                        operands,
                        written: written.map(|n| n.as_u32()),
                    },
                    mir::AggregateKind::Closure(def, _)
                    | mir::AggregateKind::Coroutine(def, _)
                    | mir::AggregateKind::CoroutineClosure(def, _) => {
                        Value::Closure { body: def.expect_local().local_def_index.as_u32(), operands }
                    }
                    mir::AggregateKind::RawPtr(..) => return left_out("a value of later forms"),
                };
                (value, 0)
            }
            Rvalue::CopyForDeref(_) => return left_out("a value of later forms"),
            Rvalue::WrapUnsafeBinder(..) => return left_out("an unsafe binder"),
            Rvalue::Reborrow(..) => return left_out("a reborrow through a trait"),
        })
    }

    /// What rustc notes for its lint about the order of drops has a block of its own when a coroutine unwinds. Custody does
    /// not make these notes, so such a block does not count here, and what follows it takes its place.
    fn behind_notes(&self, block: mir::BasicBlock) -> Option<mir::BasicBlock> {
        let data = &self.mir.basic_blocks[block];
        let is_note = |of: &mir::Statement<'_>| matches!(of.kind, StatementKind::BackwardIncompatibleDropHint { .. });
        match data.terminator.kind {
            TerminatorKind::Goto { target, .. }
                if data.is_cleanup && !data.statements.is_empty() && data.statements.iter().all(is_note) =>
            {
                Some(target)
            }
            _ => None,
        }
    }

    fn next(&mut self, mut to: mir::BasicBlock) {
        while let Some(behind) = self.behind_notes(to) {
            to = behind;
        }
        self.out.body.successors.push(self.numbers[to]);
    }

    fn unwind(&mut self, unwind: UnwindAction) {
        if let UnwindAction::Cleanup(to) = unwind {
            self.next(to);
        }
    }

    fn terminator(&mut self, terminator: &TerminatorKind<'tcx>) -> Result<(Action, u32)> {
        let next = Self::next;
        Ok(match terminator {
            TerminatorKind::Goto { target, .. } => {
                next(self, *target);
                (Action::Nothing, 1)
            }
            TerminatorKind::Unreachable => (Action::Nothing, 2),
            TerminatorKind::FalseEdge { real_target, imaginary_target } => {
                next(self, *real_target);
                next(self, *imaginary_target);
                (Action::Nothing, 3)
            }
            TerminatorKind::FalseUnwind { real_target, unwind } => {
                next(self, *real_target);
                self.unwind(*unwind);
                (Action::Nothing, 4)
            }
            TerminatorKind::Return => (Action::Return, 0),
            TerminatorKind::UnwindResume => (Action::Resume, 0),
            TerminatorKind::SwitchInt { discr, targets } => {
                let start = self.out.values.len() as u32;
                for (value, to) in targets.iter() {
                    self.out.values.push(value);
                    next(self, to);
                }
                next(self, targets.otherwise());
                (Action::Switch(self.operand(discr)?), start)
            }
            TerminatorKind::Drop { place, target, unwind, replace, drop } => {
                next(self, *target);
                self.unwind(*unwind);
                if let Some(dropped) = drop {
                    next(self, *dropped);
                }
                let place = self.place(*place)?;
                (Action::Drop { place, is_replaced: *replace, has_way_out: drop.is_some() }, 0)
            }
            TerminatorKind::Yield { value, resume, resume_arg, drop } => {
                next(self, *resume);
                if let Some(dropped) = drop {
                    next(self, *dropped);
                }
                (Action::Yield { value: self.operand(value)?, given: self.place(*resume_arg)? }, 0)
            }
            TerminatorKind::CoroutineDrop => (Action::Dropped, 0),
            TerminatorKind::Call { func, args, destination, target, unwind, .. } => {
                let callee = self.operand(func)?;
                let arguments = self.operands(args.iter().map(|argument| &argument.node))?;
                let destination = self.place(*destination)?;
                if let Some(target) = target {
                    next(self, *target);
                }
                self.unwind(*unwind);
                (Action::Call { callee, arguments, destination, returns: target.is_some() }, 0)
            }
            TerminatorKind::Assert { cond, expected, msg, target, unwind } => {
                let fault = match &**msg {
                    mir::AssertKind::BoundsCheck { .. } => Fault::Bounds,
                    mir::AssertKind::Overflow(mir::BinOp::Add, ..) => Fault::Add,
                    mir::AssertKind::Overflow(mir::BinOp::Sub, ..) => Fault::Sub,
                    mir::AssertKind::Overflow(mir::BinOp::Mul, ..) => Fault::Mul,
                    mir::AssertKind::Overflow(mir::BinOp::Div, ..) => Fault::Div,
                    mir::AssertKind::Overflow(mir::BinOp::Rem, ..) => Fault::Rem,
                    mir::AssertKind::Overflow(mir::BinOp::Shl, ..) => Fault::Shl,
                    mir::AssertKind::Overflow(mir::BinOp::Shr, ..) => Fault::Shr,
                    mir::AssertKind::OverflowNeg(_) => Fault::Negate,
                    mir::AssertKind::DivisionByZero(_) => Fault::DivideByZero,
                    mir::AssertKind::RemainderByZero(_) => Fault::RemainderByZero,
                    _ => return left_out("an assertion of later forms"),
                };
                if *expected != fault.expected() {
                    return Err(format!("rustc expects {expected} where it asserts {fault:?}"));
                }
                let operands = match &**msg {
                    mir::AssertKind::BoundsCheck { len: one, index: other }
                    | mir::AssertKind::Overflow(_, one, other) => self.operands([cond, one, other])?,
                    mir::AssertKind::OverflowNeg(one)
                    | mir::AssertKind::DivisionByZero(one)
                    | mir::AssertKind::RemainderByZero(one) => self.operands([cond, one])?,
                    _ => unreachable!("they are left out above"),
                };
                next(self, *target);
                self.unwind(*unwind);
                (Action::Assert(operands), fault as u32 + 1)
            }
            TerminatorKind::UnwindTerminate(_) => return left_out("a terminator of later forms"),
            TerminatorKind::InlineAsm { .. } => return left_out("inline assembly"),
            TerminatorKind::TailCall { .. } => return left_out("a tail call"),
        })
    }
}
