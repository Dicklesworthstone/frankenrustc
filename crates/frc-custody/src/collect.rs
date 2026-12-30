//! One pass over a body. It finds which region has to outlive which, and lists what is done to which place.
//!
//! Regions of a body are numbered: `'static`, those of the signature, those of the variables, and then regions that exist
//! at one point only, such as the ones in a constant.

use std::ops::Range;

use crate::body::{
    Action, Ascription, Body, Borrow, Cast, Facts, Generic, Operand, Place, Plan, Point, Pointer, SUBTYPE, Shape, Slot,
    SlotKind, Step, Ty, Value, Variance,
};
use crate::places::{is_movable, path_type};
use crate::{Fault, Needs};

/// The point of a region that is alive nowhere by itself.
pub(crate) const NOWHERE: Point = Point::MAX;

/// What an action does to a place.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum What {
    Copy,
    Move,
    Borrow(Borrow),
    /// `&raw`. The flag is `mut`.
    Raw(bool),
    Length,
    Discriminant,
    Look,
    Assign,
    /// A call writes its result. The flag says whether it can return.
    Return(bool),
    /// A coroutine that goes on writes what it was given.
    Given,
    StorageDead,
    Drop,
    /// A drop right before a new value is written.
    Replace,
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct Event {
    pub point: Point,
    pub place: Place,
    pub what: What,
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct Loan {
    pub point: Point,
    pub region: u32,
    pub borrow: Borrow,
    pub place: Place,
    /// Where the reference is put.
    pub to: Place,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum UseKind {
    /// Values from before do not matter any more.
    Definition,
    Use,
    Drop,
}

/// A use of a variable whose type has slots.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Use {
    pub local: u32,
    pub point: Point,
    pub kind: UseKind,
}

#[derive(Default)]
pub(crate) struct Collected {
    /// How many regions the signature has.
    pub universals: u32,
    /// The first region of each variable. One more number says where they end.
    pub first: Vec<u32>,
    /// The points of the regions that come after those of the variables.
    pub points: Vec<Point>,
    pub outlives: Vec<(u32, u32)>,
    /// Where the pairs of each action begin in `outlives`.
    first_pair: Vec<u32>,
    /// The pairs that hold at all points: those of declarations and of types that the program wrote down.
    everywhere: Vec<Range<u32>>,
    pub generics: Vec<(Generic, u32)>,
    pub events: Vec<Event>,
    pub loans: Vec<Loan>,
    pub uses: Vec<Use>,
    written: Vec<u32>,
    views: Vec<u32>,
    derefs: Vec<(Pointer, u32)>,
}

impl Collected {
    /// Where the regions of variables end.
    pub fn locals_end(&self) -> u32 {
        *self.first.last().expect("set at the start")
    }

    pub fn regions(&self) -> usize {
        self.locals_end() as usize + self.points.len()
    }

    /// The pairs of regions that matter at a point.
    pub fn outlives_at(&self, point: Point) -> impl Iterator<Item = (u32, u32)> {
        let first = self.first_pair[point as usize];
        let end = self.first_pair.get(point as usize + 1).copied().unwrap_or(self.outlives.len() as u32);
        let pairs = |range: Range<u32>| &self.outlives[range.start as usize..range.end as usize];
        self.everywhere.iter().cloned().chain(std::iter::once(first..end)).flat_map(pairs).copied()
    }
}

/// The regions in a type: some of [`Collected::views`].
#[derive(Clone, Copy)]
struct View {
    ty: Ty,
    from: u32,
    len: u32,
}

/// The body whose actions are read. For a promoted constant, everything in it belongs to one point of the outer body.
#[derive(Clone, Copy)]
struct Frame<'b> {
    body: &'b Body,
    root: &'b Body,
    /// Where its variables begin in [`Collected::first`].
    base: usize,
    at: Option<Point>,
}

struct Collector<'a> {
    facts: &'a Facts,
    needs: &'a [Needs],
    out: &'a mut Collected,
    locals_end: u32,
    /// The action at hand.
    point: Point,
}

pub(crate) fn collect(facts: &Facts, needs: &[Needs], body: &Body, out: &mut Collected) -> Result<(), Fault> {
    out.first.clear();
    out.points.clear();
    out.outlives.clear();
    out.first_pair.clear();
    out.everywhere.clear();
    out.generics.clear();
    out.events.clear();
    out.loans.clear();
    out.uses.clear();
    out.written.clear();
    out.views.clear();
    out.universals = body.universals.len() as u32;
    let mut next = 1 + out.universals;
    for variable in &body.locals {
        out.first.push(next);
        next += facts.slots(variable.ty);
    }
    out.first.push(next);

    let mut collector = Collector { facts, needs, out, locals_end: next, point: 0 };
    let frame = Frame { body, root: body, base: 0, at: None };
    collector.declarations(&frame)?;
    collector.holds_everywhere(0);
    for (point, action) in (0..).zip(&body.actions) {
        collector.out.views.clear();
        collector.out.first_pair.push(collector.out.outlives.len() as u32);
        collector.point = point;
        collector.action(&frame, point, action)?;
    }
    Ok(())
}

impl Collector<'_> {
    /// Notes that the pairs from the given one on hold at all points.
    fn holds_everywhere(&mut self, first: usize) {
        self.out.everywhere.push(first as u32..self.out.outlives.len() as u32);
    }

    fn declarations(&mut self, frame: &Frame<'_>) -> Result<(), Fault> {
        let body = frame.body;
        for (n, written) in body.written.iter().enumerate() {
            let first = self.fresh(self.facts.slots(written.ty), NOWHERE);
            self.out.written.push(first);
            let view = self.written(frame, n);
            self.apply(&written.plan, view)?;
            self.out.views.clear();
        }
        for ascription in &body.ascriptions[..body.declared as usize] {
            self.ascribe(frame, ascription)?;
            self.out.views.clear();
        }
        for (local, slots) in &body.signature {
            let first = self.out.first[local.0 as usize];
            for (region, &slot) in (first..).zip(slots) {
                let known = match slot.kind() {
                    SlotKind::Static => 0,
                    SlotKind::Universal(n) => 1 + n,
                    SlotKind::Local(_) => unreachable!("a signature has no other regions"),
                };
                self.equal(region, known);
            }
        }
        self.apply(&body.required, View { ty: Ty(0), from: 0, len: 0 })
    }

    #[inline]
    fn outlives(&mut self, longer: u32, shorter: u32) {
        if longer != shorter && longer != 0 {
            self.out.outlives.push((longer, shorter));
        }
    }

    fn equal(&mut self, one: u32, other: u32) {
        self.outlives(one, other);
        self.outlives(other, one);
    }

    fn fresh(&mut self, slots: u32, point: Point) -> u32 {
        let first = self.locals_end + self.out.points.len() as u32;
        self.out.points.extend(std::iter::repeat_n(point, slots as usize));
        first
    }

    fn consecutive(&mut self, ty: Ty, first: u32) -> View {
        let (from, len) = (self.out.views.len() as u32, self.facts.slots(ty));
        self.out.views.extend(first..first + len);
        View { ty, from, len }
    }

    /// A type with regions that belong to this point.
    fn fresh_view(&mut self, ty: Ty, point: Point) -> View {
        let first = self.fresh(self.facts.slots(ty), point);
        self.consecutive(ty, first)
    }

    fn written(&mut self, frame: &Frame<'_>, n: usize) -> View {
        self.consecutive(frame.root.written[n].ty, self.out.written[n])
    }

    #[inline]
    fn region(&self, view: View, n: u32) -> u32 {
        self.out.views[(view.from + n) as usize]
    }

    #[inline]
    fn slot(&self, view: View, slot: Slot) -> u32 {
        match slot.kind() {
            SlotKind::Static => 0,
            SlotKind::Universal(n) => 1 + n,
            SlotKind::Local(n) => self.region(view, n),
        }
    }

    fn apply(&mut self, plan: &Plan, view: View) -> Result<(), Fault> {
        if plan.is_impossible {
            return Err(Fault::Impossible(self.point));
        }
        for &(longer, shorter) in &plan.outlives {
            let (longer, shorter) = (self.slot(view, longer), self.slot(view, shorter));
            self.outlives(longer, shorter);
        }
        for &(generic, slot) in &plan.generics {
            let region = self.slot(view, slot);
            self.out.generics.push((generic, region));
        }
        Ok(())
    }

    /// Makes a region alive at the action at hand.
    fn keep(&mut self, region: u32) {
        let here = self.fresh(1, self.point);
        self.outlives(region, here);
    }

    /// rustc gives a value that is built a type of its own, whose regions are alive at this point, and then moves it to its
    /// place. This only makes a difference for regions that both types have to agree on.
    fn keep_built(&mut self, built: View) {
        let facts = self.facts;
        for (n, variance) in (0..).zip(&facts.ty(built.ty).variances) {
            if matches!(variance, Variance::Invariant | Variance::Contravariant) {
                self.keep(self.region(built, n));
            }
        }
    }

    fn part(&mut self, view: View, ty: Ty, slots: &[Slot]) -> View {
        let from = self.out.views.len() as u32;
        for &slot in slots {
            let region = self.slot(view, slot);
            self.out.views.push(region);
        }
        View { ty, from, len: slots.len() as u32 }
    }

    fn step(&mut self, view: View, step: Step, variant: &mut u32) -> View {
        let facts = self.facts;
        let part = match step {
            Step::Deref => &facts.ty(view.ty).deref.as_ref().expect("only pointers are dereferenced").1,
            Step::Variant(n) => {
                *variant = n;
                return view;
            }
            Step::Field(n, ty) => {
                let variant = std::mem::take(variant);
                if facts.slots(ty) == 0 {
                    return View { ty, from: 0, len: 0 };
                }
                &facts.fields[&(view.ty, variant, n)]
            }
            Step::Index(_) | Step::Element { .. } => {
                facts.ty(view.ty).element.as_ref().expect("only arrays and slices have elements")
            }
            Step::Elements { ty, .. } => return View { ty, ..view },
        };
        self.part(view, part.ty, &part.slots)
    }

    fn local(&mut self, frame: &Frame<'_>, local: u32) -> View {
        let first = self.out.first[frame.base + local as usize];
        self.consecutive(frame.body.locals[local as usize].ty, first)
    }

    fn place(&mut self, frame: &Frame<'_>, place: Place) -> View {
        let mut view = self.local(frame, place.local.0);
        let mut variant = 0;
        for &step in frame.body.path(place) {
            view = self.step(view, step, &mut variant);
        }
        view
    }

    /// Moves the regions of a view to the given start of [`Collected::views`] and forgets what follows.
    fn settle(&mut self, start: usize, view: View) -> View {
        let from = view.from as usize;
        self.out.views.copy_within(from..from + view.len as usize, start);
        self.out.views.truncate(start + view.len as usize);
        View { from: start as u32, ..view }
    }

    fn relate_as(&mut self, variances: &[Variance], from: View, to: View) {
        for (n, variance) in (0..).zip(variances) {
            let (from, to) = (self.region(from, n), self.region(to, n));
            match variance {
                Variance::Covariant => self.outlives(from, to),
                Variance::Contravariant => self.outlives(to, from),
                Variance::Invariant => self.equal(from, to),
                Variance::Bivariant => {}
            }
        }
    }

    /// A value of the first type goes to a place of the second one.
    fn relate(&mut self, from: View, to: View) -> Result<(), Fault> {
        if from.ty == to.ty {
            let facts = self.facts;
            self.relate_as(&facts.ty(to.ty).variances, from, to);
            return Ok(());
        }
        self.cast(SUBTYPE, from, to)
    }

    fn cast(&mut self, kind: u8, from: View, to: View) -> Result<(), Fault> {
        // Without slots, there may still be regions behind a `for` in both types.
        let facts = self.facts;
        let plan = match facts.casts.get(&Cast { kind, from: from.ty, to: to.ty }) {
            Some(plan) => plan,
            None if kind != SUBTYPE && from.len + to.len == 0 => return Ok(()),
            None => return Err(Fault::NotRelated(kind, from.ty, to.ty)),
        };
        let start = self.out.views.len() as u32;
        for view in [from, to] {
            self.out.views.extend_from_within(view.from as usize..(view.from + view.len) as usize);
        }
        self.apply(plan, View { ty: to.ty, from: start, len: from.len + to.len })
    }

    fn same(&mut self, one: View, other: View) -> Result<(), Fault> {
        self.relate(one, other)?;
        self.relate(other, one)
    }

    fn ascribe(&mut self, frame: &Frame<'_>, ascription: &Ascription) -> Result<(), Fault> {
        let place = self.place(frame, ascription.place);
        let mut written = self.written(frame, ascription.written as usize);
        let mut variant = 0;
        for &step in &frame.body.steps[ascription.first as usize..][..ascription.len as usize] {
            written = self.step(written, step, &mut variant);
        }
        match ascription.variance {
            Variance::Covariant => self.relate(place, written),
            Variance::Contravariant => self.relate(written, place),
            Variance::Invariant => self.same(place, written),
            Variance::Bivariant => Ok(()),
        }
    }

    fn uses(&mut self, frame: &Frame<'_>, point: Point, local: u32, kind: UseKind) {
        if frame.at.is_none() && self.facts.slots(frame.body.locals[local as usize].ty) != 0 {
            self.out.uses.push(Use { local, point, kind });
        }
    }

    fn event(&mut self, frame: &Frame<'_>, point: Point, place: Place, what: What) {
        if frame.at.is_none() {
            self.out.events.push(Event { point, place, what });
        }
    }

    fn read(&mut self, frame: &Frame<'_>, point: Point, place: Place, what: What) {
        self.uses(frame, point, place.local.0, UseKind::Use);
        self.event(frame, point, place, what);
    }

    fn write(&mut self, frame: &Frame<'_>, point: Point, place: Place, what: What) {
        let kind = if place.len == 0 { UseKind::Definition } else { UseKind::Use };
        self.uses(frame, point, place.local.0, kind);
        self.event(frame, point, place, what);
    }

    fn operand(&mut self, frame: &Frame<'_>, point: Point, operand: Operand) -> Result<View, Fault> {
        let facts = self.facts;
        match operand {
            Operand::Copy(place) => {
                self.read(frame, point, place, What::Copy);
                let view = self.place(frame, place);
                self.apply(&facts.ty(view.ty).copy, view)?;
                Ok(view)
            }
            Operand::Move(place) => {
                if frame.at.is_some() && place.len != 0 && !is_movable(facts, frame.body, place) {
                    return Err(Fault::NotMovable(point));
                }
                self.read(frame, point, place, What::Move);
                Ok(self.place(frame, place))
            }
            Operand::Constant(constant, written) => {
                let constant = &facts.constants[constant.0 as usize];
                let view = self.fresh_view(constant.ty, point);
                match written {
                    Some(n) => {
                        let written = self.written(frame, n as usize);
                        self.same(view, written)?;
                    }
                    None => self.apply(&constant.plan, view)?,
                }
                Ok(view)
            }
            Operand::Promoted(n) => self.promoted(frame, point, n),
        }
    }

    fn promoted(&mut self, frame: &Frame<'_>, point: Point, n: u32) -> Result<View, Fault> {
        let body = &frame.root.promoted[n as usize];
        let base = self.out.first.len();
        for variable in &body.locals {
            let first = self.fresh(self.facts.slots(variable.ty), point);
            self.out.first.push(first);
        }
        let inner = Frame { body, root: frame.root, base, at: Some(point) };
        for action in &body.actions {
            self.action(&inner, point, action)?;
        }
        let result = self.local(&inner, 0);
        self.out.first.truncate(base);
        Ok(result)
    }

    /// The region is alive at its point, and what it borrows through has to outlive it.
    fn borrow(&mut self, frame: &Frame<'_>, point: Point, place: Place) -> (u32, View) {
        let facts = self.facts;
        let region = self.fresh(1, point);
        let mut view = self.local(frame, place.local.0);
        let mut variant = 0;
        self.out.derefs.clear();
        for &step in frame.body.path(place) {
            if step == Step::Deref {
                let pointer = facts.ty(view.ty).deref.as_ref().expect("only pointers are dereferenced").0;
                let through = match pointer {
                    Pointer::Shared | Pointer::Unique => self.region(view, 0),
                    Pointer::RawConst | Pointer::RawMut | Pointer::Box => 0,
                };
                self.out.derefs.push((pointer, through));
            }
            view = self.step(view, step, &mut variant);
        }
        while let Some((pointer, through)) = self.out.derefs.pop() {
            self.outlives(through, region);
            if !matches!(pointer, Pointer::Unique | Pointer::Box) {
                break;
            }
        }
        (region, view)
    }

    /// What a reference or pointer in the given place points to gets a value of the first type.
    fn point_to(&mut self, target: View, to: View, skip: u32) -> Result<(), Fault> {
        let facts = self.facts.ty(to.ty);
        let ty = facts.deref.as_ref().map(|(_, part)| part.ty);
        if ty != Some(target.ty) {
            return Err(Fault::NotRelated(SUBTYPE, target.ty, ty.unwrap_or(to.ty)));
        }
        let pointee = View { ty: target.ty, from: to.from + skip, len: to.len - skip };
        self.relate_as(&facts.variances[skip as usize..], target, pointee);
        Ok(())
    }

    fn field(&mut self, of: View, variant: u32, n: u32, value: View) -> Result<(), Fault> {
        let facts = self.facts;
        match facts.fields.get(&(of.ty, variant, n)) {
            Some(part) => {
                let field = self.part(of, part.ty, &part.slots);
                self.relate(value, field)
            }
            None if value.len == 0 => Ok(()),
            None => Err(Fault::NotRelated(SUBTYPE, value.ty, of.ty)),
        }
    }

    fn assign(&mut self, frame: &Frame<'_>, point: Point, to: Place, value: &Value) -> Result<(), Fault> {
        let facts = self.facts;
        match *value {
            Value::Use(operand) => {
                let value = self.operand(frame, point, operand)?;
                let to = self.place(frame, to);
                self.relate(value, to)?;
            }
            Value::Repeat { operand, has_copies } => {
                let value = self.operand(frame, point, operand)?;
                if has_copies && matches!(operand, Operand::Move(_)) {
                    self.apply(&facts.ty(value.ty).copy, value)?;
                }
                let to = self.place(frame, to);
                // An array has the same slots as its elements.
                self.apply(&facts.ty(to.ty).build, value)?;
                let element = facts.ty(to.ty).element.as_ref().ok_or(Fault::NotRelated(SUBTYPE, value.ty, to.ty))?;
                let element = self.part(to, element.ty, &element.slots);
                self.relate(value, element)?;
            }
            Value::Ref(borrow, place) => {
                self.read(frame, point, place, What::Borrow(borrow));
                let (region, target) = self.borrow(frame, point, place);
                if frame.at.is_none() {
                    self.out.loans.push(Loan { point, region, borrow, place, to });
                }
                let to = self.place(frame, to);
                let result = self.region(to, 0);
                self.outlives(region, result);
                self.point_to(target, to, 1)?;
            }
            Value::Raw(is_mut, place) => {
                self.read(frame, point, place, What::Raw(is_mut));
                let target = self.place(frame, place);
                let to = self.place(frame, to);
                self.point_to(target, to, 0)?;
            }
            Value::Length(place) => self.read(frame, point, place, What::Length),
            Value::Cast(kind, operand, ty) => {
                let value = self.operand(frame, point, operand)?;
                let to = self.place(frame, to);
                if to.ty == ty {
                    self.cast(kind, value, to)?;
                    self.keep_built(to);
                } else {
                    let result = self.fresh_view(ty, point);
                    self.cast(kind, value, result)?;
                    self.relate(result, to)?;
                }
            }
            Value::Compute(operands) => {
                let (mut first, mut last) = (None, None);
                for &operand in frame.body.operands(operands) {
                    let value = self.operand(frame, point, operand)?;
                    first.get_or_insert(value);
                    last = Some(value);
                }
                let to = self.place(frame, to);
                if let (Some(first), Some(last)) = (first, last) {
                    if to.len != 0 {
                        self.relate(first, to)?;
                    } else if first.len != 0 && operands.1 == 2 {
                        // Pointers can be compared if there is a type that both can become.
                        let common = self.fresh_view(first.ty, point);
                        self.relate(first, common)?;
                        self.relate(last, common)?;
                    }
                }
            }
            Value::Discriminant(place) => self.read(frame, point, place, What::Discriminant),
            Value::Aggregate { variant, field, operands, written } => {
                let place = self.place(frame, to);
                let shape = facts.ty(place.ty);
                let has_bounds = shape.shape != Shape::Array && !shape.build.is_empty();
                // What the program wrote and what the type demands is about the value, whose regions may become shorter on
                // the way to its place.
                let has_own_type = written.is_some() || has_bounds;
                let whole = if has_own_type { self.fresh_view(place.ty, point) } else { place };
                for (n, &operand) in (0..).zip(frame.body.operands(operands)) {
                    let start = self.out.views.len();
                    let value = self.operand(frame, point, operand)?;
                    if shape.shape == Shape::Array {
                        let element = shape.element.as_ref().expect("an array has elements");
                        let element = self.part(whole, element.ty, &element.slots);
                        self.relate(value, element)?;
                    } else {
                        self.field(whole, variant, field.unwrap_or(n), value)?;
                    }
                    self.out.views.truncate(start);
                }
                if has_bounds {
                    self.apply(&shape.build, whole)?;
                }
                self.keep_built(whole);
                if let Some(n) = written {
                    let written = self.written(frame, n as usize);
                    self.same(whole, written)?;
                }
                if has_own_type {
                    self.relate(whole, place)?;
                }
            }
            Value::Closure { body, operands } => {
                let closure = self.place(frame, to);
                for (n, &operand) in (0..).zip(frame.body.operands(operands)) {
                    let start = self.out.views.len();
                    let value = self.operand(frame, point, operand)?;
                    self.field(closure, 0, n, value)?;
                    self.out.views.truncate(start);
                }
                for n in 0..frame.root.inherited {
                    let inherited = self.region(closure, n);
                    self.equal(inherited, 1 + n);
                }
                self.keep_built(closure);
                self.require(frame, closure, body);
            }
            Value::ThreadLocal => {}
        }
        let ty = path_type(facts, frame.body, to.local.0, frame.body.path(to));
        if !facts.ty(ty).sized.is_empty() {
            let view = self.place(frame, to);
            self.apply(&facts.ty(ty).sized, view)?;
        }
        self.write(frame, point, to, What::Assign);
        Ok(())
    }

    /// What the body of a closure could not decide by itself.
    fn require(&mut self, frame: &Frame<'_>, closure: View, body: u32) {
        let needs = &self.needs[body as usize];
        let known = |this: &Self, n: u32| match n.checked_sub(1) {
            None => 0,
            Some(n) if n < closure.len => this.region(closure, n),
            Some(n) => 1 + frame.root.late + (n - closure.len),
        };
        for &(longer, shorter) in &needs.outlives {
            let (longer, shorter) = (known(self, longer), known(self, shorter));
            self.outlives(longer, shorter);
        }
        for &(generic, region) in &needs.generics {
            let region = known(self, region);
            self.out.generics.push((generic, region));
        }
    }

    fn call(
        &mut self,
        frame: &Frame<'_>,
        point: Point,
        callee: Operand,
        arguments: &[Operand],
        destination: Place,
        returns: bool,
    ) -> Result<(), Fault> {
        let facts = self.facts;
        let start = self.out.views.len();
        let (ty, with_callee) = match callee {
            Operand::Constant(constant, None) if facts.constants[constant.0 as usize].is_called => {
                (facts.constants[constant.0 as usize].ty, false)
            }
            _ => {
                let view = self.operand(frame, point, callee)?;
                (self.settle(start, view).ty, true)
            }
        };
        let call = facts.calls.get(&(ty, with_callee)).ok_or(Fault::NotCallable(ty))?;
        for (n, &operand) in arguments.iter().enumerate() {
            let end = self.out.views.len();
            let mut value = self.operand(frame, point, operand)?;
            match call.inputs.get(n) {
                None => self.out.views.truncate(end),
                Some(&input) => {
                    if value.ty != input {
                        let wanted = self.fresh_view(input, point);
                        self.relate(value, wanted)?;
                        value = wanted;
                    }
                    self.settle(end, value);
                }
            }
        }
        let end = self.out.views.len();
        let mut result = self.place(frame, destination);
        if !returns || result.ty != call.output {
            let given = self.fresh_view(call.output, point);
            if returns {
                self.relate(given, result)?;
            }
            result = given;
        }
        let result = self.settle(end, result);
        let len = (self.out.views.len() - start) as u32;
        self.apply(&call.plan, View { ty, from: start as u32, len })?;
        for &slot in &call.alive {
            self.keep(self.region(result, slot));
        }
        self.write(frame, point, destination, What::Return(returns));
        Ok(())
    }

    fn action(&mut self, frame: &Frame<'_>, point: Point, action: &Action) -> Result<(), Fault> {
        match *action {
            Action::Nothing | Action::Resume | Action::Dropped => {}
            Action::Assign(to, ref value) => self.assign(frame, point, to, value)?,
            Action::Look(place) => self.read(frame, point, place, What::Look),
            Action::Mention(place) => self.uses(frame, point, place.local.0, UseKind::Use),
            Action::StorageLive(local) => self.uses(frame, point, local.0, UseKind::Definition),
            Action::StorageDead(local) => {
                self.write(frame, point, Place { local, first: 0, len: 0 }, What::StorageDead);
            }
            Action::Ascribe(n) => {
                let ascription = &frame.body.ascriptions[n as usize];
                self.uses(frame, point, ascription.place.local.0, UseKind::Use);
                let first = self.out.outlives.len();
                self.ascribe(frame, ascription)?;
                if frame.at.is_none() {
                    self.holds_everywhere(first);
                }
            }
            Action::Consume(operand) | Action::Switch(operand) => {
                self.operand(frame, point, operand)?;
            }
            Action::Return => self.uses(frame, point, 0, UseKind::Use),
            Action::Drop { place, is_replaced, .. } => {
                let kind = if place.len == 0 { UseKind::Drop } else { UseKind::Use };
                self.uses(frame, point, place.local.0, kind);
                self.event(frame, point, place, if is_replaced { What::Replace } else { What::Drop });
            }
            Action::Call { callee, arguments, destination, returns } => {
                let arguments = frame.body.operands(arguments);
                self.call(frame, point, callee, arguments, destination, returns)?;
            }
            Action::Assert(operands) => {
                for &operand in frame.body.operands(operands) {
                    self.operand(frame, point, operand)?;
                }
            }
            Action::Yield { value, given } => self.stop(frame, point, value, given)?,
        }
        Ok(())
    }

    /// The types of what a coroutine yields and is given have regions of its signature.
    fn stop(&mut self, frame: &Frame<'_>, point: Point, value: Operand, given: Place) -> Result<(), Fault> {
        let coroutine = frame.body.coroutine.as_ref().expect("only a coroutine yields");
        let [yields, resumes_with] = [&coroutine.yields, &coroutine.resumes_with];
        let signature = View { ty: Ty(0), from: 0, len: 0 };
        let value = self.operand(frame, point, value)?;
        let yielded = self.part(signature, yields.ty, &yields.slots);
        self.relate(value, yielded)?;
        let resumed = self.part(signature, resumes_with.ty, &resumes_with.slots);
        let to = self.place(frame, given);
        self.relate(resumed, to)?;
        self.write(frame, point, given, What::Given);
        Ok(())
    }
}
