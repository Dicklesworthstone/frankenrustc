//! Whether two bodies are the same except for the numbers of their blocks and variables.

use std::cell::RefCell;

use frc_custody::body::{Action, Ascription, Local, Operand, Operands, Place, Step, Ty, Value};
use frc_custody::build::graph::Built;

use super::table::Table;

/// The first thing that is not the same.
pub struct Difference {
    pub what: &'static str,
    /// The block and the action in it, on the second side.
    pub at: Option<(usize, usize)>,
    /// Both sides of it.
    pub sides: [String; 2],
}

type Result<T> = std::result::Result<T, &'static str>;

/// The types that the program wrote in a body. Its promoted constants refer to them as well.
struct Written<'a> {
    /// See [`Built::written`].
    lists: [&'a [u32]; 2],
    /// What each of them is called on the other side.
    names: [Vec<Option<u32>>; 2],
}

struct Walk<'a, 'w> {
    ours: &'a Built,
    theirs: &'a Built,
    written: &'w mut Written<'a>,
    /// What each variable is called on the other side.
    locals: [Vec<Option<u32>>; 2],
    blocks: [Vec<Option<u32>>; 2],
    /// Pairs of blocks that belong together.
    order: Vec<(u32, u32)>,
    /// The same for the bodies of promoted constants.
    promoted: Vec<(u32, u32)>,
}

/// Which variables that nothing uses count.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Unused {
    Count,
    /// rustc has already taken some of them out, and nobody needs them any more.
    DoNotCount,
}

/// Says which blocks belong together. Their actions do so one by one. The table gives the numbers of both bodies their names
/// in messages.
pub fn compare(
    table: &Table<'_>,
    ours: &Built,
    theirs: &Built,
    unused: Unused,
) -> std::result::Result<Vec<(u32, u32)>, Difference> {
    let lists = [&ours.written[..], &theirs.written[..]];
    let mut written = Written { lists, names: lists.map(|list| vec![None; list.len()]) };
    let order = compare_inside(table, ours, theirs, &mut written, unused)?;
    // The others belong to nothing in the body, but they count as well.
    let rest = [0, 1].map(|side: usize| {
        let all = lists[side].iter().zip(&written.names[side]);
        let mut rest: Vec<_> = all.filter(|(_, name)| name.is_none()).map(|(&ty, _)| ty).collect();
        rest.sort_unstable();
        rest
    });
    if rest[0] != rest[1] {
        let show = |&ty: &u32| format!("{:?}", table.written_of(ty));
        let sides = rest.map(|rest| rest.iter().map(show).collect::<Vec<_>>().join("; "));
        return Err(Difference { what: "the types that are written for nothing", at: None, sides });
    }
    Ok(order)
}

fn compare_inside<'a>(
    table: &Table<'_>,
    ours: &'a Built,
    theirs: &'a Built,
    written: &mut Written<'a>,
    unused: Unused,
) -> std::result::Result<Vec<(u32, u32)>, Difference> {
    let sizes = |of: fn(&Built) -> usize| [vec![None; of(ours)], vec![None; of(theirs)]];
    let lists = written.lists;
    let mut walk = Walk {
        ours,
        theirs,
        written,
        locals: sizes(|built| built.body.locals.len()),
        blocks: sizes(|built| built.body.blocks.len()),
        order: Vec::new(),
        promoted: Vec::new(),
    };
    let whole = |what: &'static str, sides: [String; 2]| Difference { what, at: None, sides };
    let (one, other) = (&ours.body, &theirs.body);
    if one.arguments != other.arguments {
        return Err(whole("the number of arguments", [one, other].map(|body| body.arguments.to_string())));
    }
    for n in 0..=one.arguments {
        if let Err(what) = walk.local(Local(n), Local(n)) {
            return Err(whole(what, [ours, theirs].map(|built| variable(table, built, n))));
        }
    }
    walk.block(0, 0).expect("nothing is paired yet");
    let mut next = 0;
    while let Some(&(our, their)) = walk.order.get(next) {
        next += 1;
        if let Err((what, n)) = walk.actions(our as usize, their as usize) {
            let ours = show(table, lists[0], ours, our as usize, n);
            let sides = [ours, show(table, lists[1], theirs, their as usize, n)];
            return Err(Difference { what, at: Some((their as usize, n)), sides });
        }
    }
    if let Err(what) = walk.declared() {
        let all = |built: &Built, written: &[u32]| {
            let declared = &built.body.ascriptions[..built.body.declared as usize];
            let show = |of: &Ascription| {
                let steps = built.body.path(of.place).len();
                let name = variable(table, built, of.place.local.0);
                format!("{name} with {steps} steps is {:?}", table.written_of(written[of.written as usize]))
            };
            declared.iter().map(show).collect::<Vec<_>>().join("; ")
        };
        return Err(whole(what, [all(ours, lists[0]), all(theirs, lists[1])]));
    }
    let counts = [ours, theirs].map(|built| built.promoted.len());
    if counts[0] != counts[1] || walk.promoted.len() != counts[0] {
        return Err(whole("the number of promoted constants", counts.map(|count| count.to_string())));
    }
    for &(our, their) in &walk.promoted {
        let (our, their) = (&ours.promoted[our as usize], &theirs.promoted[their as usize]);
        compare_inside(table, our, their, walk.written, Unused::Count)
            .map_err(|difference| Difference { at: None, ..difference })?;
    }
    if one.blocks.len() != other.blocks.len() {
        return Err(whole("the number of blocks", [one, other].map(|body| body.blocks.len().to_string())));
    }
    if unused == Unused::DoNotCount {
        return Ok(walk.order);
    }
    // Nothing tells which of the unused variables belong together, so all of them are compared at once.
    let unused = [ours, theirs].map(|built| {
        let side = usize::from(std::ptr::eq(built, theirs));
        let names = walk.locals[side].iter().enumerate().filter(|(_, name)| name.is_none());
        let mut all: Vec<_> = names.map(|(n, _)| (built.body.locals[n].ty, built.body.locals[n].is_mutable)).collect();
        all.sort_unstable();
        all
    });
    if unused[0] != unused[1] {
        let show = |&(ty, is_mutable): &(Ty, bool)| format!("{is_mutable} {}", table.type_of(ty));
        let sides = unused.map(|all| all.iter().map(show).collect::<Vec<_>>().join("; "));
        return Err(whole("the variables that nothing uses", sides));
    }
    Ok(walk.order)
}

fn variable(table: &Table<'_>, built: &Built, n: u32) -> String {
    let variable = built.body.locals[n as usize];
    format!("{}_{n}: {}", if variable.is_mutable { "mut " } else { "" }, table.type_of(variable.ty))
}

/// The actions of a block up to the one with this number, and the variables in that one.
fn show(table: &Table<'_>, written: &[u32], built: &Built, block: usize, n: usize) -> String {
    let written_of = |n: u32| table.written_of(written[n as usize]);
    let body = &built.body;
    let points = body.blocks[block].points.clone();
    let first = (points.start as usize + n).saturating_sub(4).max(points.start as usize);
    let last = (points.start as usize + n).min(points.end as usize - 1);
    let mentioned = RefCell::new(Vec::new());
    let path = |place: Place| {
        mentioned.borrow_mut().push(place.local.0);
        let step = |step: &Step| match *step {
            Step::Field(n, ty) => format!(".{n}: {}", table.type_of(ty)),
            other => format!("{other:?}"),
        };
        let steps: Vec<_> = body.path(place).iter().map(step).collect();
        format!("_{}[{}]", place.local.0, steps.join(" "))
    };
    let operand = |operand: &Operand| match *operand {
        Operand::Copy(place) => format!("copy {}", path(place)),
        Operand::Move(place) => format!("move {}", path(place)),
        Operand::Constant(constant, written) => {
            let written = written.map(|n| format!(" written {:?}", written_of(n)));
            format!("{:?}{}", table.constant_of(constant), written.unwrap_or_default())
        }
        Operand::Promoted(n) => format!("promoted {n}"),
    };
    let operands = |all: Operands| body.operands(all).iter().map(operand).collect::<Vec<_>>().join(", ");
    let action = |n: usize| {
        let note = built.notes[n];
        match body.actions[n] {
            Action::Assign(to, value) => {
                let value = match value {
                    Value::Use(on) => operand(&on),
                    Value::Repeat { operand: on, has_copies } => format!("[{}; copies {has_copies}]", operand(&on)),
                    Value::Ref(how, place) => format!("&{how:?} {}", path(place)),
                    Value::Raw(is_mutable, place) => format!("&raw {is_mutable} {}", path(place)),
                    Value::Length(place) => format!("length {}", path(place)),
                    Value::Cast(kind, on, ty) => format!("{} as {} by {kind}", operand(&on), table.type_of(ty)),
                    Value::Compute(all) => format!("operator {note}({})", operands(all)),
                    Value::Discriminant(place) => format!("discriminant {}", path(place)),
                    Value::Aggregate { variant, field, operands: all, written } => {
                        let written = written.map(written_of);
                        format!("variant {variant} {field:?} {written:?} {{{}}}", operands(all))
                    }
                    Value::Closure { body, operands: all } => format!("closure {body} {{{}}}", operands(all)),
                    Value::ThreadLocal => "a thread-local".into(),
                };
                format!("{} = {value}", path(to))
            }
            Action::Look(place) => format!("look {} for {note}", path(place)),
            Action::Mention(place) => format!("mention {}", path(place)),
            Action::StorageLive(local) => format!("live _{}", local.0),
            Action::StorageDead(local) => format!("dead _{}", local.0),
            Action::Ascribe(number) => {
                let of = body.ascriptions[number as usize];
                let steps = body.path(Place { first: of.first, len: of.len, ..of.place });
                format!("ascribe {} {:?} {:?} {steps:?}", path(of.place), of.variance, written_of(of.written))
            }
            Action::Consume(on) => format!("consume {}", operand(&on)),
            Action::Nothing => format!("exit {note}"),
            Action::Switch(on) => {
                let count = body.successors(block).len() - 1;
                format!("switch {} {:?}", operand(&on), &built.values[note as usize..][..count])
            }
            Action::Return => "return".into(),
            Action::Resume => "resume".into(),
            Action::Drop { place, is_replaced, has_way_out } => {
                format!("drop {} {is_replaced} {has_way_out}", path(place))
            }
            Action::Call { callee, arguments, destination, returns } => {
                let (callee, arguments) = (operand(&callee), operands(arguments));
                format!("{} = call {callee}({arguments}) returns {returns}", path(destination))
            }
            Action::Assert(all) => format!("assert {note}({})", operands(all)),
            Action::Yield { value, given } => format!("{} = yield {}", path(given), operand(&value)),
            Action::Dropped => "dropped".into(),
        }
    };
    let before: String = (first..last).map(|n| action(n) + "; ").collect();
    mentioned.borrow_mut().clear();
    let mut text = format!("bb{block}: {before}{}", action(last));
    if last + 1 == points.end as usize {
        text += &format!(" -> {:?}", body.successors(block));
    }
    let names: Vec<_> = mentioned.borrow().iter().map(|&n| variable(table, built, n)).collect();
    format!("{text} ({})", names.join(", "))
}

/// Enters that two numbers belong together, unless one of them already belongs to another one.
fn pair(names: &mut [Vec<Option<u32>>; 2], our: u32, their: u32) -> Option<bool> {
    match (names[0][our as usize], names[1][their as usize]) {
        (None, None) => {
            names[0][our as usize] = Some(their);
            names[1][their as usize] = Some(our);
            Some(true)
        }
        (Some(known), Some(_)) if known == their => Some(false),
        _ => None,
    }
}

fn same<T: PartialEq>(one: T, other: T, what: &'static str) -> Result<()> {
    if one == other { Ok(()) } else { Err(what) }
}

impl Walk<'_, '_> {
    fn written(&mut self, our: u32, their: u32) -> Result<()> {
        let Written { lists, names } = &mut *self.written;
        // rustc finds out what a written type leaves open for each entry, so it matters whether two places share one.
        pair(names, our, their).ok_or("which places share a written type")?;
        same(lists[0][our as usize], lists[1][their as usize], "a written type")
    }

    fn may_be_written(&mut self, our: Option<u32>, their: Option<u32>) -> Result<()> {
        match (our, their) {
            (Some(our), Some(their)) => self.written(our, their),
            _ => same(our, their, "whether a type is written"),
        }
    }

    fn local(&mut self, our: Local, their: Local) -> Result<()> {
        let is_new = pair(&mut self.locals, our.0, their.0).ok_or("another variable")?;
        if is_new {
            let (one, other) = (self.ours.body.locals[our.0 as usize], self.theirs.body.locals[their.0 as usize]);
            same(one.ty, other.ty, "the type of a variable")?;
            same(one.is_mutable, other.is_mutable, "whether a variable is `mut`")?;
            same(one.is_thread_local, other.is_thread_local, "whether a variable refers to a thread-local one")?;
        }
        Ok(())
    }

    fn block(&mut self, our: u32, their: u32) -> Result<()> {
        if pair(&mut self.blocks, our, their).ok_or("another successor")? {
            self.order.push((our, their));
        }
        Ok(())
    }

    fn steps(&mut self, ours: &[Step], theirs: &[Step]) -> Result<()> {
        same(ours.len(), theirs.len(), "the steps of a place")?;
        for (our, their) in ours.iter().zip(theirs) {
            match (our, their) {
                (Step::Index(our), Step::Index(their)) => self.local(*our, *their)?,
                (Step::Field(our, one), Step::Field(their, other)) => {
                    same(our, their, "the steps of a place")?;
                    same(one, other, "the type of a field")?;
                }
                _ => same(our, their, "the steps of a place")?,
            }
        }
        Ok(())
    }

    fn place(&mut self, our: Place, their: Place) -> Result<()> {
        self.local(our.local, their.local)?;
        let (ours, theirs) = (self.ours, self.theirs);
        self.steps(ours.body.path(our), theirs.body.path(their))
    }

    fn operand(&mut self, our: Operand, their: Operand) -> Result<()> {
        match (our, their) {
            (Operand::Copy(our), Operand::Copy(their)) | (Operand::Move(our), Operand::Move(their)) => {
                self.place(our, their)
            }
            (Operand::Constant(our, one), Operand::Constant(their, other)) => {
                same(our, their, "a constant")?;
                self.may_be_written(one, other)
            }
            (Operand::Promoted(our), Operand::Promoted(their)) => {
                self.promoted.push((our, their));
                Ok(())
            }
            (Operand::Copy(_) | Operand::Move(_), Operand::Copy(_) | Operand::Move(_)) => Err("whether it moves"),
            _ => Err("another operand"),
        }
    }

    fn operands(&mut self, ours: Operands, theirs: Operands) -> Result<()> {
        let (ours, theirs) = (self.ours.body.operands(ours), self.theirs.body.operands(theirs));
        same(ours.len(), theirs.len(), "the number of operands")?;
        ours.iter().zip(theirs).try_for_each(|(our, their)| self.operand(*our, *their))
    }

    fn value(&mut self, our: Value, their: Value) -> Result<()> {
        match (our, their) {
            (Value::Use(our), Value::Use(their)) => self.operand(our, their),
            (Value::Repeat { operand: our, has_copies: one }, Value::Repeat { operand: their, has_copies: other }) => {
                same(one, other, "whether an array has copies of its element")?;
                self.operand(our, their)
            }
            (Value::Ref(one, our), Value::Ref(other, their)) => {
                same(one, other, "the kind of a borrow")?;
                self.place(our, their)
            }
            (Value::Raw(one, our), Value::Raw(other, their)) => {
                same(one, other, "the kind of a borrow")?;
                self.place(our, their)
            }
            (Value::Length(our), Value::Length(their)) | (Value::Discriminant(our), Value::Discriminant(their)) => {
                self.place(our, their)
            }
            (Value::Cast(one, our, from), Value::Cast(other, their, to)) => {
                same(one, other, "the kind of a cast")?;
                same(from, to, "the type of a cast")?;
                self.operand(our, their)
            }
            (Value::Compute(our), Value::Compute(their)) => self.operands(our, their),
            (
                Value::Aggregate { variant: our, field: one, operands: ours, written: here },
                Value::Aggregate { variant: their, field: other, operands: theirs, written: there },
            ) => {
                same(our, their, "the variant of a value")?;
                same(one, other, "the field of a union")?;
                self.may_be_written(here, there)?;
                self.operands(ours, theirs)
            }
            (Value::Closure { body: our, operands: ours }, Value::Closure { body: their, operands: theirs }) => {
                same(our, their, "another closure")?;
                self.operands(ours, theirs)
            }
            (Value::ThreadLocal, Value::ThreadLocal) => Ok(()),
            _ => Err("another kind of value"),
        }
    }

    fn ascription(&mut self, our: u32, their: u32) -> Result<()> {
        let (one, other) = (&self.ours.body, &self.theirs.body);
        let (our, their) = (one.ascriptions[our as usize], other.ascriptions[their as usize]);
        self.place(our.place, their.place)?;
        self.written(our.written, their.written)?;
        same(our.variance, their.variance, "how a written type is compared")?;
        let steps = |place: Place, first, len| Place { local: place.local, first, len };
        let (ours, theirs) = (steps(our.place, our.first, our.len), steps(their.place, their.first, their.len));
        // rustc does not say there what the type of a field is.
        let plain = |step: &Step| if let Step::Field(field, _) = *step { Step::Field(field, Ty(0)) } else { *step };
        let [ours, theirs] =
            [one.path(ours), other.path(theirs)].map(|path| path.iter().map(plain).collect::<Vec<_>>());
        self.steps(&ours, &theirs)
    }

    fn action(&mut self, our: (Action, u32), their: (Action, u32)) -> Result<()> {
        let is_switch = matches!(our.0, Action::Switch(_));
        match (our.0, their.0) {
            (Action::Assign(to, our), Action::Assign(at, their)) => {
                self.place(to, at)?;
                self.value(our, their)?;
            }
            (Action::Look(our), Action::Look(their)) | (Action::Mention(our), Action::Mention(their)) => {
                self.place(our, their)?;
            }
            (Action::StorageLive(our), Action::StorageLive(their))
            | (Action::StorageDead(our), Action::StorageDead(their)) => self.local(our, their)?,
            (Action::Ascribe(our), Action::Ascribe(their)) => self.ascription(our, their)?,
            (Action::Consume(our), Action::Consume(their)) | (Action::Switch(our), Action::Switch(their)) => {
                self.operand(our, their)?;
            }
            (Action::Nothing, Action::Nothing)
            | (Action::Return, Action::Return)
            | (Action::Resume, Action::Resume)
            | (Action::Dropped, Action::Dropped) => {}
            (Action::Yield { value: our, given: to }, Action::Yield { value: their, given: at }) => {
                self.operand(our, their)?;
                self.place(to, at)?;
            }
            (
                Action::Drop { place: our, is_replaced: one, has_way_out },
                Action::Drop { place: their, is_replaced: other, has_way_out: is_there_one },
            ) => {
                same(one, other, "whether something new follows a drop")?;
                same(has_way_out, is_there_one, "whether a coroutine can be dropped during a drop")?;
                self.place(our, their)?;
            }
            (
                Action::Call { callee: our, arguments: ours, destination: to, returns: one },
                Action::Call { callee: their, arguments: theirs, destination: at, returns: other },
            ) => {
                self.operand(our, their)?;
                self.operands(ours, theirs)?;
                self.place(to, at)?;
                same(one, other, "whether a call returns")?;
            }
            (Action::Assert(our), Action::Assert(their)) => self.operands(our, their)?,
            _ => return Err("another action"),
        }
        if is_switch { Ok(()) } else { same(our.1, their.1, "an operator, a reason or a kind of exit") }
    }

    fn actions(&mut self, our: usize, their: usize) -> std::result::Result<(), (&'static str, usize)> {
        let (ours, theirs) = (self.ours, self.theirs);
        let actions = |built: &Built, block: usize| {
            let points = &built.body.blocks[block].points;
            let points = points.start as usize..points.end as usize;
            let notes = built.notes[points.clone()].iter().copied();
            built.body.actions[points].iter().copied().zip(notes).collect::<Vec<_>>()
        };
        let (one, other) = (actions(ours, our), actions(theirs, their));
        for (n, (&our, &their)) in one.iter().zip(&other).enumerate() {
            self.action(our, their).map_err(|what| (what, n))?;
        }
        let last = one.len().min(other.len()) - 1;
        same(one.len(), other.len(), "the number of actions in a block").map_err(|what| (what, last))?;
        let (next, after) = (ours.body.successors(our), theirs.body.successors(their));
        same(next.len(), after.len(), "the number of successors").map_err(|what| (what, last))?;
        if let ((Action::Switch(_), one), (Action::Switch(_), other)) = (one[last], other[last]) {
            let values = |built: &'_ Built, first: u32| built.values[first as usize..][..next.len() - 1].to_vec();
            same(values(ours, one), values(theirs, other), "the values of a switch").map_err(|what| (what, last))?;
        }
        next.iter().zip(after).try_for_each(|(&our, &their)| self.block(our, their)).map_err(|what| (what, last))
    }

    /// Types that belong to variables come in the order of the variables, which have other numbers on the other side. If
    /// nothing uses a variable, only the number of its types counts.
    fn declared(&mut self) -> Result<()> {
        let (ours, theirs) = (self.ours, self.theirs);
        let mut rest: Vec<u32> = (0..theirs.body.declared).collect();
        for our in 0..ours.body.declared {
            let wanted = self.locals[0][ours.body.ascriptions[our as usize].place.local.0 as usize];
            let found = rest.iter().position(|&their| {
                let their = theirs.body.ascriptions[their as usize].place.local.0;
                wanted.map_or(self.locals[1][their as usize].is_none(), |wanted| wanted == their)
            });
            let their = rest.remove(found.ok_or("the types that are written for variables")?);
            if wanted.is_some() {
                self.ascription(our, their)?;
            }
        }
        same(rest.len(), 0, "the types that are written for variables")
    }
}
