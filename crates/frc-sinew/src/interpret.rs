//! Carries out bodies, one instruction after the other.
//!
//! This is the simplest implementation of Sinew and therefore its definition. Constants are computed with it, and what
//! the code generators make is compared with it.
//!
//! A [`Machine`] runs [concrete](crate::State::Concrete) bodies that the [verifier](crate::verify()) has accepted. What
//! lies outside of them is up to a [`World`]: which body a function has, where a static lies, and what a function does
//! that has no body. A run ends with what the function returns, with a panic, or with the reason why it cannot go on.
//! Undefined behaviour is always such a reason, and never a value.
//!
//! Where an operation leaves something open, this is what happens here:
//! - A NaN that is computed has always the same bits, and -0 is less than 0 where `min` may choose.
//! - An exchange that may fail without a reason does not.
//! - Threads take turns, always in the same order. A turn ends after a fixed number of instructions, or when a thread
//!   waits. So atomic operations are ordinary ones, a fence does nothing, and all threads see all writes in one order.
//!   Two threads that race for the same bytes have undefined behaviour, but **nobody notices that here**.
//! - Floats are computed in the order that is written down, also where any other is allowed.

pub mod floats;
pub mod ints;
pub mod memory;
mod values;

use std::borrow::Cow;
use std::collections::VecDeque;
use std::fmt;
use std::rc::Rc;

use crate::body::{Body, Cases, Convention, Edge, List, NONE, Panic, Pass, Signature, Slot, State, Value, mask};
use crate::ops::{Effect, Flags, Op};
use crate::types::{Scalar, Type};
use floats::{Float, To};
use ints::Int;
use memory::{Address, Error, Kind, Memory, Numbers, Object, Piece};
use values::{View, count};

pub type Result<T = ()> = std::result::Result<T, Stop>;

/// Why a run cannot go on.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Stop {
    /// The program did something to memory that it may not do.
    Memory(Error),
    /// Another kind of undefined behaviour.
    Undefined(&'static str),
    /// The program computes with bytes that have no value. This is undefined behaviour as well.
    NoValue,
    /// The program ended itself, as a crash does.
    Aborted,
    /// The program ended itself with this code.
    Exited(i32),
    /// It stopped for a debugger.
    Breakpoint,
    /// It took more steps than allowed.
    TooLong,
    /// More functions called each other than allowed.
    TooDeep,
    /// Every thread waits for another one.
    Stuck,
    /// The program needs something that nobody here knows. This says nothing about the program.
    Unknown(Cow<'static, str>),
}

impl Stop {
    /// Whether the program has undefined behaviour.
    pub fn is_undefined(&self) -> bool {
        match self {
            Stop::Memory(error) => !matches!(error, Error::HiddenNumber | Error::TooMuch),
            Stop::Undefined(_) | Stop::NoValue => true,
            Stop::Aborted | Stop::Exited(_) | Stop::Breakpoint => false,
            Stop::TooLong | Stop::TooDeep | Stop::Stuck | Stop::Unknown(_) => false,
        }
    }
}

impl From<Error> for Stop {
    fn from(error: Error) -> Stop {
        Stop::Memory(error)
    }
}

impl fmt::Display for Stop {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Stop::Memory(error) => error.fmt(f),
            Stop::Undefined(what) => f.write_str(what),
            Stop::NoValue => f.write_str("a computation with bytes that have no value"),
            Stop::Aborted => f.write_str("the program aborted"),
            Stop::Exited(code) => write!(f, "the program ended with code {code}"),
            Stop::Breakpoint => f.write_str("a breakpoint"),
            Stop::TooLong => f.write_str("the program takes too many steps"),
            Stop::TooDeep => f.write_str("too many functions call each other"),
            Stop::Stuck => f.write_str("every thread waits for another one"),
            Stop::Unknown(what) => write!(f, "unknown here: {what}"),
        }
    }
}

/// A reason with the place where it came up.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Failure {
    pub stop: Stop,
    /// Functions and the instructions in them, the innermost first. Not more than 64.
    pub calls: Vec<(u32, Value)>,
}

impl fmt::Display for Failure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.stop.fmt(f)?;
        self.calls.iter().try_for_each(|(function, at)| write!(f, "\n  in function {function} at %{}", at.0))
    }
}

impl std::error::Error for Failure {}

/// How a function ends.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum End {
    /// With these pieces of the result: one for a scalar, all lanes of a vector, all parts of a tuple.
    Returned(Vec<Piece>),
    /// With a panic, whose exception this is.
    Unwound(Piece),
}

/// A function that a thread has to call by itself, and no body does.
pub struct Work {
    pub function: Address,
    pub args: Vec<Piece>,
    /// Those of the arguments.
    pub types: Vec<Type>,
}

/// What a function without a body does.
pub enum Outcome {
    Ends(End),
    /// Nothing yet, because it waits for something. The world is asked the same again when the others had their turn.
    Waits,
    /// It returns `result`, and from now on there is another thread, which begins with this.
    Starts {
        result: Vec<Piece>,
        thread: u32,
        work: Work,
    },
}

/// What bodies refer to. A function is a number that the world gives out, and so is a thread. The first one is 0.
pub trait World {
    /// The body of a function. Without one, [`World::call`] is asked every time.
    fn body(&mut self, function: u32) -> Result<Option<Rc<Body>>>;

    /// The address of what an entry of [`Body::links`] stands for. This is asked once for each body. The address of a
    /// function has to come from [`Memory::function`], with its number.
    fn address(&mut self, function: u32, link: u32, memory: &mut Memory) -> Result<Address>;

    /// The address of a thread-local variable.
    fn thread_local(&mut self, _function: u32, link: u32, _memory: &mut Memory) -> Result<Address> {
        Err(Stop::Unknown(format!("thread-local variable {link}").into()))
    }

    /// Carries out a function that has no body.
    fn call(&mut self, function: u32, _args: &[Piece], _result: Type, _memory: &mut Memory) -> Result<Outcome> {
        Err(Stop::Unknown(format!("function {function} without a body").into()))
    }

    /// Carries out assembly that a link stands for.
    fn assembly(
        &mut self,
        _function: u32,
        link: u32,
        _args: &[Piece],
        _result: Type,
        _memory: &mut Memory,
    ) -> Result<Outcome> {
        Err(Stop::Unknown(format!("assembly {link}").into()))
    }

    /// Carries out an instruction of the processor.
    fn machine(&mut self, number: u32, _args: &[Piece], _result: Type) -> Result<Vec<Piece>> {
        Err(Stop::Unknown(format!("instruction {number} of the processor").into()))
    }

    /// The function without arguments that is called if a panic reaches a call in this one that
    /// [aborts](Flags::ABORTS) then.
    fn abort(&mut self, _function: u32) -> Option<u32> {
        None
    }

    /// Everything from now on is about this thread.
    fn turn(&mut self, _thread: u32) {}

    /// What the present thread still has to call, now that the function that it began with has ended, or what this
    /// function said the last time. With nothing, the thread is over.
    fn leaves(&mut self, _memory: &mut Memory) -> Result<Option<Work>> {
        Ok(None)
    }

    /// Lets time pass until one of the threads can go on, all of which wait. Returns `false` if that never happens.
    fn idle(&mut self) -> bool {
        false
    }
}

/// How many instructions a thread carries out before the next one has its turn.
const TURN: u64 = 1_000;

/// How much a run may use.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Limits {
    /// How many bytes there are at the same time.
    pub memory: u64,
    /// How many instructions are carried out.
    pub steps: u64,
    /// How many functions wait for each other.
    pub depth: usize,
}

/// A body, and what is computed once for all its calls.
struct Code {
    body: Rc<Body>,
    /// Where the pieces of each value begin among those of the frame.
    first: Vec<u32>,
    /// How many there are.
    pieces: u32,
    /// The arguments, with their types.
    params: Vec<(Type, Pass)>,
    /// What a caller gets, and how it has to call. Only a body with a signature knows.
    result: Option<Type>,
    convention: Option<Convention>,
    /// Whether a slot has no room before the program says so.
    waits: Vec<bool>,
}

impl Code {
    fn new(body: Rc<Body>) -> Result<Code> {
        if body.state != State::Concrete {
            return Err(Stop::Unknown("a body whose types have parameters".into()));
        }
        let mut pieces = 0;
        let mut first = Vec::with_capacity(body.insts.len());
        for inst in &body.insts {
            first.push(pieces);
            pieces += count(inst.ty) as u32;
        }
        let mut waits = vec![false; body.slots.len()];
        for inst in &body.insts {
            if inst.op == Op::Live {
                waits[inst.words[0] as usize] = true;
            }
        }
        let signature = body.signature.map(|signature| body.signature(signature));
        let (params, result, convention) = match signature {
            Some(signature) => (signature.params, Some(signature.result.0), Some(signature.convention)),
            None => {
                let begin = body.block(crate::Block(0)).map(|(_, inst)| inst).take_while(|inst| inst.op == Op::Param);
                (begin.map(|inst| (inst.ty, Pass::Plain)).collect(), None, None)
            }
        };
        Ok(Code { body, first, pieces, params, result, convention, waits })
    }
}

/// What a caller believes about the function that it calls. Without a signature, it only knows what it hands over.
#[derive(Default)]
struct Belief {
    params: Vec<Type>,
    result: Option<Type>,
    convention: Option<Convention>,
}

impl Belief {
    fn params(params: Vec<Type>) -> Belief {
        Belief { params, ..Belief::default() }
    }

    fn is_right(&self, code: &Code) -> bool {
        code.params.iter().map(|(ty, _)| ty).eq(&self.params)
            && self.result.is_none_or(|result| code.result.is_none_or(|is| is == result))
            && self.convention.is_none_or(|convention| code.convention.is_none_or(|is| is == convention))
    }
}

/// What is known about a function.
enum Function {
    Unasked,
    WithoutBody,
    Body { code: Rc<Code>, links: Vec<Option<Address>> },
}

/// A function that has begun.
struct Frame {
    code: Rc<Code>,
    function: u32,
    /// Where its pieces and its rooms begin.
    pieces: usize,
    rooms: usize,
    /// The next instruction.
    next: Value,
    /// What the cleanup hands on.
    exception: Option<Piece>,
    then: Then,
}

/// What happens after a function.
#[derive(Clone, Copy)]
enum Then {
    /// The caller goes on behind this instruction.
    Returns(Value),
    /// It was called by [`Op::Catch`].
    Tries(Value),
    /// It got the exception from there.
    Handles(Value),
    /// It says why the program ends.
    Aborts,
    /// The run ends.
    Ends,
    /// The thread ends.
    Leaves,
}

/// A call that has not begun yet.
struct Call {
    function: u32,
    args: Vec<Piece>,
    belief: Belief,
    then: Then,
}

/// What each thread has for itself. One without functions and without a call is over.
#[derive(Default)]
struct Thread {
    number: u32,
    frames: Vec<Frame>,
    pieces: Vec<Piece>,
    /// The objects of slots, as soon as somebody asks for them. Behind those of a frame stand the arguments that lie on
    /// the stack.
    rooms: Vec<Option<Object>>,
    /// What it tries at its next turn before it goes on.
    call: Option<Call>,
}

/// A program that runs.
pub struct Machine<W> {
    pub world: W,
    pub memory: Memory,
    limits: Limits,
    steps: u64,
    /// The number of steps at which the turn of the present thread ends, and that at which the run has to end.
    turn: u64,
    limit: u64,
    functions: Vec<Function>,
    thread: Thread,
    /// The one that has waited longest for its turn comes first.
    others: VecDeque<Thread>,
    /// How many threads in a row could not go on.
    idle: usize,
}

impl<W: World> Machine<W> {
    pub fn new(world: W, numbers: Numbers, limits: Limits) -> Machine<W> {
        Machine {
            world,
            memory: Memory::new(numbers, limits.memory),
            limits,
            steps: 0,
            turn: 0,
            limit: 0,
            functions: Vec::new(),
            thread: Thread::default(),
            others: VecDeque::new(),
            idle: 0,
        }
    }

    /// How many instructions were carried out so far.
    pub fn steps(&self) -> u64 {
        self.steps
    }

    /// Calls a function from outside, in the thread that had the last turn. The run ends with this function, or when a
    /// thread cannot go on, and then all functions of these two threads end. What was changed in memory stays. The other
    /// threads go on in the next run.
    pub fn run(&mut self, function: u32, args: &[Piece]) -> std::result::Result<End, Failure> {
        self.limit = self.steps.saturating_add(self.limits.steps);
        self.turn = self.limit.min(self.steps.saturating_add(TURN));
        self.idle = 0;
        let own = self.thread.number;
        let result = self.begin(function, args.to_vec()).and_then(|end| match end {
            Some(end) => Ok(end),
            None => self.go(),
        });
        result.map_err(|stop| {
            let number = self.thread.number;
            let failed = std::mem::replace(&mut self.thread, Thread { number, ..Thread::default() });
            let own = self.others.iter().position(|thread| thread.number == own).and_then(|at| self.others.remove(at));
            // The next instruction is set before one is carried out.
            let place = |frame: &Frame| (frame.function, Value(frame.next.0.saturating_sub(1)));
            let calls = failed.frames.iter().rev().take(64).map(place).collect();
            // Nobody returns from a function that calls `exit`, so its room stays for those threads that still use it.
            if !matches!(stop, Stop::Exited(_)) {
                for room in [Some(failed), own].into_iter().flatten().flat_map(|thread| thread.rooms).flatten() {
                    self.memory.sleep(room);
                }
            }
            Failure { stop, calls }
        })
    }

    fn begin(&mut self, function: u32, args: Vec<Piece>) -> Result<Option<End>> {
        let params = match self.code(function)? {
            Some(code) => code.params.iter().map(|(ty, _)| *ty).collect(),
            None => Vec::new(),
        };
        self.enter(function, args, Belief::params(params), Then::Ends)
    }

    fn go(&mut self) -> Result<End> {
        loop {
            let end = if self.steps == self.turn {
                self.next_turn()?
            } else {
                let frame = self.thread.frames.last_mut().expect("a thread ends with its last frame");
                let (code, at) = (Rc::clone(&frame.code), frame.next);
                frame.next = Value(at.0 + 1);
                self.steps += 1;
                self.step(&code, at)?
            };
            if let Some(end) = end {
                return Ok(end);
            }
        }
    }

    // -------------------------------------------------------------------------------- threads

    /// The next thread goes on, or finds out that it still has to wait.
    fn next_turn(&mut self) -> Result<Option<End>> {
        if self.steps == self.limit {
            // The report is about the instruction before the next one, and this one was not carried out.
            if let (None, Some(frame)) = (&self.thread.call, self.thread.frames.last_mut()) {
                frame.next.0 += 1;
            }
            return Err(Stop::TooLong);
        }
        if let Some(next) = self.others.pop_front() {
            let last = std::mem::replace(&mut self.thread, next);
            if last.call.is_some() || !last.frames.is_empty() {
                self.others.push_back(last);
            }
            self.world.turn(self.thread.number);
        }
        self.turn = self.limit.min(self.steps.saturating_add(TURN));
        let Some(Call { function, args, belief, then }) = self.thread.call.take() else {
            self.idle = 0;
            return Ok(None);
        };
        let end = self.enter(function, args, belief, then)?;
        if self.thread.call.is_none() {
            self.idle = 0;
            return Ok(end);
        }
        self.idle += 1;
        if self.idle > self.others.len() {
            self.idle = 0;
            if !self.world.idle() {
                return Err(Stop::Stuck);
            }
        }
        Ok(None)
    }

    /// The present thread has done all that it began with. It may still have something to call.
    fn leaves(&mut self) -> Result<Option<End>> {
        if let Some(Work { function, args, types }) = self.world.leaves(&mut self.memory)? {
            return self.call(function, args, Belief::params(types), Then::Leaves);
        }
        self.turn = self.steps;
        Ok(None)
    }

    // -------------------------------------------------------------------------------- functions

    fn code(&mut self, function: u32) -> Result<Option<Rc<Code>>> {
        let index = function as usize;
        if index >= self.functions.len() {
            self.functions.resize_with(index + 1, || Function::Unasked);
        }
        if let Function::Unasked = self.functions[index] {
            self.functions[index] = match self.world.body(function)? {
                None => Function::WithoutBody,
                Some(body) => Function::Body { links: vec![None; body.links.len()], code: Rc::new(Code::new(body)?) },
            };
        }
        Ok(match &self.functions[index] {
            Function::Body { code, .. } => Some(Rc::clone(code)),
            Function::Unasked | Function::WithoutBody => None,
        })
    }

    /// The address of a link in the present body.
    fn link(&mut self, link: u32) -> Result<Address> {
        let frame = self.thread.frames.last().expect("somebody asks");
        let Function::Body { code, links } = &mut self.functions[frame.function as usize] else {
            unreachable!("a frame has a body")
        };
        let known = &mut links[link as usize];
        if known.is_none() {
            *known = Some(self.world.address(frame.function, code.body.links[link as usize], &mut self.memory)?);
        }
        Ok(known.expect("set above"))
    }

    /// Calls a function by its address.
    fn call(&mut self, to: Address, args: Vec<Piece>, belief: Belief, then: Then) -> Result<Option<End>> {
        let function = self.memory.function_at(to).ok_or(Stop::Undefined("a call of something that is no function"))?;
        self.enter(function, args, belief, then)
    }

    /// Begins a function, or carries it out at once if it has no body.
    fn enter(&mut self, function: u32, args: Vec<Piece>, belief: Belief, then: Then) -> Result<Option<End>> {
        let Some(code) = self.code(function)? else {
            let result = belief.result.unwrap_or_default();
            let outcome = self.world.call(function, &args, result, &mut self.memory)?;
            if let Outcome::Waits = outcome {
                self.thread.call = Some(Call { function, args, belief, then });
                self.turn = self.steps;
                return Ok(None);
            }
            return self.follow(outcome, then);
        };
        let thread = &mut self.thread;
        if thread.frames.len() >= self.limits.depth {
            return Err(Stop::TooDeep);
        }
        if !belief.is_right(&code) || args.len() != belief.params.iter().map(|ty| count(*ty)).sum::<usize>() {
            return Err(Stop::Undefined("a call of a function as something that it is not"));
        }
        let (pieces, rooms) = (thread.pieces.len(), thread.rooms.len());
        thread.pieces.extend(args);
        // Nobody reads them before they are written.
        thread.pieces.resize(pieces + code.pieces as usize, Piece::number(0));
        thread.rooms.resize(rooms + code.body.slots.len(), None);
        let first = code.body.blocks[0].first;
        let frame = Frame { code, function, pieces, rooms, next: Value(first), exception: None, then };
        thread.frames.push(frame);
        self.take_from_stack()
    }

    /// Copies the arguments that the callee finds on its stack.
    fn take_from_stack(&mut self) -> Result<Option<End>> {
        let Thread { frames, pieces, rooms, .. } = &mut self.thread;
        let frame = frames.last().expect("just pushed");
        let mut at = frame.pieces;
        for (ty, pass) in &frame.code.params {
            if let Pass::Stack { size, align } = *pass {
                let (size, align) = (size.into(), align.into());
                let given = pieces[at].datum(Scalar::Address.bytes()).ok_or(Stop::NoValue)?.address();
                let copy = self.memory.allocate(size, align, Kind::Frame)?;
                rooms.push(copy.object);
                self.memory.copy(copy, given, size, true)?;
                pieces[at] = copy.into();
            }
            at += count(*ty);
        }
        Ok(None)
    }

    /// Ends the present function. Its room is gone.
    fn leave(&mut self) -> Then {
        let Thread { frames, pieces, rooms, .. } = &mut self.thread;
        let frame = frames.pop().expect("a function that has begun");
        for room in rooms.drain(frame.rooms..).flatten() {
            self.memory.sleep(room);
        }
        pieces.truncate(frame.pieces);
        frame.then
    }

    /// Goes on after a function without a body.
    fn follow(&mut self, outcome: Outcome, then: Then) -> Result<Option<End>> {
        match outcome {
            Outcome::Ends(End::Returned(pieces)) => self.returned(pieces, then),
            Outcome::Ends(End::Unwound(exception)) => self.unwind(exception, then),
            Outcome::Waits => Err(Stop::Unknown("assembly that waits".into())),
            Outcome::Starts { result, thread, work: Work { function, args, types } } => {
                let function = self.memory.function_at(function);
                let function = function.ok_or(Stop::Undefined("a thread that begins with something else than code"))?;
                let call = Call { function, args, belief: Belief::params(types), then: Then::Leaves };
                self.others.push_back(Thread { number: thread, call: Some(call), ..Thread::default() });
                self.returned(result, then)
            }
        }
    }

    /// Hands a result to the caller, whose frame is the present one.
    fn returned(&mut self, pieces: Vec<Piece>, then: Then) -> Result<Option<End>> {
        let (at, pieces) = match then {
            Then::Returns(at) => (at, pieces),
            Then::Tries(at) => (at, vec![Piece::number(0)]),
            Then::Handles(at) => (at, vec![Piece::number(1)]),
            Then::Aborts => return Err(Stop::Aborted),
            Then::Ends => return Ok(Some(End::Returned(pieces))),
            Then::Leaves => return self.leaves(),
        };
        let frame = self.thread.frames.last_mut().expect("the caller waits");
        let inst = frame.code.body.inst(at);
        let is_check = inst.op.row().effect == Effect::Checks;
        if is_check || inst.op != Op::Catch && inst.flags.has(Flags::NO_RETURN) {
            return Err(Stop::Undefined("a function returns that was said not to"));
        }
        if pieces.len() != count(inst.ty) {
            return Err(Stop::Undefined("a function gives another result than its caller expects"));
        }
        let first = frame.pieces + frame.code.first[at.index()] as usize;
        for (to, piece) in self.thread.pieces[first..].iter_mut().zip(pieces) {
            *to = piece;
        }
        frame.next = Value(at.0 + 1);
        Ok(None)
    }

    /// Goes on after a function that panicked. The present frame is that of its caller.
    fn unwind(&mut self, exception: Piece, mut then: Then) -> Result<Option<End>> {
        loop {
            let at = match then {
                Then::Returns(at) => at,
                Then::Tries(at) => {
                    let code = Rc::clone(&self.thread.frames.last().expect("the caller waits").code);
                    let view = self.view(&code, at);
                    let [_, data, handler, _] = view.inst().words;
                    let (data, handler) = (view.all(data)[0].clone(), view.address(handler, 0)?);
                    let belief = Belief::params(vec![Type::ADDRESS; 2]);
                    return self.call(handler, vec![data, exception], belief, Then::Handles(at));
                }
                Then::Handles(_) => return Err(Stop::Undefined("a panic in the function that gets the exception")),
                Then::Aborts => return Err(Stop::Aborted),
                Then::Ends => return Ok(Some(End::Unwound(exception))),
                Then::Leaves => return Err(Stop::Undefined("a panic that leaves the first function of a thread")),
            };
            let frame = self.thread.frames.last_mut().expect("the caller waits");
            let inst = frame.code.body.inst(at);
            match inst.flags.only(Flags::UNWIND) {
                Flags::LEAVES => then = self.leave(),
                Flags::CLEANS => {
                    let (code, [.., cold]) = (Rc::clone(&frame.code), inst.words);
                    frame.exception = Some(exception);
                    self.jump(&code, Edge(cold));
                    return Ok(None);
                }
                Flags::ABORTS => {
                    let function = frame.function;
                    let last = self.world.abort(function).ok_or(Stop::Aborted)?;
                    return self.enter(last, Vec::new(), Belief::default(), Then::Aborts);
                }
                _ => return Err(Stop::Undefined("a panic where it was said that there is none")),
            }
        }
    }

    // -------------------------------------------------------------------------------- inside a function

    fn view<'m>(&'m mut self, code: &'m Code, at: Value) -> View<'m> {
        let frame = self.thread.frames.last().expect("a function runs");
        let pieces = &mut self.thread.pieces[frame.pieces..frame.pieces + code.pieces as usize];
        View { memory: &mut self.memory, pieces, code, at }
    }

    fn jump(&mut self, code: &Code, edge: Edge) {
        let (to, args) = code.body.edge(edge);
        let view = self.view(code, Value(0));
        // All of them are read before the first is written, since a block can hand on its own arguments in another order.
        let args: Vec<_> = args.flat_map(|value| view.all(value.0)).cloned().collect();
        let begin = code.body.blocks[to.index()].first;
        // The arguments are the first instructions of a block, so their pieces stand in a row.
        let first = code.first[begin as usize] as usize;
        for (to, piece) in view.pieces[first..].iter_mut().zip(args) {
            *to = piece;
        }
        self.thread.frames.last_mut().expect("a function runs").next = Value(begin);
    }

    /// The object of a slot.
    fn room(&mut self, Slot(slot): Slot) -> Result<(Address, Object)> {
        let frame = self.thread.frames.last().expect("a function runs");
        let data = frame.code.body.slots[slot as usize];
        let place = frame.rooms + slot as usize;
        if let Some(object) = self.thread.rooms[place] {
            return Ok((self.memory.begin(object), object));
        }
        let at = self.memory.allocate(data.size, data.align, Kind::Frame)?;
        let object = at.object.expect("it was just made");
        if frame.code.waits[slot as usize] {
            self.memory.sleep(object);
        }
        self.thread.rooms[place] = Some(object);
        Ok((at, object))
    }

    /// Calls what a failed check calls. The place in the source comes last.
    fn fail(&mut self, code: &Code, at: Value, panic: u32, mut args: Vec<Piece>) -> Result<Option<End>> {
        let panic = code.body.panic(Panic(panic));
        let mut types: Vec<_> = args.iter().map(|_| Type::I64).collect();
        args.push(match panic.place {
            Some(link) => {
                let place = self.link(link.0)?;
                self.memory.offset(place, panic.offset.into(), false)?.into()
            }
            None => {
                let view = self.view(code, at);
                let last = view.body().block(crate::Block(0)).take_while(|(_, inst)| inst.op == Op::Param).last();
                view.all(last.expect("a function that knows its caller has an argument").0.0)[0].clone()
            }
        });
        types.push(Type::ADDRESS);
        let to = self.link(panic.function.0)?;
        self.call(to, args, Belief::params(types), Then::Returns(at))
    }

    /// The arguments of a call, and what its signature says.
    fn args(&mut self, code: &Code, at: Value) -> (Vec<Piece>, Belief) {
        let [_, args, signature, _] = code.body.inst(at).words;
        let signature = code.body.signature(Signature(signature));
        let belief = Belief {
            params: signature.params.iter().map(|(ty, _)| *ty).collect(),
            result: Some(signature.result.0),
            convention: Some(signature.convention),
        };
        (self.view(code, at).list(List(args)), belief)
    }

    /// Arithmetic that panics if the result does not fit.
    fn checked(&mut self, code: &Code, at: Value, f: fn(Int, u128, u128) -> (u128, bool)) -> Result<Option<End>> {
        let mut v = self.view(code, at);
        let [a, b, panic, _] = v.inst().words;
        let (result, lost) = f(v.plain_int(a), v.number(a, 0)?, v.number(b, 0)?);
        if lost {
            return self.fail(code, at, panic, Vec::new());
        }
        v.put_number(0, result);
        Ok(None)
    }

    /// The same for shifts.
    fn checked_shift(&mut self, code: &Code, at: Value, f: fn(Int, u128, u128) -> Result<u128>) -> Result<Option<End>> {
        let mut v = self.view(code, at);
        let [a, b, panic, _] = v.inst().words;
        let by = v.number(b, 0)?;
        if by >= u128::from(8 * v.lane(a).bytes()) {
            return self.fail(code, at, panic, Vec::new());
        }
        let result = f(v.plain_int(a), v.number(a, 0)?, by)?;
        v.put_number(0, result);
        Ok(None)
    }

    /// Carries out one instruction. The next one is that behind it, unless something else is set here.
    fn step(&mut self, code: &Code, at: Value) -> Result<Option<End>> {
        let inst = code.body.inst(at);
        let [a, b, c, d] = inst.words;
        let mut v = self.view(code, at);
        match inst.op {
            // Whoever comes to the block has set it.
            Op::Param => {}
            Op::Const => v.put_number(0, inst.bits()),
            Op::Undefined => v.each(|_, _| Ok(Piece::nothing()))?,
            Op::Tuple => {
                for (n, piece) in v.list(List(a)).into_iter().enumerate() {
                    v.put(n, piece);
                }
            }
            Op::Part => v.each(|v, _| Ok(v.all(a)[b as usize].clone()))?,

            Op::Slot => {
                let (address, _) = self.room(Slot(a))?;
                let address = self.memory.offset(address, i64::from(b as i32), false)?;
                self.view(code, at).put(0, address);
            }
            Op::Link => {
                let address = self.link(a)?;
                let address = self.memory.offset(address, inst.long(1), false)?;
                self.view(code, at).put(0, address);
            }
            Op::ThreadLocal => {
                let function = self.thread.frames.last().expect("a function runs").function;
                let link = code.body.links[a as usize];
                let address = self.world.thread_local(function, link, &mut self.memory)?;
                self.view(code, at).put(0, address);
            }
            Op::Offset => {
                let (by, in_bounds) = (inst.long(1), inst.flags.has(Flags::IN_BOUNDS));
                v.each(|v, n| Ok(v.memory.offset(v.address(a, n)?, by, in_bounds)?.into()))?;
            }
            Op::Index => {
                let in_bounds = inst.flags.has(Flags::IN_BOUNDS);
                v.each(|v, n| {
                    let by = i128::from(v.number(b, n)? as i64) * i128::from(c) + i128::from(d as i32);
                    if in_bounds && i64::try_from(by).is_err() {
                        return Err(Stop::Undefined("an offset that does not fit"));
                    }
                    Ok(v.memory.offset(v.address(a, n)?, by as i64, in_bounds)?.into())
                })?;
            }
            Op::Distance => {
                let distance = v.memory.distance(v.address(a, 0)?, v.address(b, 0)?)?;
                v.put_number(0, u128::from(distance as u64));
            }
            Op::MaskAddress => {
                let address = v.address(a, 0)?;
                let number = v.memory.number(address)? & v.number(b, 0)? as u64;
                v.put(0, Address { number, ..address });
            }
            Op::Entry => {
                let of = inst.ty.as_scalar().expect("an address or a number");
                let table = v.address(a, 0)?;
                v.memory.aligned(table, of.bytes())?;
                let entry = v.read(table, of, b as usize)?;
                v.put(0, entry);
            }
            Op::Number => v.each(|v, n| Ok(Piece::number(v.number(a, n)?)))?,
            Op::Expose => v.each(|v, n| {
                let address = v.address(a, n)?;
                Ok(Piece::number(v.memory.expose(address)?.into()))
            })?,
            Op::FromExposed => v.each(|v, n| Ok(v.memory.from_number(v.number(a, n)? as u64).into()))?,

            Op::Add => v.two_ints(Int::add)?,
            Op::Sub => v.two_ints(Int::sub)?,
            Op::Mul => v.two_ints(Int::mul)?,
            Op::Div => v.two_ints(Int::div)?,
            Op::Rem => v.two_ints(Int::rem)?,
            Op::And => v.bits(|a, b| a & b)?,
            Op::Or => v.bits(|a, b| a | b)?,
            Op::Xor => v.bits(|a, b| a ^ b)?,
            Op::Shl => v.two_ints(Int::shl)?,
            Op::Shr => v.two_ints(Int::shr)?,
            Op::Neg => v.one_int(|int, a| Ok(int.neg(a)))?,
            Op::Not => {
                let all = mask(v.lane(a));
                v.each(|v, n| Ok(Piece::number(v.number(a, n)? ^ all)))?;
            }
            Op::AddOver => v.over(Int::add_over)?,
            Op::SubOver => v.over(Int::sub_over)?,
            Op::MulOver => v.over(Int::mul_over)?,
            Op::AddLimited => v.two_ints(|int, a, b| Ok(int.add_limited(a, b)))?,
            Op::SubLimited => v.two_ints(|int, a, b| Ok(int.sub_limited(a, b)))?,
            Op::MulWide => {
                let numbers = [v.number(a, 0)?, v.number(b, 0)?, v.number(c, 0)?, v.number(d, 0)?];
                let (low, high) = v.int(a).mul_wide(numbers);
                v.put_number(0, low);
                v.put_number(1, high);
            }
            Op::MulCarryless => v.two_ints(|int, a, b| Ok(int.mul_carryless(a, b)))?,
            Op::Min => v.two_ints(|int, a, b| Ok(int.min(a, b)))?,
            Op::Max => v.two_ints(|int, a, b| Ok(int.max(a, b)))?,
            Op::RotateLeft => v.two_ints(|int, a, by| Ok(int.rotate_left(a, by)))?,
            Op::RotateRight => v.two_ints(|int, a, by| Ok(int.rotate_right(a, by)))?,
            Op::FunnelLeft => v.three_ints(Int::funnel_left)?,
            Op::FunnelRight => v.three_ints(Int::funnel_right)?,
            Op::CountOnes => v.one_int(|_, a| Ok(a.count_ones().into()))?,
            Op::LeadingZeros => v.one_int(Int::leading_zeros)?,
            Op::TrailingZeros => v.one_int(Int::trailing_zeros)?,
            Op::SwapBytes => v.one_int(|int, a| Ok(int.swap_bytes(a)))?,
            Op::ReverseBits => v.one_int(|int, a| Ok(int.reverse_bits(a)))?,

            Op::Eq => v.holds(|v, n| v.equal(n))?,
            Op::Ne => v.holds(|v, n| Ok(!v.equal(n)?))?,
            Op::Lt => v.holds(|v, n| Ok(v.order(n)?.is_lt()))?,
            Op::Le => v.holds(|v, n| Ok(v.order(n)?.is_le()))?,
            Op::Compare => {
                let order = v.order(0)? as i8;
                v.put_number(0, u128::from(order as u8));
            }
            Op::FloatEq => v.holds(|v, n| Ok(v.float_order(n)?.is_some_and(|order| order.is_eq())))?,
            Op::FloatNe => v.holds(|v, n| Ok(v.float_order(n)?.is_none_or(|order| order.is_ne())))?,
            Op::FloatLt => v.holds(|v, n| Ok(v.float_order(n)?.is_some_and(|order| order.is_lt())))?,
            Op::FloatLe => v.holds(|v, n| Ok(v.float_order(n)?.is_some_and(|order| order.is_le())))?,
            Op::Select => {
                let one = if v.ty(a) == Type::BOOL { Some(v.is_true(a)?) } else { None };
                v.each(|v, n| {
                    let yes = one.map_or_else(|| v.selects(a, n), Ok)?;
                    Ok(v.all(if yes { b } else { c })[n].clone())
                })?;
            }

            Op::FloatAdd => v.two_floats(Float::add)?,
            Op::FloatSub => v.two_floats(Float::sub)?,
            Op::FloatMul => v.two_floats(Float::mul)?,
            Op::FloatDiv => v.two_floats(Float::div)?,
            Op::FloatRem => v.two_floats(Float::rem)?,
            Op::FloatNeg => v.one_float(Float::neg)?,
            Op::FloatAbs => v.one_float(Float::abs)?,
            Op::CopySign => v.two_floats(Float::copy_sign)?,
            Op::Sqrt => v.one_float(Float::sqrt)?,
            Op::MulAdd | Op::MulAddRelaxed => v.floats([a, b, c], |float, [a, b, c]| float.mul_add(a, b, c))?,
            Op::FloatMin => v.two_floats(Float::min)?,
            Op::FloatMax => v.two_floats(Float::max)?,
            Op::FloatMinimum => v.two_floats(Float::minimum)?,
            Op::FloatMaximum => v.two_floats(Float::maximum)?,
            Op::Floor => v.one_float(|float, a| float.integral(a, To::Down))?,
            Op::Ceil => v.one_float(|float, a| float.integral(a, To::Up))?,
            Op::Trunc => v.one_float(|float, a| float.integral(a, To::Zero))?,
            Op::Round => v.one_float(|float, a| float.integral(a, To::Near))?,
            Op::RoundEven => v.one_float(|float, a| float.integral(a, To::Even))?,

            Op::Truncate => {
                let bits = inst.ty.lane().map_or(0, mask);
                v.each(|v, n| Ok(Piece::number(v.number(a, n)? & bits)))?;
            }
            Op::Extend => {
                let to = Int::new(inst.ty.lane().map_or(1, Scalar::bytes), false);
                let from = if v.lane(a) == Scalar::Bool { Int::new(1, false) } else { v.plain_int(a) };
                v.each(|v, n| Ok(Piece::number(from.extend(v.number(a, n)?, to))))?;
            }
            Op::IntToFloat => {
                let (int, float) = (v.plain_int(a), v.float(at.0));
                v.each(|v, n| {
                    let number = v.number(a, n)?;
                    let is_minus = int.is_minus(number);
                    let size = if is_minus { int.signed(number).unsigned_abs() } else { number };
                    Ok(Piece::number(float.from_int(is_minus, size)))
                })?;
            }
            Op::FloatToInt => {
                let (float, int) = (v.float(a), v.int(at.0));
                v.each(|v, n| Ok(Piece::number(int.nearest(float.to_int(v.number(a, n)?))?)))?;
            }
            Op::FloatToFloat => {
                let (from, to) = (v.float(a), v.float(at.0));
                v.each(|v, n| Ok(Piece::number(from.convert(v.number(a, n)?, to))))?;
            }
            Op::Bits => v.same_bits()?,

            Op::Load => {
                let from = v.further(v.address(a, 0)?, i64::from(b as i32))?;
                v.aligned(from, inst.ty)?;
                let of = inst.ty.lane().expect("a value that memory can hold");
                v.each(|v, n| v.read(from, of, n))?;
                if let Some(datum) = (d != NONE).then(|| v.all(at.0)[0].datum(of.bytes())).flatten() {
                    let range = code.body.range(crate::Range(d));
                    let number = Address { number: datum.bits as u64, object: datum.object };
                    let is_one = match of {
                        Scalar::Address => v.memory.is_one_of(number, range),
                        _ if range.0 <= range.1 => (range.0..=range.1).contains(&datum.bits),
                        _ => datum.bits >= range.0 || datum.bits <= range.1,
                    };
                    if !is_one {
                        return Err(Stop::Undefined("a value that its type does not have"));
                    }
                }
            }
            Op::Store => {
                let to = v.further(v.address(a, 0)?, i64::from(d as i32))?;
                v.aligned(to, v.ty(b))?;
                for n in 0..count(v.ty(b)) {
                    v.write(to, b, n)?;
                }
            }
            Op::Copy | Op::Move => {
                let (to, from, size) = v.two_places()?;
                v.memory.copy(to, from, size, inst.op == Op::Copy)?;
            }
            Op::Fill => {
                let to = v.address(a, 0)?;
                v.aligned(to, Type::NOTHING)?;
                let (byte, size) = (v.number(b, 0)? as u8, v.number(c, 0)? as u64);
                v.memory.fill(to, size, byte)?;
            }
            Op::CompareBytes => {
                let (one, other, size) = v.two_places()?;
                let order = v.memory.compare_bytes(one, other, size)? as i32;
                v.put_number(0, u128::from(order as u32));
            }
            Op::Prefetch => {}

            Op::AtomicLoad => {
                let from = v.address(a, 0)?;
                let there = v.atomic_read(from, inst.ty.as_scalar().expect("a scalar"))?;
                v.put(0, there);
            }
            Op::AtomicStore => {
                let (to, new) = (v.address(a, 0)?, v.datum(b, 0)?);
                let size = v.lane(b).bytes();
                v.memory.aligned(to, size)?;
                v.memory.write(to, size, new)?;
            }
            Op::AtomicSwap => {
                let old = v.exchange(|v, _| v.datum(b, 0))?;
                v.put(0, old);
            }
            Op::AtomicCompareSwap => {
                let mut is_same = false;
                let of = v.lane(b);
                let old = v.exchange(|v, old| {
                    let expected = v.datum(b, 0)?;
                    is_same = match of {
                        Scalar::Address => v.memory.equal(old.address(), expected.address())?,
                        _ => old.bits == expected.bits,
                    };
                    if is_same { v.datum(c, 0) } else { Ok(old) }
                })?;
                v.put(0, old);
                v.put_number(1, is_same.into());
            }
            Op::AtomicAdd => v.update(|int, a, b| int.add_over(a, b).0)?,
            Op::AtomicSub => v.update(|int, a, b| int.sub_over(a, b).0)?,
            Op::AtomicAnd => v.update(|_, a, b| a & b)?,
            Op::AtomicNand => v.update(|int, a, b| int.cut(!(a & b)))?,
            Op::AtomicOr => v.update(|_, a, b| a | b)?,
            Op::AtomicXor => v.update(|_, a, b| a ^ b)?,
            Op::AtomicMin => v.update(Int::min)?,
            Op::AtomicMax => v.update(Int::max)?,
            Op::Fence => {}

            Op::Live => {
                let (_, object) = self.room(Slot(a))?;
                self.memory.wake(object)?;
            }
            Op::Dead => {
                let (_, object) = self.room(Slot(a))?;
                self.memory.sleep(object);
            }

            Op::Check => {
                if v.is_true(a)? == inst.flags.has(Flags::NOT) {
                    return self.fail(code, at, b, Vec::new());
                }
            }
            Op::CheckIndex => {
                let (index, len) = (v.number(a, 0)?, v.number(b, 0)?);
                if index >= len {
                    return self.fail(code, at, c, vec![Piece::number(index), Piece::number(len)]);
                }
            }
            Op::CheckAligned => {
                let (address, align) = (v.address(a, 0)?, v.number(b, 0)? as u64);
                let is_aligned = match align.is_power_of_two() {
                    true => v.memory.aligned(address, align).is_ok(),
                    false => v.memory.number(address)?.is_multiple_of(align),
                };
                if !is_aligned {
                    let number = v.memory.number(address)?;
                    let args = [align, number].map(|number| Piece::number(number.into()));
                    return self.fail(code, at, c, args.to_vec());
                }
            }
            Op::CheckAdd => return self.checked(code, at, Int::add_over),
            Op::CheckSub => return self.checked(code, at, Int::sub_over),
            Op::CheckMul => return self.checked(code, at, Int::mul_over),
            Op::CheckShl => return self.checked_shift(code, at, Int::shl),
            Op::CheckShr => return self.checked_shift(code, at, Int::shr),

            Op::Call | Op::CallAddress => {
                let to = if inst.op == Op::Call { self.link(a)? } else { v.address(a, 0)? };
                let (args, belief) = self.args(code, at);
                return self.call(to, args, belief, Then::Returns(at));
            }
            Op::Assembly => {
                let args = v.list(List(b));
                let function = self.thread.frames.last().expect("a function runs").function;
                let link = code.body.links[a as usize];
                let outcome = self.world.assembly(function, link, &args, inst.ty, &mut self.memory)?;
                return self.follow(outcome, Then::Returns(at));
            }
            Op::Machine => {
                let args = v.list(List(b));
                let result = self.world.machine(a, &args, inst.ty)?;
                return self.returned(result, Then::Returns(at));
            }
            Op::Catch => {
                let (to, data) = (v.address(a, 0)?, v.all(b)[0].clone());
                return self.call(to, vec![data], Belief::params(vec![Type::ADDRESS]), Then::Tries(at));
            }

            Op::Assume => {
                if !v.is_true(a)? {
                    return Err(Stop::Undefined("something is false that was said to be true"));
                }
            }
            Op::Opaque => v.each(|v, n| Ok(v.all(a)[n].clone()))?,
            Op::Breakpoint => return Err(Stop::Breakpoint),
            // A loop that waits for another thread says so with this.
            Op::Pause => self.turn = self.steps,

            Op::Splat => v.each(|v, _| Ok(v.all(a)[0].clone()))?,
            Op::Lane => v.each(|v, _| Ok(v.all(a)[b as usize].clone()))?,
            Op::LaneAt => {
                let lane = v.chosen_lane(b, v.all(a).len() as u32)?;
                v.each(|v, _| Ok(v.all(a)[lane].clone()))?;
            }
            Op::SetLane => {
                v.each(|v, n| Ok(if n == c as usize { v.all(b)[0].clone() } else { v.all(a)[n].clone() }))?
            }
            Op::SetLaneAt => {
                let lane = v.chosen_lane(c, v.all(a).len() as u32)?;
                v.each(|v, n| Ok(if n == lane { v.all(b)[0].clone() } else { v.all(a)[n].clone() }))?;
            }
            Op::Shuffle => {
                let numbers = code.body.numbers(List(c));
                v.each(|v, n| {
                    let (lane, one) = (numbers[n] as usize, v.all(a));
                    Ok(one.get(lane).unwrap_or_else(|| &v.all(b)[lane - one.len()]).clone())
                })?;
            }
            Op::LaneBits => {
                let top = 8 * v.lane(a).bytes() - 1;
                let mut bits = 0;
                for n in 0..v.all(a).len() {
                    bits |= (v.number(a, n)? >> top & 1) << n;
                }
                v.put_number(0, bits);
            }
            Op::LanesOfBits => {
                let bits = v.number(a, 0)?;
                v.holds(|_, n| Ok(bits >> n & 1 == 1))?;
            }
            Op::ReduceAdd => v.reduce(|int, a, b| int.add_over(a, b).0)?,
            Op::ReduceMul => v.reduce(|int, a, b| int.mul_over(a, b).0)?,
            Op::ReduceAnd => v.reduce(|_, a, b| a & b)?,
            Op::ReduceOr => v.reduce(|_, a, b| a | b)?,
            Op::ReduceXor => v.reduce(|_, a, b| a ^ b)?,
            Op::ReduceMin => v.reduce(Int::min)?,
            Op::ReduceMax => v.reduce(Int::max)?,
            Op::ReduceFloatAdd => v.reduce_floats(Some(a), b, Float::add)?,
            Op::ReduceFloatMul => v.reduce_floats(Some(a), b, Float::mul)?,
            Op::ReduceFloatMin => v.reduce_floats(None, a, Float::min)?,
            Op::ReduceFloatMax => v.reduce_floats(None, a, Float::max)?,
            Op::LoadLanes => {
                let of = inst.ty.lane().expect("a vector");
                v.each(|v, n| {
                    if !v.selects(b, n)? {
                        return Ok(v.all(c)[n].clone());
                    }
                    let from = v.address(a, 0)?;
                    v.aligned(from, inst.ty)?;
                    v.read(from, of, n)
                })?;
            }
            Op::StoreLanes => {
                for n in 0..count(v.ty(b)) {
                    if v.selects(c, n)? {
                        let to = v.address(a, 0)?;
                        v.aligned(to, v.ty(b))?;
                        v.write(to, b, n)?;
                    }
                }
            }
            Op::Gather => {
                let of = inst.ty.lane().expect("a vector");
                v.each(|v, n| {
                    if !v.selects(b, n)? {
                        return Ok(v.all(c)[n].clone());
                    }
                    let from = v.address(a, n)?;
                    v.aligned(from, Type::scalar(of))?;
                    v.read(from, of, 0)
                })?;
            }
            Op::Scatter => {
                let of = v.lane(b);
                for n in 0..count(v.ty(b)) {
                    if v.selects(c, n)? {
                        let to = v.address(a, n)?;
                        v.aligned(to, Type::scalar(of))?;
                        let piece = v.all(b)[n].clone();
                        v.memory.write_piece(to, of.bytes(), &piece)?;
                    }
                }
            }

            Op::Jump => self.jump(code, Edge(a)),
            Op::Branch => {
                let edge = if v.is_true(a)? { b } else { c };
                self.jump(code, Edge(edge));
            }
            Op::Switch => {
                let on = v.number(a, 0)?;
                let case = code.body.cases(Cases(b)).find(|(number, _)| *number == on);
                self.jump(code, case.map_or(Edge(c), |(_, edge)| edge));
            }
            Op::Return => {
                let result = if a == NONE { Vec::new() } else { v.all(a).to_vec() };
                let then = self.leave();
                return self.returned(result, then);
            }
            Op::TailCall | Op::TailCallAddress => {
                let to = if inst.op == Op::TailCall { self.link(a)? } else { v.address(a, 0)? };
                let (args, belief) = self.args(code, at);
                let then = self.leave();
                return self.call(to, args, belief, then);
            }
            Op::Resume => {
                let frame = self.thread.frames.last_mut().expect("a function runs");
                let exception = frame.exception.take().expect("only an exception leads to a cleanup");
                let then = self.leave();
                return self.unwind(exception, then);
            }
            Op::Abort => return Err(Stop::Aborted),
            Op::Unreachable => return Err(Stop::Undefined("the program is where it was said never to be")),

            Op::Known
            | Op::SizeOf
            | Op::AlignOf
            | Op::NeedsDrop
            | Op::OffsetOf
            | Op::Build
            | Op::Field
            | Op::SetField
            | Op::Discriminant
            | Op::SetVariant
            | Op::FieldAddress
            | Op::ElementAddress
            | Op::Drop => unreachable!("`Code::new` turns bodies with parameters away"),
        }
        Ok(None)
    }
}

/// For worlds, whose functions get their arguments one by one.
impl Piece {
    /// A number of so many bytes, or an error if it has no value.
    pub fn as_number(&self, size: u64) -> Result<u128> {
        Ok(self.datum(size).ok_or(Stop::NoValue)?.bits)
    }

    pub fn as_address(&self) -> Result<Address> {
        Ok(self.datum(Scalar::Address.bytes()).ok_or(Stop::NoValue)?.address())
    }
}
