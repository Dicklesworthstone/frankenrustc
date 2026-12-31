//! A small world for the interpreter: some bodies, a few functions without one, and a few statics.

use std::collections::HashMap;
use std::rc::Rc;

use frc_sinew::interpret::memory::{Address, Kind, Memory, Numbers, Piece};
use frc_sinew::interpret::{End, Limits, Machine, Outcome, Result, Stop, Work, World};
use frc_sinew::*;

/// Notes what it gets, and returns zeros.
pub const NOTES: u32 = 100;
/// Notes what it gets, and panics.
pub const PANICS: u32 = 101;
/// Starts a thread with the function whose address it gets, and hands it the number behind it.
pub const STARTS: u32 = 102;
/// Waits until the address that it gets holds something else than zero, and returns that.
pub const WAITS: u32 = 103;
/// Waits until it is that late. Every time when all threads wait, it gets later by one.
pub const SLEEPS: u32 = 104;
/// Ends the program with code 3.
pub const EXITS: u32 = 105;
/// Ends the program because a panic must not go on.
pub const ENDS: u32 = 106;
/// The first of the functions whose signatures are in [`Few::called`]. They note what they get, with the bytes of copies
/// on the stack in place of their addresses, and give back [`ANSWERS`].
pub const CALLED: u32 = 1000;
/// The first of the same functions once more. These panic instead of coming back if [`Few::throws`] says so.
pub const THROWS: u32 = 2000;
/// And once more. These always panic.
pub const ALWAYS: u32 = 3000;
/// Two integers and two floats, for results as in registers. Their lowest bytes make a `bool`, and none is a NaN.
pub const ANSWERS: [u64; 4] =
    [0x8123_4567_89ab_cd01, 0x7edc_ba98_f654_3200, 0x4009_21fb_c049_0fdb, 0xc005_bf0a_402d_f854];
/// What the panic hands on. No object has this address.
pub const EXCEPTION: u128 = 0x77;

/// 16 bytes from 1 to 16, which never change.
pub const FIXED: u32 = 200;
/// 64 bytes that are zero, for programs to write to.
pub const ROOM: u32 = 201;
/// 16 bytes without a value.
pub const EMPTY: u32 = 202;
/// The address of function 1, the number 5, and the address of [`FIXED`].
pub const TABLE: u32 = 203;

/// Which of the signatures in [`Few::called`] a function has, and whether it panics: 0 for never, 1 for sometimes and 2 for
/// always.
pub fn known(function: u32) -> Option<(usize, u64)> {
    let (first, panics) = [(ALWAYS, 2), (THROWS, 1), (CALLED, 0)].into_iter().find(|(first, _)| function >= *first)?;
    Some(((function - first) as usize, panics))
}

/// Carries out assembly without a result, from its link and its operands.
pub type CarryOut = fn(u32, &[Piece], &mut Memory) -> Result;

/// Bodies call each other by their places in the list.
#[derive(Default)]
pub struct Few {
    pub bodies: Vec<Rc<Body>>,
    /// What the functions without a body got, one call after the other.
    pub noted: Vec<(u32, Vec<Piece>)>,
    /// The signatures of the functions from [`CALLED`] on.
    pub called: Vec<SignatureData>,
    /// For each call of these functions, from the highest bit on, whether it panics if it can. After 64 of them it starts
    /// again.
    pub throws: u64,
    /// What to call when a panic must not go on.
    pub last: Option<u32>,
    /// What each thread calls at its end, with a number. The last one comes first.
    pub ends: Vec<(u32, u128)>,
    /// If there is none, assembly does the same as the function behind its link.
    pub assembly: Option<CarryOut>,
    pub time: u128,
    /// The latest time that anybody has waited for.
    until: u128,
    /// How many threads were started, and which one has its turn.
    threads: u32,
    present: u32,
    /// Which of its functions at the end each thread calls next.
    left: HashMap<u32, usize>,
    known: HashMap<u32, Address>,
}

impl World for Few {
    fn body(&mut self, function: u32) -> Result<Option<Rc<Body>>> {
        Ok(self.bodies.get(function as usize).cloned())
    }

    fn address(&mut self, _: u32, link: u32, memory: &mut Memory) -> Result<Address> {
        if let Some(known) = self.known.get(&link) {
            return Ok(*known);
        }
        let at = match link {
            FIXED => {
                let at = memory.allocate(16, 16, Kind::Static)?;
                memory.write_bytes(at, &std::array::from_fn::<u8, 16, _>(|n| n as u8 + 1))?;
                memory.seal(at.object.expect("it was just made"));
                at
            }
            ROOM => {
                let at = memory.allocate(64, 16, Kind::Static)?;
                memory.fill(at, 64, 0)?;
                at
            }
            EMPTY => memory.allocate(16, 16, Kind::Static)?,
            TABLE => {
                let at = memory.allocate(24, 8, Kind::Static)?;
                let entries =
                    [self.address(0, 1, memory)?.into(), Piece::number(5), self.address(0, FIXED, memory)?.into()];
                for (n, entry) in entries.iter().enumerate() {
                    memory.write_piece(memory.offset(at, 8 * n as i64, true)?, 8, entry)?;
                }
                at
            }
            function => memory.function(function, 16)?,
        };
        self.known.insert(link, at);
        Ok(at)
    }

    fn thread_local(&mut self, function: u32, link: u32, memory: &mut Memory) -> Result<Address> {
        self.address(function, link, memory)
    }

    fn call(&mut self, function: u32, args: &[Piece], result: Type, memory: &mut Memory) -> Result<Outcome> {
        let returns = |pieces| Ok(Outcome::Ends(End::Returned(pieces)));
        match function {
            NOTES => {
                self.noted.push((function, args.to_vec()));
                returns(zeros(result))
            }
            PANICS => {
                self.noted.push((function, args.to_vec()));
                Ok(Outcome::Ends(End::Unwound(Piece::number(EXCEPTION))))
            }
            STARTS => {
                self.threads += 1;
                let work =
                    Work { function: args[0].as_address()?, args: vec![args[1].clone()], types: vec![Type::I64] };
                Ok(Outcome::Starts { result: vec![Piece::number(self.threads.into())], thread: self.threads, work })
            }
            WAITS => {
                let piece = memory.read_piece(args[0].as_address()?, 8)?;
                if piece.as_number(8)? == 0 { Ok(Outcome::Waits) } else { returns(vec![piece]) }
            }
            SLEEPS => {
                let until = args[0].as_number(8)?;
                self.until = self.until.max(until);
                if self.time < until { Ok(Outcome::Waits) } else { returns(zeros(result)) }
            }
            EXITS => Err(Stop::Exited(3)),
            ENDS => Err(Stop::Aborted),
            _ => {
                let found = known(function).and_then(|(n, panics)| Some((self.called.get(n)?, panics)));
                let (signature, panics) = found.ok_or(Stop::Unknown(format!("function {function}").into()))?;
                let mut seen = Vec::new();
                for ((_, pass), arg) in signature.params.iter().zip(args) {
                    let Pass::Stack { size, .. } = *pass else {
                        seen.push(arg.clone());
                        continue;
                    };
                    let from = arg.as_address()?;
                    for at in (0..size).step_by(8) {
                        let word = memory.offset(from, at.into(), true)?;
                        seen.push(memory.read_piece(word, (size - at).min(8).into())?);
                    }
                }
                self.noted.push((function, seen));
                self.throws = self.throws.rotate_left(1);
                if panics + (self.throws & 1) >= 2 {
                    return Ok(Outcome::Ends(End::Unwound(Piece::number(EXCEPTION))));
                }
                returns(answers(result))
            }
        }
    }

    fn assembly(&mut self, _: u32, link: u32, args: &[Piece], result: Type, memory: &mut Memory) -> Result<Outcome> {
        let Some(carry_out) = self.assembly else { return self.call(link, args, result, memory) };
        carry_out(link, args, memory)?;
        Ok(Outcome::Ends(End::Returned(Vec::new())))
    }

    /// Gives back what it gets.
    fn machine(&mut self, _: u32, args: &[Piece], _: Type) -> Result<Vec<Piece>> {
        Ok(args.to_vec())
    }

    fn abort(&mut self, _: u32) -> Option<u32> {
        self.last
    }

    fn turn(&mut self, thread: u32) {
        self.present = thread;
    }

    fn leaves(&mut self, memory: &mut Memory) -> Result<Option<Work>> {
        let left = self.left.entry(self.present).or_insert(self.ends.len());
        if *left == 0 {
            return Ok(None);
        }
        *left -= 1;
        let (function, arg) = self.ends[*left];
        let function = self.address(0, function, memory)?;
        Ok(Some(Work { function, args: vec![Piece::number(arg)], types: vec![Type::I64] }))
    }

    fn idle(&mut self) -> bool {
        self.time += 1;
        self.time <= self.until
    }
}

fn zeros(ty: Type) -> Vec<Piece> {
    let count = match ty.kind() {
        frc_sinew::Kind::Nothing => 0,
        frc_sinew::Kind::Scalar(_) | frc_sinew::Kind::Generic(_) => 1,
        frc_sinew::Kind::Vector { lanes, .. } => lanes,
        frc_sinew::Kind::Tuple { parts } => parts,
    };
    (0..count).map(|_| Piece::number(0)).collect()
}

/// The parts of a result as registers with [`ANSWERS`] have them.
fn answers(ty: Type) -> Vec<Piece> {
    let parts: Vec<Scalar> = match ty.kind() {
        frc_sinew::Kind::Tuple { parts } => (0..parts).filter_map(|n| ty.part(n)).filter_map(Type::as_scalar).collect(),
        _ => ty.as_scalar().into_iter().collect(),
    };
    let (mut ints, mut floats) = (ANSWERS[..2].iter(), ANSWERS[2..].iter());
    let mut next =
        |is_float: bool| u128::from(*if is_float { floats.next() } else { ints.next() }.expect("two of each"));
    let number = |of: Scalar| {
        let low = next(of.is_float());
        Piece::number(if of == Scalar::I128 { low | next(false) << 64 } else { low & mask(of) })
    };
    parts.into_iter().map(number).collect()
}

pub const LIMITS: Limits = Limits { memory: 1 << 20, steps: 100_000, depth: 100 };

/// A machine with these bodies, all of which are sound.
pub fn machine(bodies: impl IntoIterator<Item = Body>, numbers: Numbers) -> Machine<Few> {
    let sound = |body: Body| {
        if let Err(flaw) = verify(&body) {
            panic!("{flaw} in\n{}", print(&body, &Numbered)); // ubs:ignore - a test fails here
        }
        Rc::new(body)
    };
    let world = Few { bodies: bodies.into_iter().map(sound).collect(), ..Few::default() };
    Machine::new(world, numbers, LIMITS)
}
