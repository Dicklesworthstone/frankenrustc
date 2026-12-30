//! A small world for the interpreter: some bodies, a few functions without one, and a few statics.

use std::collections::HashMap;
use std::rc::Rc;

use frc_sinew::interpret::memory::{Address, Kind, Memory, Numbers, Piece};
use frc_sinew::interpret::{End, Limits, Machine, Outcome, Result, Stop, World};
use frc_sinew::*;

/// Notes what it gets, and returns zeros.
pub const NOTES: u32 = 100;
/// Notes what it gets, and panics.
pub const PANICS: u32 = 101;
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

/// Bodies call each other by their places in the list.
#[derive(Default)]
pub struct Few {
    pub bodies: Vec<Rc<Body>>,
    /// What the functions without a body got, one call after the other.
    pub noted: Vec<(u32, Vec<Piece>)>,
    /// What to call when a panic must not go on.
    pub last: Option<u32>,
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

    fn call(&mut self, function: u32, args: &[Piece], result: Type, _: &mut Memory) -> Result<Outcome> {
        self.noted.push((function, args.to_vec()));
        match function {
            NOTES => Ok(Outcome::Ends(End::Returned(zeros(result)))),
            PANICS => Ok(Outcome::Ends(End::Unwound(Piece::number(EXCEPTION)))),
            _ => Err(Stop::Unknown(format!("function {function}").into())),
        }
    }

    /// Does the same as the function behind the link.
    fn assembly(&mut self, _: u32, link: u32, args: &[Piece], result: Type, memory: &mut Memory) -> Result<Outcome> {
        self.call(link, args, result, memory)
    }

    /// Gives back what it gets.
    fn machine(&mut self, _: u32, args: &[Piece], _: Type) -> Result<Vec<Piece>> {
        Ok(args.to_vec())
    }

    fn abort(&mut self, _: u32) -> Option<u32> {
        self.last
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

pub const LIMITS: Limits = Limits { memory: 1 << 20, steps: 100_000, depth: 100 };

/// A machine with these bodies, all of which are sound.
pub fn machine(bodies: impl IntoIterator<Item = Body>, numbers: Numbers) -> Machine<Few> {
    let sound = |body: Body| {
        if let Err(flaw) = verify(&body) {
            panic!("{flaw} in\n{}", print(&body, &Numbered));
        }
        Rc::new(body)
    };
    let world = Few { bodies: bodies.into_iter().map(sound).collect(), ..Few::default() };
    Machine::new(world, numbers, LIMITS)
}
