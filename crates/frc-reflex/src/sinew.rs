//! From Sinew to machine code, in two walks over a body.
//!
//! The first one, [`plan`], finds the loops and where each value is needed last. The second one, [`walk`], writes code
//! from top to bottom and keeps values in registers as long as there are any. What each operation looks like is up to the
//! target, so far only x86-64.
//!
//! Operations on vectors that the target does not have are taken apart before. An operation without code here stops the
//! function with its name. Nothing is ever guessed.

pub mod functions;
mod plan;
mod walk;
mod x64;

use frc_sinew::assembly::Assembly;
use frc_sinew::{Body, Link, by_lane};

use crate::machine::{Distance, Relocation, Result, Symbol};
use crate::unwind::{Call, Saved};

/// What the links of a body lead to.
pub trait Links {
    fn link(&self, link: Link) -> (Symbol, Distance);

    /// The same for a variable that each thread has for itself.
    fn thread_local(&self, link: Link) -> (Symbol, Distance);

    /// The function that ends the program if a call unwinds that [must not](frc_sinew::ops::Flags::ABORTS).
    fn abort(&self) -> Option<Symbol>;

    /// What the link of an [assembly](frc_sinew::ops::Op::Assembly) stands for.
    fn assembly(&self, link: Link) -> Option<&Assembly>;
}

/// The code of a function.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Code {
    pub bytes: Vec<u8>,
    pub relocations: Vec<Relocation>,
    /// How many bytes the function takes on the stack, without the return address and the frame pointer.
    pub frame: u32,
    /// The registers of the caller that it uses, besides the frame pointer.
    pub saved: Option<Saved>,
    /// Where the code comes from, in the order of the code: from which byte on, and [`Inst::at`](frc_sinew::Inst::at).
    pub places: Vec<(u32, u32)>,
    /// The calls that may unwind, in the order of the code.
    pub calls: Vec<Call>,
}

/// Writes functions one after the other, and keeps the memory that it takes for the next one.
#[derive(Default)]
pub struct Generator {
    plan: plan::Plan,
}

impl Generator {
    /// The code of a body for x86-64. The verifier must have found nothing wrong with it.
    pub fn x64(&mut self, body: &Body, links: &dyn Links) -> Result<Code> {
        self.x64_of(body, links, x64::ALL)
    }

    /// The same with only some of the registers, by their numbers: those for integers from 0, those for floats from 32.
    /// Tests use this to find out what happens when there are too few.
    pub fn x64_with(&mut self, body: &Body, links: &dyn Links, registers: &[u8]) -> Result<Code> {
        let allowed = registers.iter().fold(0, |set, register| set | walk::bit(*register));
        self.x64_of(body, links, allowed & x64::ALL)
    }

    fn x64_of(&mut self, body: &Body, links: &dyn Links, registers: walk::Set) -> Result<Code> {
        let by_lane = by_lane(body, x64::keeps);
        x64::function(by_lane.as_ref().unwrap_or(body), &mut self.plan, links, registers)
    }
}
