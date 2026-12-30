//! The code generator for dev builds: one pass from the bodies of an export to machine code.
//!
//! [`lower`] walks a body once and asks a [`machine::Machine`] for instructions, so both targets share all decisions about
//! Rust and only differ in how an addition or a call looks. There is no intermediate representation, no register
//! allocation and no scheduling. Every local lives in the frame.
//!
//! Functions that contain something without code here are left out as a whole and reported with the reason.
//!
//! [`sinew`] is the generator that will take its place. It starts from Sinew and keeps values in registers. No build uses
//! it yet.

pub mod a64;
pub mod convention;
pub mod debug;
pub mod intrinsics;
pub mod lower;
pub mod machine;
pub mod object;
pub mod program;
pub mod simd;
pub mod sinew;
pub mod unwind;
pub mod x64;

use a64::A64;
use convention::{Convention, Rules};
use debug::Debug;
use frc_export::InstId;
use lower::Buffers;
use machine::{Distance, Machine, Relocation, Skip, Symbol};
use object::{Extra, Target};
use program::Program;
use unwind::Frame;
use x64::X64;

/// The code of all functions of a crate.
#[derive(Default)]
pub struct Text {
    pub code: Vec<u8>,
    /// Their places count from the start of `code`.
    pub relocations: Vec<Relocation>,
    pub functions: Vec<Function>,
    pub skipped: Vec<(InstId, Skip)>,
    /// What a panic finds in the functions that it does not just leave.
    pub tables: Vec<u8>,
    /// What debuggers read, if the build asks for it.
    pub debug: Option<Debug>,
}

#[derive(Clone, Copy, Debug)]
pub struct Function {
    pub inst: InstId,
    pub frame: Frame,
}

/// The conventions of all calls in a program, in the order of its table.
pub fn conventions<M: Machine>(p: &Program<'_>) -> Vec<Convention> {
    let rules = Rules {
        ints: M::ARGS.len() as u8,
        floats: M::FLOAT_ARGS.len() as u8,
        result_address_is_argument: M::RESULT_ADDRESS.is_none(),
        whole_values: M::RESULT_ADDRESS.is_some(),
    };
    p.abis.iter().map(|abi| Convention::of(p, abi, rules)).collect()
}

/// The functions that rustc adds to a program: `main`, which starts the Rust runtime, and those that lead to the
/// allocator. If the object is `shared`, LLVM adds the latter, and also the former if it generates the main function.
fn extra<M: Machine>(p: &Program<'_>, text: &Text, shared: bool, machine: &mut M) -> machine::Result<Vec<Extra>> {
    let mut all = Vec::new();
    let is_left_out = |inst| text.skipped.iter().any(|(skipped, _)| *skipped == inst);
    if let Some(entry) = p.meta.entry.as_ref().filter(|entry| !(shared && is_left_out(entry.main))) {
        machine.start(0);
        machine.prologue()?;
        match entry.start {
            Some(start) => {
                machine.copy(M::ARGS[2], M::ARGS[1])?;
                machine.copy(M::ARGS[1], M::ARGS[0])?;
                machine.extend(M::ARGS[1], 4, true)?;
                machine.symbol(M::ARGS[0], Symbol::Function(entry.main), 0, Distance::Here)?;
                machine.constant(M::ARGS[3], entry.sigpipe.into())?;
                machine.call(Symbol::Function(start), None)?;
            }
            None => machine.call(Symbol::Function(entry.main), None)?,
        }
        machine.epilogue()?;
        machine.finish()?;
        all.push(added("main", machine));
    }
    for shim in p.meta.shims.iter().filter(|_| !shared) {
        machine.start(0);
        machine.prologue()?;
        if let Some(to) = shim.to {
            machine.call(Symbol::Named(to), None)?;
        }
        machine.epilogue()?;
        machine.finish()?;
        all.push(added(p.str(shim.symbol), machine));
    }
    Ok(all)
}

/// The object file with everything that this crate defines, except for the functions in [`Text::skipped`]. LLVM generates
/// those if `may_share` says so for the text.
pub fn object(p: &Program<'_>, may_share: impl Fn(&Text) -> bool) -> Result<(Text, Vec<u8>), String> {
    fn with<M: Machine + Default>(
        p: &Program<'_>,
        target: Target,
        may_share: impl Fn(&Text) -> bool,
    ) -> Result<(Text, Vec<u8>), String> {
        let mut text = generate(p, &conventions::<M>(p), &mut M::default(), p.here());
        let shared = may_share(&text);
        let extra = extra(p, &text, shared, &mut M::default()).map_err(|why| why.0)?;
        let object = object::write(p, target, &mut text, &extra, shared).map_err(|why| why.to_string())?;
        Ok((text, object))
    }
    let triple = p.str(p.meta.target);
    match Target::of(triple) {
        Some(target @ Target::X64) => with::<X64>(p, target, may_share),
        Some(target @ Target::A64) => with::<A64>(p, target, may_share),
        None => Err(format!("no code for {triple}")),
    }
}

fn added<M: Machine>(symbol: &str, machine: &M) -> Extra {
    let (code, relocations) = (machine.code().to_vec(), machine.relocations().to_vec());
    Extra { symbol: symbol.to_string(), code, relocations, above: machine.above() }
}

/// Generates the code of the given instances.
pub fn generate<'p, M: Machine>(
    p: &'p Program<'p>,
    conventions: &'p [Convention],
    machine: &mut M,
    instances: impl IntoIterator<Item = InstId>,
) -> Text {
    let mut text = Text { debug: p.meta.debug.as_ref().map(|about| Debug::new(p, about)), ..Text::default() };
    let mut buffers = Buffers::default();
    for inst in instances {
        match lower::function(p, machine, conventions, &mut buffers, inst) {
            Ok(()) => {
                let start = text.code.len().next_multiple_of(16);
                text.code.resize(start, M::FILLER);
                text.code.extend_from_slice(machine.code());
                let start = start as u32;
                let moved = machine.relocations().iter().map(|one| Relocation { at: one.at + start, ..*one });
                text.relocations.extend(moved);
                let table = buffers.table(&mut text.tables);
                let size = machine.code().len() as u32;
                let frame = Frame { start, size, above: machine.above(), table };
                if let Some(debug) = &mut text.debug {
                    debug.function(p, inst, &frame, &buffers.rows);
                }
                text.functions.push(Function { inst, frame });
            }
            Err(why) => text.skipped.push((inst, why)),
        }
    }
    text
}
