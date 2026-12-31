//! The code generator for dev builds: one pass from the bodies of an export to machine code.
//!
//! [`lower`] walks a body once and asks a [`machine::Machine`] for instructions, so both targets share all decisions about
//! Rust and only differ in how an addition or a call looks. There is no intermediate representation, no register
//! allocation and no scheduling. Every local lives in the frame.
//!
//! Functions that contain something without code here are left out as a whole and reported with the reason.
//!
//! [`sinew`] is the generator that will take its place. It starts from Sinew and keeps values in registers. Whoever asks
//! for it gets no code from the first one.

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

use std::collections::HashSet;

use a64::A64;
use convention::{Convention, Rules};
use debug::{Debug, Row};
use frc_export::{DefId, InstId};
use lower::Buffers;
use machine::{Distance, Machine, Relocation, Symbol};
use object::{Extra, Target};
use program::Program;
use sinew::Code;
use sinew::functions::{Functions, Why};
use unwind::Frame;
use x64::X64;

/// Whether a function has to be in a section of its own, and not with all others.
fn is_apart(p: &Program<'_>, inst: InstId) -> bool {
    p.instances[inst.index()].attributes.section.is_some()
}

/// The code of all functions of a crate.
#[derive(Default)]
pub struct Text {
    /// Functions with a section of their own come last.
    pub code: Vec<u8>,
    /// What the function with the largest alignment needs. For most of them 16 is enough.
    pub align: u64,
    /// Their places count from the start of `code`.
    pub relocations: Vec<Relocation>,
    pub functions: Vec<Function>,
    /// Functions without code.
    pub skipped: Vec<(InstId, Why)>,
    /// What a panic finds in the functions that it does not just leave.
    pub tables: Vec<u8>,
    /// What debuggers read, if the build asks for it.
    pub debug: Option<Debug>,
}

impl Text {
    /// Adds the code of a function, whose frame does not know yet where that is. What is between two functions is filled
    /// with this byte.
    fn add(
        &mut self,
        p: &Program<'_>,
        mut one: Function,
        code: &[u8],
        relocations: &[Relocation],
        rows: &[Row],
        filler: u8,
    ) {
        let align = p.instances[one.inst.index()].attributes.align.unwrap_or(1).max(16);
        self.align = self.align.max(align);
        let start = self.code.len().next_multiple_of(align as usize);
        self.code.resize(start, filler);
        self.code.extend_from_slice(code);
        let start = start as u32;
        self.relocations.extend(relocations.iter().map(|one| Relocation { at: one.at + start, ..*one }));
        (one.frame.start, one.frame.size) = (start, code.len() as u32);
        if let Some(debug) = &mut self.debug {
            debug.function(p, one.inst, &one.frame, rows);
        }
        self.functions.push(one);
    }

    /// Adds a function that comes from [`sinew`].
    fn take(&mut self, p: &Program<'_>, inst: InstId, code: &Code, rows: &[Row]) {
        let table = code.calls.iter().any(|call| call.pad.is_some()).then(|| {
            let start = self.tables.len() as u32;
            unwind::calls(code.calls.iter().copied(), &mut self.tables);
            start
        });
        let one = Function { inst, frame: Frame { saved: code.saved, table, ..Frame::default() } };
        self.add(p, one, &code.bytes, &code.relocations, rows, X64::FILLER);
    }
}

/// A function that [`Functions`] has made, and where its code comes from.
pub struct Made {
    pub inst: InstId,
    pub code: Code,
    pub rows: Vec<Row>,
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
/// those if `may_share` says so for the text. With `by_sinew` the code comes from [`sinew`].
pub fn object<'p>(
    p: &'p Program<'p>,
    by_sinew: bool,
    may_share: impl Fn(&Text) -> bool,
) -> Result<(Text, Vec<u8>), String> {
    fn with<'p, M: Machine + Default>(
        p: &'p Program<'p>,
        by_sinew: bool,
        target: Target,
        may_share: impl Fn(&Text) -> bool,
    ) -> Result<(Text, Vec<u8>), String> {
        let mut sinew = by_sinew.then(|| Functions::new(p));
        let mut text = generate(p, &conventions::<M>(p), &mut M::default(), sinew.as_mut(), p.here());
        let shared = may_share(&text);
        let extra = extra(p, &text, shared, &mut M::default()).map_err(|why| why.0)?;
        let object = object::write(p, target, &mut text, &extra, shared, None).map_err(|why| why.to_string())?;
        Ok((text, object))
    }
    let triple = p.str(p.meta.target);
    match Target::of(triple) {
        Some(target @ Target::X64) => with::<X64>(p, by_sinew, target, may_share),
        Some(Target::A64) if by_sinew => Err(format!("no code from Sinew for {triple}")),
        Some(target @ Target::A64) => with::<A64>(p, false, target, may_share),
        None => Err(format!("no code for {triple}")),
    }
}

/// The object file for a part of a crate, from functions that are finished: for whoever knows what a program needs. Other
/// objects of the program can use all of it, also what the crate would keep for itself. So of the crates that have the
/// same function, only one has to bring it. With the crate of `main` comes what `rustc` adds to a program.
pub fn part<'p>(p: &'p Program<'p>, functions: &[Made], statics: &HashSet<DefId>) -> Result<Vec<u8>, String> {
    let mut text = Text { debug: p.meta.debug.as_ref().map(|about| Debug::new(p, about)), ..Text::default() };
    let (apart, others): (Vec<&Made>, Vec<&Made>) = functions.iter().partition(|one| is_apart(p, one.inst));
    others.into_iter().chain(apart).for_each(|one| text.take(p, one.inst, &one.code, &one.rows));
    let extra = extra(p, &text, false, &mut X64::default()).map_err(|why| why.0)?;
    object::write(p, Target::X64, &mut text, &extra, true, Some(statics)).map_err(|why| why.to_string())
}

fn added<M: Machine>(symbol: &str, machine: &M) -> Extra {
    let (code, relocations) = (machine.code().to_vec(), machine.relocations().to_vec());
    Extra { symbol: symbol.to_string(), code, relocations, above: machine.above() }
}

/// Generates the code of the given instances. It comes from `sinew` if that is there, which writes code for x86-64, and
/// from the generator for `M` otherwise.
pub fn generate<'p, M: Machine>(
    p: &'p Program<'p>,
    conventions: &'p [Convention],
    machine: &mut M,
    mut sinew: Option<&mut Functions<'p>>,
    instances: impl IntoIterator<Item = InstId>,
) -> Text {
    let mut text = Text { debug: p.meta.debug.as_ref().map(|about| Debug::new(p, about)), ..Text::default() };
    let mut buffers = Buffers::default();
    let (apart, others): (Vec<InstId>, Vec<InstId>) = instances.into_iter().partition(|inst| is_apart(p, *inst));
    for inst in others.into_iter().chain(apart) {
        let done = match &mut sinew {
            Some(sinew) => sinew.code(inst).map(|code| text.take(p, inst, &code, &sinew.rows)),
            None => {
                lower::function(p, machine, conventions, &mut buffers, inst).map_err(|why| why.0.into()).map(|()| {
                    let table = buffers.table(&mut text.tables);
                    let one = Function { inst, frame: Frame { above: machine.above(), table, ..Frame::default() } };
                    text.add(p, one, machine.code(), machine.relocations(), &buffers.rows, M::FILLER);
                })
            }
        };
        if let Err(why) = done {
            text.skipped.push((inst, why));
        }
    }
    text
}
