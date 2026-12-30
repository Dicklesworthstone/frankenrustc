//! Runs a whole program in the [interpreter](crate::interpret), from the exports of all its crates.
//!
//! Crates know each other's functions and statics by their symbols, as for a linker. A function that no crate has the
//! code of belongs to the C library or to Linux, and a small stand-in for both does what `std` needs for memory, output,
//! panics, threads, and the begin and end of a program. There is no input, there are no files, and the time is one that
//! only the program itself lets pass, so that every run of it is the same.

mod system;

use std::collections::HashMap;
use std::rc::Rc;

use frc_export as x;
use frc_export::{AllocId, DefId, InstId, SpanId, StrId};

use crate::body::{Body, Builder, Convention, SignatureData, State};
use crate::import::{Import, Importer, LIBRARY, Program, Target};
use crate::interpret::memory::{Address, Kind, Memory, Numbers, Piece};
use crate::interpret::{End, Failure, Limits, Machine, Outcome, Result, Stop, Work, World};
use crate::types::Type;
use crate::verify::verify;
use system::{Native, System};

/// How a program ended.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Ended {
    Exited(i32),
    Aborted,
    /// It could not go on.
    Stopped(Stop),
}

/// What a program did.
#[derive(Clone, Debug)]
pub struct Ran {
    pub ended: Ended,
    /// The symbols of the functions that were not done when it ended, the innermost first.
    pub calls: Vec<String>,
    /// What it wrote to its standard output and to its standard error.
    pub out: Vec<u8>,
    pub err: Vec<u8>,
    /// How many instructions were carried out.
    pub steps: u64,
    /// How many different functions were called.
    pub functions: usize,
}

/// Runs the function `main` of the crate that has one, as if it was started in this folder. The first argument is the name
/// of the program.
///
/// There may be more crates than the program knows. They are left out, and they have to be: of the crates that say what
/// a panic does, for example, `rustc` has chosen one for the program, and the library is built with all of them.
pub fn run(
    programs: &[&Program<'_>],
    args: &[&str],
    folder: &str,
    limits: Limits,
) -> std::result::Result<Ran, x::Fault> {
    let mut programs = programs.to_vec();
    if let Some(first) = programs.iter().find(|program| program.meta().entry.is_some()).copied() {
        let is_known = |id: u64| first.meta().externs.iter().any(|one| one.id == id);
        programs.retain(|program| std::ptr::eq(*program, first) || is_known(program.export().crate_id));
    }
    let mut machine = Machine::new(Linked::new(&programs)?, Numbers::Visible, limits);
    machine.world.system.folder = folder.to_owned();
    let mut failed = None;
    let mut ended = match begin(&mut machine, args) {
        Ok(code) => Ended::Exited(code),
        Err(failure) => Ended::by(failed.insert(failure)),
    };
    // `exit` still ends the thread-local variables of the thread that calls it, and only of this one.
    while let Ended::Exited(_) = ended
        && let Some((function, argument)) = machine.world.system.destructor()
    {
        let function = machine.memory.function_at(function);
        let function = function.ok_or(Stop::Undefined("a destructor that is no function"));
        let done = function.map_err(|stop| Failure { stop, calls: Vec::new() });
        if let Err(failure) = done.and_then(|function| machine.run(function, &[argument])) {
            ended = Ended::by(failed.insert(failure));
        }
    }
    let calls = failed.map_or(Vec::new(), |failure| failure.calls);
    let calls = calls.iter().map(|(function, _)| machine.world.name(*function).to_owned()).collect();
    let was_called = |function: &&Function<'_>| matches!(function, Function::Here { was_called: true, .. });
    let functions = machine.world.functions.iter().filter(was_called).count();
    let steps = machine.steps();
    let [out, err] = machine.world.system.written;
    Ok(Ran { ended, calls, out, err, steps, functions })
}

impl Ended {
    fn by(failure: &Failure) -> Ended {
        match &failure.stop {
            Stop::Exited(code) => Ended::Exited(*code),
            Stop::Aborted => Ended::Aborted,
            stop => Ended::Stopped(stop.clone()),
        }
    }
}

/// Does what the C function `main` does, and what comes before it.
fn begin(machine: &mut Machine<Linked<'_, '_>>, args: &[&str]) -> std::result::Result<i32, Failure> {
    let calls = prepare(&mut machine.world, &mut machine.memory, args);
    let mut code = 0;
    for (function, args) in calls.map_err(|stop| Failure { stop, calls: Vec::new() })? {
        let End::Returned(pieces) = machine.run(function, &args)? else {
            let stop = Stop::Undefined("a panic that leaves the first function");
            return Err(Failure { stop, calls: Vec::new() });
        };
        code = pieces.first().and_then(|piece| piece.datum(8)).map_or(0, |code| code.bits as i32);
    }
    Ok(code)
}

/// Lays out the arguments of the program, and says which functions have to be called with what. The last one is `main`.
fn prepare(world: &mut Linked<'_, '_>, memory: &mut Memory, args: &[&str]) -> Result<Vec<(u32, Vec<Piece>)>> {
    let mut programs = (0..).zip(world.programs);
    let entry = programs.find_map(|(at, program)| Some((at, program.meta().entry.as_ref()?)));
    let (at, entry) = entry.ok_or(Stop::Unknown("a program without `main`".into()))?;
    // Behind the arguments and their end comes the environment, which is empty.
    let size = 8 * (args.len() as u64 + 2);
    let list = memory.allocate(size, 8, Kind::Static)?;
    memory.fill(list, size, 0)?;
    for (n, arg) in (0..).zip(args) {
        let text = text(memory, arg)?;
        memory.write_piece(memory.offset(list, 8 * n, true)?, 8, &text.into())?;
    }
    let count = Piece::number(args.len() as u128);
    let all = [count.clone(), list.into(), memory.offset(list, size as i64 - 8, true)?.into()];
    let mut calls = Vec::new();
    for function in world.constructors(memory)? {
        // The C library hands over all three, whether the function takes them or not.
        let body = world.body(function)?;
        let takes = body.and_then(|body| Some(body.signature(body.signature?).params.len())).unwrap_or(all.len());
        let args = all.get(..takes).ok_or(Stop::Undefined("a function before `main` that takes too much"))?;
        calls.push((function, args.to_vec()));
    }
    let main = world.function(at, entry.main)?;
    calls.push(match entry.start {
        None => (main, Vec::new()),
        Some(start) => {
            let args = vec![world.place_of(main, memory)?.into(), count, list.into()];
            (world.function(at, start)?, [args, vec![Piece::number(entry.sigpipe.into())]].concat())
        }
    });
    Ok(calls)
}

/// A text with a zero behind it, which never changes.
fn text(memory: &mut Memory, text: &str) -> Result<Address> {
    let at = memory.allocate(text.len() as u64 + 1, 1, Kind::Static)?;
    memory.write_bytes(at, text.as_bytes())?;
    memory.write_bytes(memory.offset(at, text.len() as i64, true)?, &[0])?;
    memory.seal(at.object.expect("it was just made"));
    Ok(at)
}

/// Where the number of a function leads.
#[derive(Clone, Copy)]
enum Function<'p> {
    /// To an instance that a crate has the code of.
    Here { program: u32, inst: InstId, is_shim: bool, was_called: bool },
    /// To one that only the system has, if anybody.
    Native(&'p str, Option<Native>),
}

/// The crates of a program, as one world.
struct Linked<'p, 'a> {
    programs: &'p [&'p Program<'a>],
    importers: Vec<Importer<'p, 'a>>,
    statics: Vec<HashMap<DefId, x::Static>>,
    callers: Vec<HashMap<SpanId, x::Point>>,
    /// Who has the code of a symbol, and who has its memory.
    code: HashMap<&'p str, (u32, InstId)>,
    memory: HashMap<&'p str, (u32, AllocId)>,
    /// Symbols that stand for another one, or for a function that does nothing.
    shims: HashMap<&'p str, Option<&'p str>>,

    functions: Vec<Function<'p>>,
    /// The numbers and addresses of functions that somebody asked for.
    instances: HashMap<(u32, InstId), u32>,
    names: HashMap<&'p str, u32>,
    places: HashMap<u32, Address>,
    /// What the links of each crate stand for, as far as somebody asked.
    known: HashMap<(u32, Target), Address>,
    /// Which constants of each crate are the same.
    equal: Vec<x::Equal<'p>>,
    /// Memory of a crate that has an address, but nothing in it yet.
    empty: Vec<(u32, AllocId, Address)>,
    /// The thread-local variables of each thread that has used them.
    locals: HashMap<(u32, u32, AllocId), Address>,
    /// What to call if a panic in a function must not go on.
    aborts: HashMap<u32, u32>,
    system: System,
}

impl<'p, 'a> Linked<'p, 'a> {
    fn new(programs: &'p [&'p Program<'a>]) -> std::result::Result<Linked<'p, 'a>, x::Fault> {
        let mut linked = Linked {
            programs,
            importers: programs.iter().map(|program| Importer::new(program)).collect(),
            statics: Vec::new(),
            callers: Vec::new(),
            code: HashMap::new(),
            memory: HashMap::new(),
            shims: HashMap::new(),
            functions: Vec::new(),
            instances: HashMap::new(),
            names: HashMap::new(),
            places: HashMap::new(),
            known: HashMap::new(),
            equal: programs.iter().map(|program| x::Equal::new(program.export(), program.allocs())).collect(),
            empty: Vec::new(),
            locals: HashMap::new(),
            aborts: HashMap::new(),
            system: System::new(),
        };
        for (at, program) in (0..).zip(programs) {
            for inst in program.here() {
                if let Some(symbol) = program.instance(inst).symbol {
                    linked.code.entry(linked.str(at, symbol)).or_insert((at, inst));
                }
            }
            let mut statics = HashMap::new();
            for one in program.export().table::<x::Static>().iter() {
                let one = one?;
                if let Some(memory) = one.memory {
                    linked.memory.entry(linked.str(at, one.symbol)).or_insert((at, memory));
                }
                statics.insert(one.def, one);
            }
            linked.statics.push(statics);
            let callers = program.export().table::<x::Caller>();
            let callers = callers.iter().map(|caller| caller.map(|caller| (caller.span, caller.at)));
            linked.callers.push(callers.collect::<std::result::Result<_, _>>()?);
            for shim in &program.meta().shims {
                linked.shims.insert(linked.str(at, shim.symbol), shim.to.map(|to| linked.str(at, to)));
            }
        }
        Ok(linked)
    }

    fn str(&self, program: u32, id: StrId) -> &'p str {
        let name = self.programs[program as usize].export().str(id).unwrap_or("");
        // For LLVM this says that the name is complete.
        name.strip_prefix('\u{1}').unwrap_or(name)
    }

    /// The symbol of a function.
    fn name(&self, function: u32) -> &'p str {
        match self.functions[function as usize] {
            Function::Here { program, inst, .. } => {
                let symbol = self.programs[program as usize].instance(inst).symbol;
                symbol.map_or("a function without a symbol", |symbol| self.str(program, symbol))
            }
            Function::Native(name, _) => name,
        }
    }

    // -------------------------------------------------------------------------------- functions

    fn add(&mut self, function: Function<'p>) -> u32 {
        self.functions.push(function);
        self.functions.len() as u32 - 1
    }

    fn here(&mut self, program: u32, inst: InstId, is_shim: bool) -> u32 {
        self.add(Function::Here { program, inst, is_shim, was_called: false })
    }

    /// The number of a crate's instance.
    fn function(&mut self, program: u32, inst: InstId) -> Result<u32> {
        if let Some(known) = self.instances.get(&(program, inst)) {
            return Ok(*known);
        }
        let instance = self.programs[program as usize].instance(inst);
        let number = match instance.symbol.map(|symbol| self.str(program, symbol)) {
            Some(name) if name.contains(system::CPUID) => self.add(Function::Native(name, Some(system::processor))),
            _ if instance.filled.is_some() => self.here(program, inst, false),
            Some(name) => self.named(name)?,
            None => return Err(Stop::Unknown("a function without code and without a symbol".into())),
        };
        self.instances.insert((program, inst), number);
        Ok(number)
    }

    /// The number of the function with a symbol.
    fn named(&mut self, name: &'p str) -> Result<u32> {
        if let Some(known) = self.names.get(name) {
            return Ok(*known);
        }
        let number = match self.shims.get(name) {
            Some(Some(to)) => match self.code.get(to) {
                Some((program, inst)) => self.here(*program, *inst, true),
                None => self.named(to)?,
            },
            Some(None) => self.add(Function::Native(name, Some(system::nothing))),
            None => match self.code.get(name) {
                Some((program, inst)) => self.function(*program, *inst)?,
                None => self.add(Function::Native(name, system::find(name))),
            },
        };
        self.names.insert(name, number);
        Ok(number)
    }

    /// The address of a function.
    fn place_of(&mut self, function: u32, memory: &mut Memory) -> Result<Address> {
        if let Some(known) = self.places.get(&function) {
            return Ok(*known);
        }
        let align = match self.functions[function as usize] {
            Function::Here { program, inst, .. } => {
                self.programs[program as usize].instance(inst).attributes.align.unwrap_or(1)
            }
            Function::Native(..) => 1,
        };
        let at = memory.function(function, align.max(16))?;
        self.places.insert(function, at);
        Ok(at)
    }

    // -------------------------------------------------------------------------------- memory

    /// The address of something that a crate refers to. New memory still waits in [`Linked::empty`]. Equal constants of a
    /// crate have the same one, as in the code that `rustc` makes.
    fn find(&mut self, program: u32, target: Target, memory: &mut Memory) -> Result<Address> {
        let target = match target {
            Target::Memory(id) => Target::Memory(self.equal[program as usize].find(id)),
            other => other,
        };
        self.find_exactly(program, target, memory)
    }

    /// The same for memory that nothing else stands for, which is what a static has.
    fn find_exactly(&mut self, program: u32, target: Target, memory: &mut Memory) -> Result<Address> {
        if let Some(known) = self.known.get(&(program, target)) {
            return Ok(*known);
        }
        let at = match target {
            Target::Instance(inst) => {
                let function = self.function(program, inst)?;
                self.place_of(function, memory)?
            }
            Target::Library(id) => {
                let function = self.named(LIBRARY[id as usize / 2][id as usize % 2])?;
                self.place_of(function, memory)?
            }
            Target::Memory(id) => self.room(program, id, memory)?,
            Target::Static(def) => self.variable(program, def, memory)?,
            Target::Place(span) => self.location(program, span, memory)?,
        };
        self.known.insert((program, target), at);
        Ok(at)
    }

    /// New memory for something that a crate has written down.
    fn room(&mut self, program: u32, id: AllocId, memory: &mut Memory) -> Result<Address> {
        let x::Alloc::Memory { data, align, .. } = self.programs[program as usize].alloc(id) else {
            return Err(Stop::Unknown("a constant that is no memory".into()));
        };
        let at = memory.allocate(data.len, *align, Kind::Static)?;
        self.empty.push((program, id, at));
        Ok(at)
    }

    /// The address of a static.
    fn variable(&mut self, program: u32, def: DefId, memory: &mut Memory) -> Result<Address> {
        let Some(one) = self.statics[program as usize].get(&def) else {
            return Err(Stop::Unknown("a static that nobody describes".into()));
        };
        if let Some(id) = one.memory {
            return self.find_exactly(program, Target::Memory(id), memory);
        }
        let name = self.str(program, one.symbol);
        if one.linkage.is_some() {
            // The value of this static is the address of what has the name, or null if nothing has.
            let to = if self.code.contains_key(name) || system::find(name).is_some() {
                self.named(name).and_then(|to| self.place_of(to, memory))?
            } else if let Some((program, id)) = self.memory.get(name) {
                self.find_exactly(*program, Target::Memory(*id), memory)?
            } else if name == "__dso_handle" {
                // Only its address counts: it says which library a destructor belongs to.
                memory.allocate(8, 8, Kind::Static)?
            } else {
                Address::NULL
            };
            let at = memory.allocate(8, 8, Kind::Static)?;
            memory.write_piece(at, 8, &to.into())?;
            return Ok(at);
        }
        match self.memory.get(name) {
            Some((program, id)) => self.find_exactly(*program, Target::Memory(*id), memory),
            None => Err(Stop::Unknown(format!("the static {name}").into())),
        }
    }

    /// The functions that the C library calls before `main`, in this order. Their addresses are in sections with a certain
    /// name, and linkers put those first that have a number behind it.
    fn constructors(&mut self, memory: &mut Memory) -> Result<Vec<u32>> {
        let mut found = Vec::new();
        for (program, statics) in (0..).zip(&self.statics) {
            for one in statics.values() {
                let (Some(section), Some(_)) = (one.section, one.memory) else { continue };
                let section = self.str(program, section);
                if [".preinit_array", ".fini_array", ".ctors", ".dtors"].iter().any(|name| section.starts_with(name)) {
                    return Err(Stop::Unknown("a list of functions for the begin or the end of a program".into()));
                }
                let Some(rest) = section.strip_prefix(".init_array") else { continue };
                if !one.used {
                    return Err(Stop::Unknown("a function before `main` that the compiler may leave out".into()));
                }
                let number = rest.strip_prefix('.').map_or(Some(u32::MAX), |number| number.parse().ok());
                let number = number.ok_or(Stop::Unknown("a section with an unusual name".into()))?;
                found.push((number, program, one.def));
            }
        }
        found.sort_unstable();
        if found.windows(2).any(|two| two[0].0 == two[1].0) {
            return Err(Stop::Unknown("functions before `main` in an order that the linker chooses".into()));
        }
        let mut all = Vec::new();
        for (_, program, def) in found {
            let list = self.address_of(program, Target::Static(def), memory)?;
            for n in 0..memory.size(list.object.expect("a static has memory")) / 8 {
                let function = memory.read_address(memory.offset(list, 8 * n as i64, true)?)?;
                all.push(
                    memory.function_at(function).ok_or(Stop::Undefined("a call of something that is no function"))?,
                );
            }
        }
        Ok(all)
    }

    /// The address of something that a crate refers to, with its contents.
    fn address_of(&mut self, program: u32, target: Target, memory: &mut Memory) -> Result<Address> {
        let at = self.find(program, target, memory)?;
        self.fill_all(memory)?;
        Ok(at)
    }

    fn fill_all(&mut self, memory: &mut Memory) -> Result {
        while let Some((program, id, at)) = self.empty.pop() {
            self.fill(program, id, at, memory)?;
        }
        Ok(())
    }

    /// A `core::panic::Location`.
    fn location(&mut self, program: u32, span: SpanId, memory: &mut Memory) -> Result<Address> {
        let from = self.programs[program as usize];
        let layout = from.meta().location.and_then(|ty| from.layout(ty).ok());
        let (Some(at), Some(x::Layout { size, align, shape: x::Shape::Struct { fields }, .. })) =
            (self.callers[program as usize].get(&span), layout)
        else {
            return Err(Stop::Unknown("a place that the export does not describe".into()));
        };
        let [file, line, column, ..] = fields[..] else {
            return Err(Stop::Unknown("a `Location` of another shape".into()));
        };
        let name = self.str(program, at.file);
        // `Location::file_as_c_str` counts on the zero.
        let name = (text(memory, name)?, name.len());
        let place = memory.allocate(*size, *align, Kind::Static)?;
        let parts = [
            (file.offset, 8, name.0.into()),
            (file.offset + 8, 8, Piece::number(name.1 as u128)),
            (line.offset, 4, Piece::number(at.line.into())),
            (column.offset, 4, Piece::number(at.column.into())),
        ];
        for (offset, size, piece) in parts {
            memory.write_piece(memory.offset(place, offset as i64, true)?, size, &piece)?;
        }
        memory.seal(place.object.expect("it was just made"));
        Ok(place)
    }

    /// Writes what constant memory or a static holds at the beginning.
    fn fill(&mut self, program: u32, id: AllocId, at: Address, memory: &mut Memory) -> Result {
        let from = self.programs[program as usize];
        let x::Alloc::Memory { data, mutable, pointers, holes, .. } = from.alloc(id) else {
            unreachable!("only memory waits to be filled")
        };
        let bytes = from.export().bytes(*data).map_err(|fault| Stop::Unknown(fault.to_string().into()))?;
        memory.write_bytes(at, bytes)?;
        for hole in holes {
            memory.forget(memory.offset(at, hole.start as i64, true)?, hole.end - hole.start)?;
        }
        for pointer in pointers {
            let place = memory.offset(at, pointer.at as i64, true)?;
            // The bytes there say how far behind the beginning of its target the pointer points.
            let offset = memory.read(place, 8)?.bits as u64;
            let piece = match from.target(pointer.to) {
                Ok(target) => {
                    let to = self.find(program, target, memory)?;
                    memory.offset(to, offset as i64, false)?.into()
                }
                Err(number) => Piece::number(number.wrapping_add(offset).into()),
            };
            memory.write_piece(place, 8, &piece)?;
        }
        if !mutable {
            memory.seal(at.object.expect("allocated by us"));
        }
        Ok(())
    }
}

impl World for Linked<'_, '_> {
    fn body(&mut self, function: u32) -> Result<Option<Rc<Body>>> {
        let Function::Here { program, inst, is_shim, was_called } = &mut self.functions[function as usize] else {
            return Ok(None);
        };
        *was_called = true;
        let (program, inst, is_shim) = (*program, *inst, *is_shim);
        let import = self.importers[program as usize].import(inst, Import::default());
        let mut import = import.map_err(|missing| Stop::Unknown(missing.0))?;
        if is_shim && let Some(signature) = import.body.signature {
            // `alloc` declares `__rust_alloc` as a function of Rust, and `std` has one of C for it. The shim that `rustc`
            // puts between them is called like the declaration says.
            let signature = SignatureData { convention: Convention::Rust, ..import.body.signature(signature) };
            let mut builder = Builder::new(State::Concrete);
            let located = import.body.located;
            builder.body = import.body;
            builder.called_as(&signature, located);
            import.body = builder.finish();
        }
        verify(&import.body).map_err(|flaw| Stop::Unknown(format!("an unsound body, {flaw}").into()))?;
        if let Some(abort) = import.abort {
            let abort = self.function(program, abort)?;
            self.aborts.insert(function, abort);
        }
        Ok(Some(Rc::new(import.body)))
    }

    fn address(&mut self, function: u32, link: u32, memory: &mut Memory) -> Result<Address> {
        let Function::Here { program, .. } = self.functions[function as usize] else {
            unreachable!("only a body has links")
        };
        self.address_of(program, Target::of(link).expect("the importer made it"), memory)
    }

    /// Each thread has its own, made when it first asks.
    fn thread_local(&mut self, function: u32, link: u32, memory: &mut Memory) -> Result<Address> {
        let (Function::Here { program, .. }, Some(Target::Static(def))) =
            (self.functions[function as usize], Target::of(link))
        else {
            return Err(Stop::Unknown("a thread-local variable that is no static".into()));
        };
        let Some(one) = self.statics[program as usize].get(&def) else {
            return Err(Stop::Unknown("a static that nobody describes".into()));
        };
        let name = self.str(program, one.symbol);
        let found = one.memory.map(|id| (program, id)).or_else(|| self.memory.get(name).copied());
        let (program, id) = found.ok_or_else(|| Stop::Unknown(format!("the static {name}").into()))?;
        let key = (self.system.present, program, id);
        if let Some(known) = self.locals.get(&key) {
            return Ok(*known);
        }
        let at = self.room(program, id, memory)?;
        self.fill_all(memory)?;
        self.locals.insert(key, at);
        Ok(at)
    }

    fn call(&mut self, function: u32, args: &[Piece], _: Type, memory: &mut Memory) -> Result<Outcome> {
        match self.functions[function as usize] {
            Function::Native(_, Some(native)) => native(&mut self.system, args, memory),
            _ => Err(Stop::Unknown(format!("the function {}", self.name(function)).into())),
        }
    }

    fn abort(&mut self, function: u32) -> Option<u32> {
        self.aborts.get(&function).copied()
    }

    fn turn(&mut self, thread: u32) {
        self.system.turn(thread);
    }

    /// First come the destructors, then the thread-local variables are gone.
    fn leaves(&mut self, memory: &mut Memory) -> Result<Option<Work>> {
        if let Some((function, argument)) = self.system.last_call() {
            return Ok(Some(Work { function, args: vec![argument], types: vec![Type::ADDRESS] }));
        }
        let present = self.system.present;
        for (_, at) in self.locals.extract_if(|(thread, ..), _| *thread == present) {
            memory.sleep(at.object.expect("a static has memory"));
        }
        Ok(None)
    }

    fn idle(&mut self) -> bool {
        self.system.idle()
    }
}
