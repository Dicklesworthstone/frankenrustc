//! All stages behind the front end together: from Igor's exports of a program's crates to an executable, in one process.
//!
//! 1. [`Crates::open`] decodes the exports.
//! 2. [`discover`] makes the code. No separate step collects what a program consists of: whoever makes the code of a
//!    function finds what it calls and points to, and adds that to an [`OpenSet`]. The set starts with `main`, and it is
//!    complete when nothing in it is waiting and nobody is at work.
//! 3. [`objects`] puts the functions and statics of each crate into an object, in the order of the export.
//! 4. [`link()`] makes the program, with the libraries and start files that the C compiler names. The objects never reach
//!    the disk.
//!
//! [`build`] does all of it. This is a tool to try the stages, and nobody ships it. The calls in an export are resolved by
//! `rustc`, so this discovery looks a symbol up and never has to find an implementation. Only x86-64 Linux works.

use std::collections::{BTreeSet, HashSet};
use std::io::ErrorKind;
use std::path::{Path, PathBuf};
use std::sync::{Mutex, MutexGuard};
use std::time::Instant;

use asupersync::process::Command;
use frc_export::{Alloc, AllocId, Checker, Code, Def, DefId, Export, Fault, InstId};
use frc_reflex::Made;
use frc_reflex::machine::Symbol;
use frc_reflex::program::Program;
use frc_reflex::sinew::functions::{Functions, Why};
use frc_sinew::import::{Owner, Symbols};
use frc_spark::{Found, OpenSet, Worker, par_map};
use frc_suture::command::{Arguments, Ready, split};

/// The crates of a program.
pub struct Crates<'a> {
    all: Vec<Program<'a>>,
    symbols: Symbols<'a>,
}

/// A part of the program that can lead to others. The first number is that of the crate.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Item {
    Function(u32, InstId),
    Static(u32, DefId),
    Memory(u32, AllocId),
}

/// The parts of one crate that the program needs.
#[derive(Default)]
pub struct Part {
    /// In the order of their numbers.
    pub functions: Vec<Made>,
    pub statics: HashSet<DefId>,
}

/// What a program consists of, apart from libraries that are finished.
pub struct Parts {
    /// One for each crate.
    pub crates: Vec<Part>,
    /// The symbols that no crate has.
    pub outside: BTreeSet<String>,
}

/// A function that the program needs and that there is no code for.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct Refused {
    pub symbol: String,
    pub why: Why,
}

/// Takes an export if it keeps to every rule.
///
/// All cores share the bodies, and if several are wrong, the first one counts. One thread checks the form and the tables and
/// decodes them. With 16 MB, as for ripgrep's own crate, that takes about 50 ms, which is more than a serial step may take.
/// Only tests and measurements go this way so far, and a front end of our own writes no exports. So nobody has split it.
fn checked<'a>(w: &Worker, export: Export<'a>) -> Result<Program<'a>, String> {
    let check = |checker: &Checker<'_, '_>| {
        let bodies: Vec<_> = checker.bodies().collect();
        // For ripgrep it took about 7 µs per instance.
        let cost = |id: &_| (1 + checker.made(*id).len() as u32).saturating_mul(7_000);
        par_map(w, &bodies, cost, |_, id| checker.body(*id).err()).into_iter().flatten().next().map_or(Ok(()), Err)
    };
    Program::checked_by(export, check).map_err(|flaw| {
        let name = export.meta().and_then(|meta| export.str(meta.crate_name));
        format!("the export of `{}`: {flaw}", name.unwrap_or("a crate without a name"))
    })
}

impl<'a> Crates<'a> {
    /// Takes the contents of the export files, the program's first.
    ///
    /// There may be more crates than the program knows. They are left out, and they have to be: of the crates that say
    /// what a panic does `rustc` has chosen one for the program, and a build makes all of them. Build scripts and what only
    /// they need are left out too, and so are macros, which have done their work.
    pub fn open(w: &Worker, files: &[&'a [u8]]) -> Result<Self, String> {
        let chosen = Self::chosen(files).map_err(|fault| fault.to_string())?;
        // For ripgrep it took about 4 ns per byte, without the bodies.
        let all = par_map(w, &chosen, |(size, _)| (size * 4) as u32, |w, (_, export)| checked(w, *export));
        let all = all.into_iter().collect::<Result<Vec<_>, String>>()?;
        let symbols = Symbols::new(all.iter().map(|one| &one.source)).map_err(|fault| fault.to_string())?;
        Ok(Crates { all, symbols })
    }

    /// The exports of what the program consists of, with their sizes.
    fn chosen(files: &[&'a [u8]]) -> Result<Vec<(usize, Export<'a>)>, Fault> {
        let mut chosen = Vec::with_capacity(files.len());
        let mut known = HashSet::new();
        for file in files {
            let export = Export::open(file)?;
            let is_program = chosen.is_empty();
            // Each crate counts once, however often it comes.
            if !is_program && !known.remove(&export.crate_id) {
                continue;
            }
            let meta = export.meta()?;
            if is_program {
                known.extend(meta.externs.iter().map(|one| one.id));
            }
            if meta.crate_types.iter().all(|kind| export.str(*kind) != Ok("proc-macro")) {
                chosen.push((file.len(), export));
            }
        }
        Ok(chosen)
    }

    /// What has this symbol, if a crate has it. The generator writes the shims itself, together with `main`.
    fn named(&self, name: &str) -> Option<Item> {
        match self.symbols.find(name) {
            Owner::Code(at, inst) => Some(Item::Function(at, inst)),
            Owner::Memory(at, def) => Some(Item::Static(at, def)),
            Owner::Shim(_) | Owner::Outside => None,
        }
    }

    /// The name of a function or static that a crate refers to.
    fn name(&self, at: u32, symbol: Symbol) -> Option<&'a str> {
        let p = &self.all[at as usize];
        match symbol {
            Symbol::Function(inst) => Some(p.symbol(p.instances[inst.index()].symbol?)),
            Symbol::Static(def) => Some(p.symbol(p.statics.get(&def)?.symbol)),
            Symbol::Named(name) => Some(p.symbol(name)),
            Symbol::Runtime(name) => Some(name),
            Symbol::Memory(_) | Symbol::Caller(_) => None,
        }
    }

    /// What the program starts with, and what nothing refers to but has to be there.
    fn roots(&self) -> Result<Vec<Item>, String> {
        let mut roots = Vec::new();
        for (at, one) in (0..).zip(&self.all) {
            let meta = &one.meta;
            let mut add = |symbol| roots.extend(self.name(at, symbol).and_then(|name| self.named(name)));
            if let Some(entry) = &meta.entry {
                add(Symbol::Function(entry.main));
                entry.start.into_iter().for_each(|start| add(Symbol::Function(start)));
            }
            meta.shims.iter().filter_map(|shim| shim.to).for_each(|to| add(Symbol::Named(to)));
        }
        if self.all.iter().all(|one| one.meta.entry.is_none()) {
            roots.push(self.named("main").ok_or("no crate has a function `main`")?);
        }
        for (at, one) in (0..).zip(&self.all) {
            let used = one.statics.values().filter(|one| one.used && one.memory.is_some());
            roots.extend(used.map(|one| Item::Static(at, one.def)));
        }
        Ok(roots)
    }

    /// The crate that a function comes from, and not the one that has its code: for `Vec::<u8>::new` that is `alloc`.
    fn origin(&self, at: usize, inst: InstId) -> &'a str {
        let p = &self.all[at];
        let def = match p.instances[inst.index()].code {
            Code::ClosureOnceShim { call_once: def, .. }
            | Code::Item { def }
            | Code::Intrinsic { def }
            | Code::LlvmIntrinsic { def }
            | Code::Virtual { def, .. }
            | Code::VtableShim { def }
            | Code::ReifyShim { def }
            | Code::FnPtrShim { def, .. }
            | Code::CoroutineInClosureShim { def, .. }
            | Code::ThreadLocalShim { def }
            | Code::FutureDropPollShim { def, .. }
            | Code::DropGlue { def, .. }
            | Code::CloneShim { def, .. }
            | Code::FnAddrShim { def, .. }
            | Code::FnPtrFromPtrShim { def, .. }
            | Code::FnStaticInstanceShim { def, .. }
            | Code::FnStaticAsPtrShim { def, .. }
            | Code::AsyncDropGlueCtorShim { def, .. }
            | Code::AsyncDropGlue { def, .. } => def,
        };
        let Ok(def) = p.export.table::<Def>().get(def.0) else { return "" };
        // This half of rustc's hash is the same for all items of a crate.
        let other = p.meta.externs.iter().find(|one| one.id == def.hash as u64);
        let name = if def.local { Some(p.meta.crate_name) } else { other.map(|one| one.name) };
        name.map_or("?", |name| p.str(name))
    }

    /// One line for each function of the program: the crate that it comes from, its bytes, the crate that has its code,
    /// and its symbol.
    pub fn list(&self, parts: &Parts) -> Vec<String> {
        let mut lines = Vec::new();
        for (at, part) in parts.crates.iter().enumerate() {
            let p = &self.all[at];
            let here = p.str(p.meta.crate_name);
            for one in &part.functions {
                let name = self.name(at as u32, Symbol::Function(one.inst)).unwrap_or("");
                lines.push(format!("{} {} {here} {name}", self.origin(at, one.inst), one.code.bytes.len()));
            }
        }
        lines
    }
}

/// What one worker makes. The generator of a crate keeps its memory from one function to the next.
struct Bench<'c, 'a> {
    generators: Vec<Option<Functions<'c>>>,
    functions: Vec<(u32, Made)>,
    statics: Vec<(u32, DefId)>,
    refused: Vec<Refused>,
    outside: BTreeSet<&'a str>,
}

/// Adds what an item leads to.
struct Finder<'f, 'c, 'a, 's> {
    crates: &'c Crates<'a>,
    at: u32,
    outside: &'f mut BTreeSet<&'a str>,
    found: &'f mut Found<'s, Item, Item>,
}

impl<'a> Finder<'_, '_, 'a, '_> {
    fn add(&mut self, item: Item) {
        self.found.insert(item, || item);
    }

    fn named(&mut self, name: &'a str) {
        match self.crates.named(name) {
            Some(item) => self.add(item),
            None => _ = self.outside.insert(name),
        }
    }

    fn symbol(&mut self, symbol: Symbol) {
        match symbol {
            Symbol::Memory(alloc) => self.add(Item::Memory(self.at, alloc)),
            Symbol::Caller(_) => {}
            _ => self.crates.name(self.at, symbol).into_iter().for_each(|name| self.named(name)),
        }
    }

    /// What the pointers in some memory lead to.
    fn memory(&mut self, alloc: AllocId) {
        let allocs = &self.crates.all[self.at as usize].allocs;
        let Alloc::Memory { pointers, .. } = &allocs[alloc.index()] else { return };
        for pointer in pointers {
            match allocs[pointer.to.index()] {
                Alloc::Memory { .. } => self.add(Item::Memory(self.at, pointer.to)),
                Alloc::Vtable { memory, .. } => self.add(Item::Memory(self.at, memory)),
                Alloc::Function { inst } => self.symbol(Symbol::Function(inst)),
                Alloc::Static { def } => self.symbol(Symbol::Static(def)),
                Alloc::TypeId { .. } => {}
            }
        }
    }
}

fn lock<T>(mutex: &Mutex<T>) -> MutexGuard<'_, T> {
    mutex.lock().unwrap_or_else(|poisoned| poisoned.into_inner())
}

/// Finds all functions and statics of the program and makes the code. If there is no code for some of the functions, these
/// are the answer, all of them and in the order of their names.
pub fn discover<'a>(w: &Worker, crates: &Crates<'a>) -> Result<Parts, Vec<Refused>> {
    let new = || Bench {
        generators: crates.all.iter().map(|_| None).collect(),
        functions: Vec::new(),
        statics: Vec::new(),
        refused: Vec::new(),
        outside: BTreeSet::new(),
    };
    let benches: Vec<Mutex<Bench<'_, 'a>>> = (0..w.team()).map(|_| Mutex::new(new())).collect();
    let set = OpenSet::new();
    let roots = crates.roots().map_err(|why| vec![Refused { symbol: "main".into(), why: why.into() }])?;
    if let Some(producer) = set.producer() {
        roots.into_iter().for_each(|item| _ = producer.insert(item, || item));
    }
    let cost = |item: &Item| if let Item::Function(..) = item { 40_000 } else { 500 };
    set.drain(w, cost, |w, item, found| {
        // Nobody else uses this one, because an item never waits for another.
        let bench = &mut *lock(&benches[w.index()]);
        let (Item::Function(at, _) | Item::Static(at, _) | Item::Memory(at, _)) = item;
        let program = &crates.all[at as usize];
        let mut finder = Finder { crates, at, outside: &mut bench.outside, found };
        match item {
            Item::Function(_, inst) => {
                let generator = bench.generators[at as usize].get_or_insert_with(|| Functions::new(program));
                match generator.make(inst) {
                    Ok(made) => {
                        made.code.relocations.iter().for_each(|relocation| finder.symbol(relocation.to));
                        if made.code.calls.iter().any(|call| call.pad.is_some()) {
                            program.meta.personality.into_iter().for_each(|name| finder.symbol(Symbol::Named(name)));
                        }
                        bench.functions.push((at, made));
                    }
                    Err(why) => {
                        let symbol = crates.name(at, Symbol::Function(inst)).unwrap_or("").to_owned();
                        bench.refused.push(Refused { symbol, why });
                    }
                }
            }
            Item::Static(_, def) => {
                bench.statics.push((at, def));
                program.statics.get(&def).and_then(|one| one.memory).into_iter().for_each(|id| finder.memory(id));
            }
            Item::Memory(_, alloc) => finder.memory(alloc),
        }
    });

    let mut refused = Vec::new();
    let mut parts = Parts { crates: crates.all.iter().map(|_| Part::default()).collect(), outside: BTreeSet::new() };
    for bench in benches {
        let bench = bench.into_inner().unwrap_or_else(|poisoned| poisoned.into_inner());
        refused.extend(bench.refused);
        parts.outside.extend(bench.outside.into_iter().map(str::to_owned));
        bench.functions.into_iter().for_each(|(at, made)| parts.crates[at as usize].functions.push(made));
        bench.statics.into_iter().for_each(|(at, def)| _ = parts.crates[at as usize].statics.insert(def));
    }
    // Who found something first depends on the schedule, and nothing after this may.
    parts.crates.iter_mut().for_each(|part| part.functions.sort_by_key(|made| made.inst));
    refused.sort();
    if refused.is_empty() { Ok(parts) } else { Err(refused) }
}

/// What to make.
#[derive(Default)]
pub struct Order {
    /// The export of the program, and then those of all crates that it consists of. Others [do no harm](Crates::open). Of
    /// two crates with the same symbol the first one counts.
    pub exports: Vec<PathBuf>,
    pub output: PathBuf,
    /// For [`link()`].
    pub others: Vec<String>,
}

/// All stages. `says` gets a line for each, with its time and its counts.
///
/// `end` is called when the program is there, with what it was made from, and before the memory of all this is freed. That
/// takes longer than most stages, so a process that has nothing else to do can end there.
///
/// If something goes wrong there is no program, not even an older one.
pub fn build<R>(
    w: &Worker,
    order: &Order,
    says: &mut dyn FnMut(String),
    end: impl FnOnce(&Crates<'_>, &Parts) -> R,
) -> Result<R, String> {
    match std::fs::remove_file(&order.output) {
        Err(error) if error.kind() != ErrorKind::NotFound => {
            return Err(format!("{}: {error}", order.output.display()));
        }
        _ => {}
    }
    let mut start = Instant::now();
    let mut done = |stage: &str, what: String| {
        says(format!("{stage}: {:.1} ms, {what}", start.elapsed().as_secs_f64() * 1000.0));
        start = Instant::now();
    };
    let read = |file: &PathBuf| std::fs::read(file).map_err(|error| format!("{}: {error}", file.display()));
    let files = par_map(w, &order.exports, |_| 1_000_000, |_, file| read(file));
    let files = files.into_iter().collect::<Result<Vec<_>, _>>()?;
    done("read", format!("{} exports with {} bytes", files.len(), files.iter().map(Vec::len).sum::<usize>()));

    let files: Vec<&[u8]> = files.iter().map(Vec::as_slice).collect();
    let crates = Crates::open(w, &files)?;
    done("open", format!("{} crates", crates.all.len()));

    let parts = discover(w, &crates).map_err(|refused| {
        let lines = refused.iter().map(|one| format!("\n  {}: {}", one.symbol, one.why));
        format!("no code for {} functions:{}", refused.len(), lines.collect::<String>())
    })?;
    let count = |of: fn(&Part) -> usize| parts.crates.iter().map(of).sum::<usize>();
    let functions = count(|part| part.functions.len());
    let code = count(|part| part.functions.iter().map(|one| one.code.bytes.len()).sum());
    let statics = count(|part| part.statics.len());
    let outside = parts.outside.len();
    let what = format!("{functions} functions with {code} bytes, {statics} statics, {outside} names from elsewhere");
    done("discover", what);

    let objects = objects(w, &crates, &parts)?;
    let bytes: usize = objects.iter().map(|object| object.bytes.len()).sum();
    done("objects", format!("{} with {bytes} bytes", objects.len()));

    link(w, &objects, &order.output, &order.others, || {
        let bytes = order.output.metadata().map_or(0, |file| file.len());
        done("link", format!("a program with {bytes} bytes"));
        end(&crates, &parts)
    })
}

/// One object for each crate that the program needs something from.
pub fn objects(w: &Worker, crates: &Crates<'_>, parts: &Parts) -> Result<Vec<Ready>, String> {
    let is_needed = |(p, part): &(&Program<'_>, &Part)| {
        !part.functions.is_empty() || !part.statics.is_empty() || p.meta.entry.is_some()
    };
    let all: Vec<_> = crates.all.iter().zip(&parts.crates).filter(is_needed).collect();
    let cost = |(_, part): &(_, &Part)| 1000 * (part.functions.len() + part.statics.len()) as u32;
    let made = par_map(w, &all, cost, |_, (p, part)| {
        frc_reflex::part(p, &part.functions, &part.statics).map(|bytes| (p.str(p.meta.crate_name), bytes))
    });
    let made = made.into_iter().enumerate();
    made.map(|(at, made)| made.map(|(name, bytes)| Ready { name: format!("{name} ({at})"), bytes })).collect()
}

/// Links the program. `others` is what the C compiler gets besides the objects, such as `-lc` or the path of a library.
/// `end` is called when the program is there, as in [`Arguments::link`].
pub fn link<R>(
    w: &Worker,
    objects: &[Ready],
    output: &Path,
    others: &[String],
    end: impl FnOnce() -> R,
) -> Result<R, String> {
    // It has to be a file that exists. The objects take its place.
    const OBJECTS: &str = "/dev/null";
    let mut compiler = Command::new("cc");
    compiler.args(["-###", "-pie", "-o"]).arg(output).arg(OBJECTS).args(others).env("LC_ALL", "C");
    let said = compiler.output().map_err(|error| format!("cc: {error}"))?;
    let said = String::from_utf8_lossy(&said.stderr);
    // It says what it would do. The last step is the linker's, which GCC calls through `collect2`.
    let is_linker = |words: &Vec<String>| {
        let name = words.first().and_then(|word| Path::new(word).file_name()).and_then(|name| name.to_str());
        name.is_some_and(|name| name == "collect2" || name == "ld" || name.starts_with("ld."))
    };
    let words = said.lines().rev().map(split).find(is_linker).ok_or(format!("cc names no linker: {said}"))?;
    let names = || objects.iter().map(|object| object.name.clone());
    let words = words.into_iter().skip(1);
    let words = words.flat_map(|word| if word == OBJECTS { names().collect() } else { vec![word] }).collect();
    Arguments::parse(words)?.link(w, objects, end)
}
