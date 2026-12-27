//! Spike K3: how the interner scales, on types that `rustc` recorded.
//!
//! `FRC_TRACE=<folders with .frcx files> cargo bench -p frc-base`
//!
//! The files are exports of Igor (`crates/frc-igor`). `rustc` has no hook in its own interner, so this is not a list of
//! its calls. It is the work that frc has to do for the bodies and instances that `rustc` recorded:
//!
//! - **build**: every type that a body mentions is made from its parts, leaf by leaf, as when types are lowered.
//! - **instantiate**: for every function that `rustc` generated from a generic one, all types of the generic body are made
//!   again with the arguments of the instance.
//!
//! Every round starts with an empty session and runs each variant once, every second round in reverse order. The table
//! shows medians. `again` repeats the largest team: a difference smaller than that between the two means nothing. The
//! target is 40 times the speed of one worker at 64 workers, on a machine that does nothing else.

use asupersync::runtime::RuntimeBuilder;
use asupersync::types::Budget;
use frc_base::{Counts, Flags, Head, Interner, Term, Terms};
use frc_export::{Arg, Body, Code, Const, ConstId, ConstValue, Def, DefId, Export, Fault, Instance, Region, Type};
use frc_spark::{Config, Topology, Worker, par_map, session};
use std::collections::HashMap;
use std::error::Error;
use std::ffi::OsStr;
use std::path::PathBuf;
use std::sync::Mutex;
use std::time::Instant;

const ROUNDS: usize = 11;

const PARAM: u8 = 0;
const REGION: u8 = 1;
const VALUE: u8 = 2;
/// The kinds from here on are the variants of [`Type`].
const TYPES: u8 = 16;

/// A type, region or constant of the trace. Its arguments are earlier nodes.
struct Node {
    head: Head,
    args: Vec<u32>,
}

/// Work that one task does.
enum Task {
    Build { types: Vec<u32> },
    Instantiate { types: Vec<u32>, args: Vec<u32> },
}

#[derive(Default)]
struct Trace {
    nodes: Vec<Node>,
    build: Vec<Task>,
    instantiate: Vec<Task>,
    /// Numbers for definitions and constants that are the same in all exports.
    numbers: HashMap<u128, u32>,
}

/// Reads the types of one export into the trace.
struct Reader<'a> {
    x: &'a Export<'a>,
    trace: &'a mut Trace,
    types: HashMap<u32, u32>,
    consts: HashMap<u32, u32>,
}

impl Reader<'_> {
    fn number(&mut self, of: u128) -> u32 {
        let next = self.trace.numbers.len() as u32;
        *self.trace.numbers.entry(of).or_insert(next)
    }

    fn def(&mut self, def: DefId) -> Result<u32, Fault> {
        let hash = self.x.table::<Def>().get(def.0)?.hash;
        Ok(self.number(hash))
    }

    fn node(&mut self, kind: u8, data: u32, own: Flags, args: Vec<u32>) -> u32 {
        self.trace.nodes.push(Node { head: Head { kind, data, own, depth: 0 }, args });
        self.trace.nodes.len() as u32 - 1
    }

    fn args(&mut self, args: &[Arg]) -> Result<Vec<u32>, Fault> {
        let node = |arg: &Arg| match arg {
            Arg::Type { ty } => self.ty(ty.0),
            Arg::Const { value } => self.constant(*value),
            Arg::Region { region } => Ok(self.region(region)),
        };
        args.iter().map(node).collect()
    }

    fn region(&mut self, region: &Region) -> u32 {
        match region {
            Region::Erased => self.node(REGION, 0, Flags::NONE, vec![]),
            Region::Static => self.node(REGION, 1, Flags::REGION, vec![]),
            Region::Param { index, .. } => self.node(PARAM, *index, Flags::PARAM, vec![]),
            Region::Bound { depth, var } => self.node(REGION, 2 + depth * 256 + var, Flags::REGION, vec![]),
            Region::Other { text } => self.node(REGION, u32::MAX - text.0, Flags::REGION, vec![]),
        }
    }

    fn constant(&mut self, id: ConstId) -> Result<u32, Fault> {
        if let Some(&node) = self.consts.get(&id.0) {
            return Ok(node);
        }
        let node = match self.x.table::<Const>().get(id.0)?.value {
            ConstValue::Param { index, .. } => self.node(PARAM, index, Flags::PARAM, vec![]),
            ConstValue::Bits { bits, .. } => {
                let number = self.number(bits ^ 1 << 127);
                self.node(VALUE, number, Flags::NONE, vec![])
            }
            ConstValue::Unevaluated { def, args, .. } => {
                let (def, args) = (self.def(def)?, self.args(&args)?);
                self.node(VALUE + 1, def, Flags::NONE, args)
            }
            ConstValue::Tree { of } => {
                let args = of.into_iter().map(|part| self.constant(part)).collect::<Result<_, _>>()?;
                self.node(VALUE + 2, 0, Flags::NONE, args)
            }
            // Pointers and the like, which hardly ever occur in types. Every one counts as different.
            _ => self.node(VALUE + 3, self.trace.nodes.len() as u32, Flags::NONE, vec![]),
        };
        self.consts.insert(id.0, node);
        Ok(node)
    }

    fn ty(&mut self, id: u32) -> Result<u32, Fault> {
        if let Some(&node) = self.types.get(&id) {
            return Ok(node);
        }
        let ty = self.x.table::<Type>().get(id)?;
        let mut all = |parts: &[u32]| parts.iter().map(|&part| self.ty(part)).collect::<Result<Vec<u32>, _>>();
        let (kind, data, args) = match ty {
            Type::Param { index, .. } => {
                let node = self.node(PARAM, index, Flags::PARAM, vec![]);
                self.types.insert(id, node);
                return Ok(node);
            }
            Type::Bool => (0, 0, vec![]),
            Type::Char => (1, 0, vec![]),
            Type::Int { bytes } => (2, bytes, vec![]),
            Type::Uint { bytes } => (3, bytes, vec![]),
            Type::Float { bytes } => (4, bytes, vec![]),
            Type::Isize => (5, 0, vec![]),
            Type::Usize => (6, 0, vec![]),
            Type::Str => (7, 0, vec![]),
            Type::Never => (8, 0, vec![]),
            Type::Adt { def, args } => (9, self.def(def)?, self.args(&args)?),
            Type::Foreign { def } => (10, self.def(def)?, vec![]),
            Type::Array { of, len } => (11, 0, vec![self.ty(of.0)?, self.constant(len)?]),
            Type::Slice { of } => (12, 0, all(&[of.0])?),
            Type::Tuple { of } => (13, 0, all(&of.iter().map(|part| part.0).collect::<Vec<_>>())?),
            Type::RawPtr { to, mutable } => (14, mutable.into(), all(&[to.0])?),
            Type::Ref { region, to, mutable } => (15, mutable.into(), vec![self.region(&region), self.ty(to.0)?]),
            Type::FnDef { def, args } => (16, self.def(def)?, self.args(&args)?),
            Type::FnPtr { sig } => {
                let mut parts: Vec<u32> = sig.inputs.iter().map(|part| part.0).collect();
                parts.push(sig.output.0);
                (17, u32::from(sig.unsafe_) | u32::from(sig.variadic) << 1, all(&parts)?)
            }
            Type::Closure { def, args } => (19, self.def(def)?, self.args(&args)?),
            Type::Coroutine { def, args } => (20, self.def(def)?, self.args(&args)?),
            Type::CoroutineClosure { def, args } => (21, self.def(def)?, self.args(&args)?),
            Type::CoroutineWitness { def, args } => (22, self.def(def)?, self.args(&args)?),
            Type::Alias { kind, def, args } => (24 + kind as u8, self.def(def)?, self.args(&args)?),
            Type::Binder { of } => (30, 0, all(&[of.0])?),
            // Trait objects, patterns and what only the type checker has: the number in this export stands for it.
            _ => (31, self.trace.nodes.len() as u32, vec![]),
        };
        let node = self.node(TYPES + kind, data, Flags::NONE, args);
        self.types.insert(id, node);
        Ok(node)
    }

    fn read(&mut self) -> Result<(), Fault> {
        let mut generic: HashMap<Code, Vec<u32>> = HashMap::new();
        for body in self.x.table::<Body>().iter() {
            let body = body?;
            let types: Vec<u32> = body.types.iter().map(|ty| self.ty(ty.0)).collect::<Result<_, _>>()?;
            if body.generic && body.promoted.is_none() {
                generic.insert(body.code, types.clone());
            }
            self.trace.build.push(Task::Build { types });
        }
        for instance in self.x.table::<Instance>().iter() {
            let instance = instance?;
            if let Some(types) = generic.get(&instance.code).filter(|_| instance.here) {
                let task = Task::Instantiate { types: types.clone(), args: self.args(&instance.args)? };
                self.trace.instantiate.push(task);
            }
        }
        Ok(())
    }
}

/// Makes a term of the trace, and all of its parts again each time.
fn build(interner: &mut Interner<'_>, nodes: &[Node], node: u32) -> Term {
    let Node { head, args } = &nodes[node as usize];
    // Nearly all terms have few arguments, and the others may allocate.
    if let [first, rest @ ..] = &args[..]
        && rest.len() < 8
    {
        let mut terms = [build(interner, nodes, *first); 8];
        for (term, arg) in terms[1..].iter_mut().zip(rest) {
            *term = build(interner, nodes, *arg);
        }
        return interner.intern(*head, &terms[..args.len()]);
    }
    let terms: Vec<Term> = args.iter().map(|&arg| build(interner, nodes, arg)).collect();
    interner.intern(*head, &terms)
}

/// How one run went.
struct Run {
    build: f64,
    instantiate: f64,
    counts: Counts,
    instantiate_counts: Counts,
    different: usize,
}

fn run(w: &Worker, trace: &Trace, workers: usize, cache: usize) -> Run {
    let terms = Terms::new(None);
    // The lane has no memory per worker yet. A task holds its worker's interner and waits for nothing, so nobody ever
    // waits for one of these locks.
    let interners: Vec<_> = (0..workers).map(|_| Mutex::new(Interner::with_cache(&terms, cache))).collect();
    let with = |w: &Worker, work: &dyn Fn(&mut Interner<'_>)| work(&mut interners[w.index()].try_lock().unwrap());
    let counted = || {
        let mut sum = Counts::default();
        interners.iter().for_each(|interner| sum += interner.lock().unwrap().counts());
        sum
    };
    // All workers are awake when the clock starts.
    par_map(w, &vec![(); workers * 64], |()| 20_000, |_, ()| std::thread::sleep(std::time::Duration::from_micros(20)));

    let start = Instant::now();
    let done = par_map(w, &trace.build, cost, |w, task| {
        if let Task::Build { types } = task {
            with(w, &|interner| {
                for &ty in types {
                    build(interner, &trace.nodes, ty);
                }
            });
        }
    });
    let build_time = start.elapsed().as_secs_f64();
    drop(done);
    let counts = counted();

    // Handles of the generic types and of the arguments, which instantiation starts from. Not timed.
    let handles: Vec<(Vec<Term>, Vec<Term>)> = par_map(w, &trace.instantiate, cost, |w, task| {
        let Task::Instantiate { types, args } = task else { return (vec![], vec![]) };
        let mut interner = interners[w.index()].try_lock().unwrap();
        let mut all = |nodes: &[u32]| nodes.iter().map(|&node| build(&mut interner, &trace.nodes, node)).collect();
        (all(types), all(args))
    });
    let before = counted();
    let start = Instant::now();
    par_map(
        w,
        &handles,
        |(types, _)| types.len() as u32 * 60,
        |w, (types, args)| {
            with(w, &|interner| {
                for &ty in types {
                    interner.replace(ty, Flags::PARAM, &mut |_, index| args.get(index as usize).copied());
                }
            });
        },
    );
    let instantiate = start.elapsed().as_secs_f64();
    let mut instantiate_counts = counted();
    for (after, before) in [
        (&mut instantiate_counts.cache, before.cache),
        (&mut instantiate_counts.session, before.session),
        (&mut instantiate_counts.added, before.added),
    ] {
        *after -= before;
    }
    Run { build: build_time, instantiate, counts, instantiate_counts, different: terms.len() }
}

fn cost(task: &Task) -> u32 {
    let (Task::Build { types } | Task::Instantiate { types, .. }) = task;
    types.len() as u32 * 60
}

fn requests(counts: &Counts) -> f64 {
    (counts.cache + counts.base + counts.session + counts.added + counts.body) as f64
}

fn median(values: impl Iterator<Item = f64>) -> f64 {
    let mut values: Vec<f64> = values.collect();
    values.sort_by(f64::total_cmp);
    values[values.len() / 2]
}

fn load(folders: &OsStr) -> Result<Trace, Box<dyn Error>> {
    let mut files: Vec<PathBuf> = Vec::new();
    for folder in std::env::split_paths(folders) {
        for entry in std::fs::read_dir(&folder).map_err(|error| format!("{}: {error}", folder.display()))? {
            files.push(entry?.path());
        }
    }
    files.retain(|path| path.extension().is_some_and(|extension| extension == "frcx"));
    files.sort();
    if files.is_empty() {
        return Err("no exports in the folders of FRC_TRACE".into());
    }
    let mut trace = Trace::default();
    for path in &files {
        let bytes = std::fs::read(path)?;
        Export::open(&bytes)
            .and_then(|x| Reader { x: &x, trace: &mut trace, types: HashMap::new(), consts: HashMap::new() }.read())
            .map_err(|fault| format!("{}: {fault:?}", path.display()))?;
    }
    println!(
        "{} exports: {} bodies, {} instances of generic functions, {} nodes",
        files.len(),
        trace.build.len(),
        trace.instantiate.len(),
        trace.nodes.len()
    );
    Ok(trace)
}

fn main() -> Result<(), Box<dyn Error>> {
    let Some(folders) = std::env::var_os("FRC_TRACE") else {
        println!("K3 did not run: set FRC_TRACE to folders with exports of Igor");
        return Ok(());
    };
    let trace = load(&folders)?;
    let runtime = RuntimeBuilder::new().worker_threads(1).enable_platform_reactor(false).build().unwrap();
    let cx = runtime.handle().request_cx_with_budget(Budget::INFINITE);
    let cores = Topology::detect().choose(None).len();
    let load = std::fs::read_to_string("/proc/loadavg").unwrap_or_else(|_| "unknown".into());
    println!("{cores} cores, load before the start: {}", load.trim());

    let mut teams: Vec<usize> = std::iter::successors(Some(1), |n| Some(n * 2)).take_while(|&n| n < cores).collect();
    teams.push(cores);
    let mut variants: Vec<(String, usize, usize)> =
        teams.iter().map(|&n| (format!("{n} workers"), n, Interner::CACHE)).collect();
    variants.push((format!("{cores} workers, again"), cores, Interner::CACHE));
    variants.push(("1 worker, no cache".into(), 1, 0));
    variants.push((format!("{cores} workers, no cache"), cores, 0));

    let mut runs: Vec<Vec<Run>> = variants.iter().map(|_| Vec::new()).collect();
    for round in 0..ROUNDS {
        for step in 0..variants.len() {
            let at = if round % 2 == 0 { step } else { variants.len() - 1 - step };
            let (_, workers, cache) = variants[at];
            let config = Config { workers: Some(workers), unpinned: false };
            runs[at].push(session(&cx, &config, |w| run(w, &trace, workers, cache)).expect("nobody cancels").0);
        }
    }
    let different = runs[0][0].different;
    assert!(runs.iter().flatten().all(|run| run.different == different), "the number of terms depends on the workers");
    println!("{different} different terms");

    type Part = (&'static str, fn(&Run) -> f64, fn(&Run) -> &Counts);
    let parts: [Part; 2] = [
        ("build", |run| run.build, |run| &run.counts),
        ("instantiate", |run| run.instantiate, |run| &run.instantiate_counts),
    ];
    for (part, time, counts) in parts {
        println!(
            "\n{part:<24}{:>10}{:>16}{:>10}{:>10}{:>10}{:>10}",
            "ms", "requests/µs", "speed", "cache", "session", "added"
        );
        let one = median(runs[0].iter().map(time));
        for ((name, _, _), runs) in variants.iter().zip(&runs) {
            let time = median(runs.iter().map(time));
            let counts = counts(&runs[0]);
            let all = requests(counts);
            let share = |count: u64| format!("{:.1}%", 100.0 * count as f64 / all);
            println!(
                "{name:<24}{:>10.2}{:>16.1}{:>9.1}×{:>10}{:>10}{:>10}",
                time * 1e3,
                all / time / 1e6,
                one / time,
                share(counts.cache),
                share(counts.session),
                share(counts.added)
            );
        }
    }
    Ok(())
}
