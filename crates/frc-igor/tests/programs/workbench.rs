//! `frc-workbench` makes programs from the exports alone. They have to do the same as those that `rustc`'s back end made in
//! the same compilation.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::LazyLock;

use asupersync::runtime::RuntimeBuilder;
use asupersync::types::Budget;
use frc_export::Export;
use frc_reflex::machine::Symbol;
use frc_spark::{Config, Worker, session};
use frc_workbench::{Crates, build, discover, link, objects};

use crate::{BUILT, Order, TARGET, cargo, export, written};

/// A finished build that programs can be made from once more.
struct Build {
    package: &'static str,
    /// Where the programs of `rustc` are.
    folder: PathBuf,
    /// The exports of the libraries.
    libraries: Vec<PathBuf>,
    /// What the C compiler gets.
    others: Vec<String>,
}

impl Build {
    /// `files` are the libraries without their endings.
    fn new(package: &'static str, folder: PathBuf, files: &BTreeSet<PathBuf>, others: &[&str]) -> Self {
        let is = |file: &&PathBuf, name: &str| file.file_name().unwrap().to_str().unwrap().starts_with(name);
        // It has functions that are written in assembly, so it is linked as rustc made it.
        let finished = files.iter().filter(|file| is(file, "libcompiler_builtins-"));
        let finished = finished.map(|file| format!("{}.rlib", file.display()));
        let ours = files.iter().filter(|file| !is(file, "libcompiler_builtins-"));
        Build {
            package,
            folder,
            libraries: ours.map(|file| export(file)).collect(),
            others: finished.chain(others.iter().map(|word| word.to_string())).collect(),
        }
    }

    /// The program comes first, and then what it is made of.
    fn order(&self, name: &str, folder: &str) -> frc_workbench::Order {
        let own = crate::export_of(&self.folder, self.package, name);
        let folder = self.folder.join(folder);
        std::fs::create_dir_all(&folder).unwrap();
        frc_workbench::Order {
            exports: [own].into_iter().chain(self.libraries.iter().cloned()).collect(),
            output: folder.join(name),
            others: self.others.clone(),
        }
    }

    /// Makes a program. Returns its file, what the driver says, and the functions.
    fn make(&self, name: &str, folder: &str, workers: Option<usize>) -> (PathBuf, Vec<String>, Vec<String>) {
        let order = self.order(name, folder);
        let mut lines = Vec::new();
        let mut says = |line| lines.push(line);
        let functions = in_session(workers, |w| build(w, &order, &mut says, |crates, parts| crates.list(parts)));
        let functions = functions.unwrap_or_else(|why| panic!("{name}: {why}")); // ubs:ignore - a test fails like this
        println!("{name}\n  {}", lines.join("\n  "));
        (order.output, lines, functions)
    }

    fn same(&self, name: &str, ours: &Path, args: &[&str]) {
        let theirs = outcome(&self.folder.join(name), args);
        assert_ne!(theirs.1, crate::BETWEEN, "{name} {args:?} writes nothing, so this says little");
        assert_eq!(outcome(ours, args), theirs, "{name} {args:?}");
    }
}

/// The programs of `tests/bare`, which have no `std`. A panic ends them.
static BARE: LazyLock<Build> = LazyLock::new(|| {
    let mut manifest = String::from(
        "[package]\nname = \"bare\"\nedition = \"2024\"\n\n[workspace]\n\n[profile.dev]\npanic = \"abort\"\n",
    );
    let names = TEN.iter().map(|(name, _)| *name).chain(["lonely", "assembly"]);
    for name in names {
        let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/bare").join(name).with_extension("rs");
        // The harness for tests needs `std`.
        manifest += &format!("\n[[bin]]\nname = \"{name}\"\npath = {path:?}\ntest = false\n");
    }
    let home = crate::home("bare", &manifest);
    let target = home.join("target");
    let messages = cargo(&home, &["build", "-Zbuild-std=core"], &target);
    let files = crate::files(&messages, &target);
    assert_eq!(files.len(), 2, "`core` and `compiler_builtins`: {files:?}");
    Build::new("bare", target.join(TARGET).join("debug"), &files, &["-lc"])
});

/// The programs of `tests/run` with all of the standard library.
static WHOLE: LazyLock<Build> = LazyLock::new(|| {
    let libraries = ["-lgcc_s", "-lutil", "-lrt", "-lpthread", "-lm", "-ldl", "-lc"];
    Build::new("programs", BUILT.folder.clone(), &BUILT.files, &libraries)
});

fn in_session<R: Send>(workers: Option<usize>, work: impl FnOnce(&Worker) -> R + Send) -> R {
    let runtime = RuntimeBuilder::new().worker_threads(1).enable_platform_reactor(false).build().unwrap();
    let cx = runtime.handle().request_cx_with_budget(Budget::INFINITE);
    // Other tests run at the same time.
    session(&cx, &Config { workers, unpinned: true }, work).unwrap().0
}

/// How a program ends and what it writes.
fn outcome(program: &Path, args: &[&str]) -> (String, String) {
    let mut run = Command::new("timeout"); // ubs:ignore - runs what was built above
    run.args(["-s", "KILL", "20", "prlimit", "--core=1"]).arg(program).args(args).env_clear();
    // Some programs say where they were started.
    let run = run.current_dir("/").output().unwrap();
    assert_ne!(run.status.code(), Some(137), "{} {args:?} takes too long", program.display());
    (run.status.to_string(), written(&run.stdout, &run.stderr, Order::Fixed))
}

/// These programs, and the largest number that each of them takes as an argument.
const TEN: [(&str, u32); 10] = [
    ("cells", 0),
    ("faults", 17),
    ("hello", 0),
    ("numbers", 0),
    ("shapes", 0),
    ("sorting", 0),
    ("tasks", 0),
    ("trees", 0),
    ("wide", 0),
    ("words", 0),
];

#[test]
fn ten_programs_without_std() {
    for (name, last) in TEN {
        let (ours, lines, functions) = BARE.make(name, "ours", None);
        for which in 0..=last {
            BARE.same(name, &ours, &[&which.to_string()]);
        }
        let stages: Vec<_> = lines.iter().map(|line| line.split_once(": ").unwrap()).collect();
        let names = stages.iter().map(|(stage, _)| *stage);
        assert!(names.eq(["read", "open", "discover", "objects", "link"]), "{lines:?}");
        assert!(stages.iter().all(|(_, what)| what.contains(" ms, ")), "{lines:?}");
        assert!(stages[2].1.contains(&format!(" {} functions ", functions.len())), "{lines:?}");
        let core: Vec<_> = functions.iter().filter(|line| line.starts_with("core ")).collect();
        println!("  {} of {} functions come from core", core.len(), functions.len());
        // The name of a crate is part of every symbol that has something from it.
        assert!(core.iter().all(|line| line.contains("_4core")), "{core:?}");
        assert!(!core.is_empty() && core.len() < functions.len(), "{functions:?}");
    }
}

#[test]
fn one_function() {
    let (ours, lines, functions) = BARE.make("lonely", "ours", None);
    let [function] = &functions[..] else { panic!("{functions:?}") };
    assert!(function.starts_with("lonely ") && function.ends_with(" lonely main"), "{function}");
    assert!(lines[2].ends_with("0 statics, 0 names from elsewhere"), "{lines:?}");
    assert_eq!(outcome(&ours, &[]), ("exit status: 7".into(), crate::BETWEEN.into()));
    assert_eq!(outcome(&BARE.folder.join("lonely"), &[]).0, "exit status: 7");
}

/// One program of `tests/run` is missing: `shared` has assembly outside of functions.
#[test]
fn programs_with_all_of_std() {
    let numbers = |range: std::ops::RangeInclusive<u32>| range.map(|n| n.to_string()).collect::<Vec<_>>();
    // One of the ends is a stack that is too small, and how far that gets is up to the code.
    let ends = numbers(0..=29).into_iter().filter(|end| end != "19").collect();
    let threads = ["exit", "abort", "destructor"].map(String::from).to_vec();
    let programs = [
        ("assembly", numbers(0..=2)),
        ("atomics", numbers(20..=20)),
        ("data", numbers(0..=0)),
        ("ends", ends),
        ("floats", numbers(0..=0)),
        ("ints", vec!["i64".into(), "u128".into(), "others".into()]),
        ("maps", numbers(0..=0)),
        ("packed", numbers(0..=0)),
        ("panics", numbers(0..=9)),
        ("places", vec!["file".into()]),
        ("processor", vec!["prefetches".into()]),
        ("threads", threads),
    ];
    for (name, args) in programs {
        let (ours, ..) = WHOLE.make(name, "ours", None);
        for arg in args {
            WHOLE.same(name, &ours, &[&arg]);
        }
    }
}

/// `rustc` makes instructions of these that this processor may not have, so its program cannot be asked. Ours does without
/// them, and compares each result with what a loop finds.
#[test]
fn permutations_need_no_large_registers() {
    let (ours, ..) = WHOLE.make("processor", "permutations", None);
    let right = format!("{}{}", "true\n".repeat(18), crate::BETWEEN);
    assert_eq!(outcome(&ours, &["permutations"]), ("exit status: 0".into(), right));
}

/// Whoever calls the driver need not know what belongs to the program. Here it gets everything that a build has made: other
/// programs, the build script, the macro, and all crates of the library once more.
#[test]
fn the_driver_finds_the_crates_of_a_program() {
    let mut order = WHOLE.order("derived", "everything");
    let own = std::fs::read(&order.exports[0]).unwrap();
    let own = Export::open(&own).unwrap();
    let known: Vec<_> = own.meta().unwrap().externs.iter().map(|one| own.str(one.name).unwrap()).collect();
    // The program names both, so its list alone says too much.
    assert!(known.contains(&"macros") && known.contains(&"std"), "{known:?}");
    let is = |file: &Path, name: &str| file.file_name().unwrap().to_str().unwrap().starts_with(name);
    for name in ["macros", "build_script_build", "threads", "std", "panic_abort", "panic_unwind"] {
        assert!(BUILT.everything.iter().any(|file| is(file, name)), "{name} is not in {:?}", BUILT.everything);
    }
    // Its archive is linked instead.
    order.exports.extend(BUILT.everything.iter().filter(|file| !is(file, "compiler_builtins")).cloned());

    let (alone, _, expected) = WHOLE.make("derived", "ours", None);
    let functions = in_session(None, |w| build(w, &order, &mut |_| {}, |crates, parts| crates.list(parts))).unwrap();
    assert_eq!(functions, expected);
    assert!(std::fs::read(&order.output).unwrap() == std::fs::read(alone).unwrap());
    WHOLE.same("derived", &order.output, &[]);
}

#[test]
fn the_schedule_does_not_matter() {
    let [first, others @ ..] = [1, 2, 3, 8, 8].map(|workers| {
        let (program, _, functions) = WHOLE.make("data", &format!("ours-{workers}"), Some(workers));
        (std::fs::read(program).unwrap(), functions)
    });
    assert!(first.1.len() > 10_000, "{}", first.1.len());
    assert!(others.iter().all(|other| *other == first));
}

/// The error names the function and the operation. An older program must not stay, because somebody could take it for the
/// new one.
#[test]
fn an_operation_without_code_stops_the_driver() {
    let order = BARE.order("assembly", "refused");
    std::fs::write(&order.output, "an older program").unwrap();
    let mut lines = Vec::new();
    let error = in_session(None, |w| build(w, &order, &mut |line| lines.push(line), |_, _| {})).unwrap_err();
    let (before, function) = error.split_once("\n  ").unwrap();
    assert_eq!(before, "no code for 1 functions:");
    let (symbol, why) = function.split_once(": ").unwrap();
    assert!(symbol.contains("8assembly4spin"), "{symbol}");
    assert_eq!(why, "inline assembly: the instruction `fninit`");
    assert_eq!(lines.len(), 2, "{lines:?}");
    assert!(!order.output.exists());
}

/// Seeded defect: two calls of `main` lead to each other's function.
#[test]
fn swapped_calls_are_noticed() {
    let order = BARE.order("hello", "swapped");
    let files: Vec<Vec<u8>> = order.exports.iter().map(|file| std::fs::read(file).unwrap()).collect();
    let files: Vec<&[u8]> = files.iter().map(Vec::as_slice).collect();
    let theirs = outcome(&BARE.folder.join("hello"), &[]);
    let swapped = theirs.1.replace("Hello\nfrom no std\n", "from no std\nHello\n");
    assert_ne!(swapped, theirs.1);
    for (swaps, expected) in [(false, &theirs.1), (true, &swapped)] {
        in_session(None, |w| {
            let crates = Crates::open(w, &files).unwrap();
            let mut parts = discover(w, &crates).unwrap();
            // The program is the first crate, and no other function of it calls as many.
            let functions = &mut parts.crates[0].functions;
            let main = functions.iter_mut().max_by_key(|made| made.code.relocations.len()).unwrap();
            let calls = main.code.relocations.iter_mut().map(|relocation| &mut relocation.to);
            let mut calls = calls.filter(|to| matches!(to, Symbol::Function(_)));
            let (first, second) = (calls.next().unwrap(), calls.next().unwrap());
            assert_ne!(first, second);
            if swaps {
                std::mem::swap(first, second);
            }
            link(w, &objects(w, &crates, &parts).unwrap(), &order.output, &order.others, || {}).unwrap();
        });
        let ours = outcome(&order.output, &[]);
        assert_eq!((&ours.0, &ours.1), (&theirs.0, expected));
        assert_eq!(ours == theirs, !swaps);
    }
}
