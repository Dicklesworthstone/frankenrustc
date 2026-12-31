//! Sinew's importer has to make a sound body out of every function that rustc compiles, or to name what it does not know.
//!
//! That a body is sound does not say that it does the same as the function. Only running it can show that.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, Instant};

use frc_export as x;
use frc_sinew::import::{Import, Importer, Program, Target};
use frc_sinew::ops::{Op, Word};
use frc_sinew::{Body, Fault, NONE, Named, Names, verify};

/// What became of the functions of some crates.
#[derive(Default)]
struct Count {
    functions: usize,
    sound: usize,
    instructions: usize,
    operations: BTreeSet<&'static str>,
    /// How many functions need a construct that the importer does not know, by its name, and one of them.
    refused: BTreeMap<String, (usize, String)>,
    /// Bodies that the verifier does not take.
    flaws: Vec<String>,
    took: Duration,
}

impl Count {
    /// Imports all functions of a crate, and hands the sound bodies on.
    fn add(&mut self, file: &[u8], mut with: impl FnMut(&str, &mut Body)) {
        let export = x::Export::open(file).expect("Igor writes this version");
        export.check().expect("Igor writes no dangling references");
        let program = Program::new(export).unwrap();
        let mut importer = Importer::new(&program);
        let mut old = Import::default();
        for inst in program.here() {
            self.functions += 1;
            let symbol = program.instance(inst).symbol.map(|symbol| program.export.str(symbol).unwrap());
            let symbol = symbol.unwrap_or("a function without a symbol");
            let begin = Instant::now();
            let result = importer.import(inst, std::mem::take(&mut old));
            self.took += begin.elapsed();
            match result {
                Err(missing) => {
                    let (count, _) = self.refused.entry(missing.to_string()).or_insert((0, symbol.to_owned()));
                    *count += 1;
                }
                Ok(mut import) => {
                    self.instructions += import.body.insts.len();
                    self.operations.extend(import.body.insts.iter().map(|inst| inst.op.row().name));
                    if std::env::var("FRC_PRINT").is_ok_and(|wanted| symbol.contains(&wanted)) {
                        println!("{symbol}\n{}", frc_sinew::print(&import.body, &Links(&program)));
                    }
                    match verify(&import.body) {
                        Ok(()) => {
                            self.sound += 1;
                            with(symbol, &mut import.body);
                        }
                        Err(flaw) => {
                            let inst = flaw.value.map(|value| import.body.inst(value));
                            self.flaws.push(format!("{symbol}: {flaw}: {inst:?}"));
                        }
                    }
                    old = import;
                }
            }
        }
        let refused: usize = self.refused.values().map(|(count, _)| count).sum();
        assert_eq!(self.functions, self.sound + refused + self.flaws.len(), "every function counts once");
    }

    fn report(&self) -> String {
        let mut text = format!(
            "{} functions, {} sound with {} instructions of {} kinds, {} unsound, imported in {:.1?}\n",
            self.functions,
            self.sound,
            self.instructions,
            self.operations.len(),
            self.flaws.len(),
            self.took,
        );
        let mut refused: Vec<_> = self.refused.iter().collect();
        refused.sort_by_key(|(_, (count, _))| std::cmp::Reverse(*count));
        for (name, (count, symbol)) in refused {
            text += &format!("{count:>7} {name}, as in {symbol}\n");
        }
        text
    }
}

/// Shows functions by their symbols.
struct Links<'p, 'a>(&'p Program<'a>);

impl Names for Links<'_, '_> {
    fn name(&self, what: Named, number: u32) -> String {
        let symbol = |inst| self.0.instance(inst).symbol.map(|symbol| self.0.export.str(symbol).unwrap());
        match Target::of(number) {
            Some(Target::Instance(inst)) if what == Named::Link => symbol(inst).unwrap_or("nameless").to_owned(),
            Some(target) if what == Named::Link => format!("{target:?}").replace(['(', ')'], "_"),
            _ => number.to_string(),
        }
    }

    fn number(&mut self, _: Named, _: &str) -> Option<u32> {
        None
    }
}

/// Compiles a program with Igor and returns the export.
fn export(program: &str, run: &str, flags: &[&str]) -> Vec<u8> {
    let out = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("import-{run}"));
    std::fs::create_dir_all(&out).unwrap();
    // What an earlier run has left here must not count if Igor writes nothing now.
    let file = out.join(Path::new(program).file_name().unwrap()).with_extension("frcx");
    std::fs::write(&file, "").unwrap();
    let mut igor = Command::new(env!("CARGO_BIN_EXE_frc-igor"));
    igor.current_dir(env!("CARGO_MANIFEST_DIR")).env("RUSTC_ICE", "0").env("FRC_IGOR_PHASES", "runtime");
    igor.arg(format!("tests/{program}.rs")).arg("--emit=obj").args(flags);
    let done = igor.arg("--out-dir").arg(&out).output().unwrap();
    assert!(done.status.success(), "{program}: {}", String::from_utf8_lossy(&done.stderr));
    std::fs::read(file).unwrap()
}

/// Programs that use every construct, compiled in the ways that change what rustc hands on.
fn exports(of: &str) -> Vec<Vec<u8>> {
    const LIBRARY: &[&str] = &["--edition=2024", "--crate-type=rlib", "-Cdebug-assertions=on"];
    const OPTIMIZED: &[&str] = &["--edition=2024", "--crate-type=rlib", "-Copt-level=3"];
    const ABORTS: &[&str] = &["--edition=2024", "--crate-type=rlib", "-Cpanic=abort"];
    const COUNTED: &[&str] =
        &["--edition=2024", "--crate-type=rlib", "-Cpanic=abort", "-Cinstrument-coverage", "-Zno-profiler-runtime"];
    const PROGRAM: &[&str] = &["--edition=2024"];
    let all = [
        ("programs/constructs", "library", LIBRARY),
        ("programs/constructs", "optimized", OPTIMIZED),
        ("programs/shapes", "aborts", ABORTS),
        ("programs/shapes", "counted", COUNTED),
        ("run/data", "data", PROGRAM),
        ("run/ends", "ends", PROGRAM),
        ("run/floats", "floats", PROGRAM),
        ("run/ints", "ints", PROGRAM),
        ("run/lines", "lines", PROGRAM),
        ("run/maps", "maps", PROGRAM),
        ("run/packed", "packed", PROGRAM),
        ("run/panics", "panics", PROGRAM),
        ("run/shared", "shared", PROGRAM),
    ];
    // Tests run at the same time and must not write to the same folder.
    all.iter().map(|(program, run, flags)| export(program, &format!("{of}-{run}"), flags)).collect()
}

#[test]
fn every_function_is_imported_or_says_why_not() {
    let mut all = Count::default();
    for file in exports("all") {
        all.add(&file, |_, _| ());
    }
    println!("{}", all.report());
    assert!(all.flaws.is_empty(), "{:#?}", all.flaws);
    // What the programs contain on purpose and the importer does not know yet.
    let refused: Vec<_> = all.refused.keys().map(String::as_str).collect();
    let jumps = "inline assembly that jumps to a block of Rust";
    assert_eq!(refused, ["a counter of test coverage", "a naked function", "a tail call", jumps], "{}", all.report());
}

/// Somebody who forgets where a call goes when it unwinds also forgets what has to be dropped there.
#[test]
fn a_lost_cleanup_is_noticed() {
    let mut lost = 0;
    let mut all = Count::default();
    for file in exports("lost") {
        all.add(&file, |symbol, body| {
            for at in 0..body.insts.len() {
                let words = body.insts[at].op.row().words;
                let Some(cold) = words.iter().position(|word| *word == Word::Cold) else { continue };
                let edge = std::mem::replace(&mut body.insts[at].words[cold], NONE);
                if edge != NONE {
                    lost += 1;
                    let flaw = verify(body).expect_err(symbol);
                    let here = flaw.value.is_some_and(|value| value.index() == at);
                    let is_named = here && flaw.fault == Fault::MissingCleanup || flaw.fault == Fault::Unreached;
                    assert!(is_named, "{symbol}: {flaw}");
                }
                body.insts[at].words[cold] = edge;
            }
            assert_eq!(verify(body), Ok(()), "{symbol} is whole again");
        });
    }
    assert!(lost > 1000, "only {lost} ways into a cleanup");
}

/// Imports the exports of a whole project. `FRC_EXPORTS` names their folder. With `FRC_PRINT`, bodies whose symbol
/// contains that text are printed.
#[test]
#[ignore = "needs a folder with exports"]
fn projects() {
    let folder = PathBuf::from(std::env::var_os("FRC_EXPORTS").expect("FRC_EXPORTS names a folder"));
    let mut files: Vec<_> = std::fs::read_dir(folder).unwrap().map(|file| file.unwrap().path()).collect();
    files.retain(|file| file.extension().is_some_and(|ending| ending == "frcx"));
    files.sort();
    assert!(!files.is_empty(), "there are no exports");
    let mut all = Count::default();
    for file in &files {
        all.add(&std::fs::read(file).unwrap(), |_, _| ());
    }
    println!("{} crates: {}", files.len(), all.report());
    let unused: Vec<_> = Op::ALL.iter().map(|op| op.row().name).filter(|name| !all.operations.contains(name)).collect();
    println!("{} operations are in no body: {}", unused.len(), unused.join(" "));
    for flaw in all.flaws.iter().take(40) {
        println!("{flaw}");
    }
    assert!(all.flaws.is_empty(), "{} bodies are not sound", all.flaws.len());
}
