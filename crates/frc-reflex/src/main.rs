//! Generates code from exports.
//!
//! ```text
//! frc-reflex object EXPORT OUT    an ELF object with everything that this crate defines
//! frc-reflex skipped EXPORT...    what has no code yet, and how many functions are left out for it
//! frc-reflex time EXPORT...       how long decoding and code generation take, how much code there is, and how the time
//!                                 spreads over functions of different size
//! frc-reflex sinew EXPORT...      which functions the generator that starts from Sinew leaves to the other one, and why,
//!                                 and how long it takes
//! ```

use std::collections::BTreeMap;
use std::process::ExitCode;
use std::time::{Duration, Instant};

use frc_export::{Export, InstId, text};
use frc_reflex::a64::A64;
use frc_reflex::machine::Machine;
use frc_reflex::object::Target;
use frc_reflex::program::{Callee, Program};
use frc_reflex::sinew::functions::Functions;
use frc_reflex::x64::X64;
use frc_reflex::{Text, conventions, generate};
use frc_sinew::import::{self, Import, Importer};

type Outcome<T = ()> = Result<T, String>;

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let args: Vec<&str> = args.iter().map(String::as_str).collect();
    let done = match args[..] {
        ["object", export, out] => write_object(export, out),
        ["skipped", ref files @ ..] if !files.is_empty() => skipped(files),
        ["time", ref files @ ..] if !files.is_empty() => time(files),
        ["sinew", ref files @ ..] if !files.is_empty() => sinew(files),
        _ => {
            eprintln!("usage: frc-reflex object EXPORT OUT | skipped EXPORT... | time EXPORT... | sinew EXPORT...");
            return ExitCode::from(2);
        }
    };
    match done {
        Ok(()) => ExitCode::SUCCESS,
        Err(why) => {
            eprintln!("frc-reflex: {why}");
            ExitCode::FAILURE
        }
    }
}

fn read(file: &str) -> Outcome<Vec<u8>> {
    std::fs::read(file).map_err(|e| format!("{file}: {e}"))
}

fn open<'a>(file: &str, bytes: &'a [u8]) -> Outcome<Program<'a>> {
    Export::open(bytes).and_then(Program::new).map_err(|e| format!("{file}: {e}"))
}

fn target(p: &Program<'_>) -> Outcome<Target> {
    let triple = p.str(p.meta.target);
    Target::of(triple).ok_or_else(|| format!("no code for {triple}"))
}

fn all<M: Machine + Default>(p: &Program<'_>) -> Text {
    generate(p, &conventions::<M>(p), &mut M::default(), None, p.here())
}

fn text_of(p: &Program<'_>) -> Outcome<Text> {
    match target(p)? {
        Target::X64 => Ok(all::<X64>(p)),
        Target::A64 => Ok(all::<A64>(p)),
    }
}

/// The time for each function on its own, the best of three, with its bytes of code.
fn each<M: Machine + Default>(p: &Program<'_>) -> Vec<(Duration, u32, InstId)> {
    let (conventions, mut machine) = (conventions::<M>(p), M::default());
    let mut one = |inst| {
        let start = Instant::now();
        let text = generate(p, &conventions, &mut machine, None, [inst]);
        (start.elapsed(), text.functions.first().map(|function| function.frame.size))
    };
    let times = p.here().filter_map(|inst| {
        let (first, size) = one(inst);
        Some((first.min(one(inst).0).min(one(inst).0), size?, inst))
    });
    times.collect()
}

/// How the time spreads: by size of the code, and how much of it the slowest functions take.
fn spread(mut times: Vec<(Duration, u32, String)>) {
    let total = times.iter().map(|one| one.0).sum::<Duration>().as_secs_f64();
    println!("bytes of code   functions   share of time   ns per function   ns per byte");
    let mut from = 0;
    for to in [64, 256, 1024, 4096, u32::MAX] {
        let these = times.iter().filter(|one| (from..to).contains(&one.1));
        let (count, bytes, time) =
            these.fold((0, 0, 0.0), |sum, one| (sum.0 + 1, sum.1 + u64::from(one.1), sum.2 + one.0.as_secs_f64()));
        if count > 0 {
            let (each, byte) = (1e9 * time / f64::from(count), 1e9 * time / bytes.max(1) as f64);
            println!("from {from:<10}{count:10}{:15.1}%{each:18.0}{byte:14.2}", 100.0 * time / total);
        }
        from = to;
    }
    times.sort_by_key(|one| std::cmp::Reverse(one.0));
    let slowest = &times[..times.len().div_ceil(100)];
    let share = slowest.iter().map(|one| one.0).sum::<Duration>().as_secs_f64() / total;
    println!("the slowest 1% of the functions take {:.1}% of the time", 100.0 * share);
    for (time, bytes, name) in slowest.iter().take(5) {
        println!("  {time:?} for {bytes} bytes: {name}");
    }
}

fn write_object(file: &str, out: &str) -> Outcome {
    let bytes = read(file)?;
    let p = open(file, &bytes)?;
    let (text, object) = frc_reflex::object(&p, None, |_| false).map_err(|e| format!("{file}: {e}"))?;
    std::fs::write(out, object).map_err(|e| format!("{out}: {e}"))?;
    for (inst, why) in &text.skipped {
        println!("{}\t{}", p.instances[inst.index()].symbol.map_or("", |name| p.str(name)), why);
    }
    Ok(())
}

fn skipped(files: &[&str]) -> Outcome {
    let (mut why, mut unknown): (BTreeMap<String, u32>, BTreeMap<String, u32>) = Default::default();
    let (mut done, mut left) = (0, 0);
    for file in files {
        let bytes = read(file)?;
        let p = open(file, &bytes)?;
        let text = text_of(&p)?;
        done += text.functions.len();
        left += text.skipped.len();
        for (_, reason) in &text.skipped {
            *why.entry(reason.to_string()).or_default() += 1;
        }
        for (id, callee) in (0..).zip(&p.callees) {
            if *callee == Callee::Unknown && p.instances[id as usize].behind.is_none() {
                let name = text::instance(&p.export, InstId(id)).map_err(|e| e.to_string())?;
                *unknown.entry(name.split("::<").next().unwrap_or(&name).to_string()).or_default() += 1;
            }
        }
    }
    println!("{done} functions have code, {left} do not");
    let mut why: Vec<_> = why.into_iter().collect();
    why.sort_by_key(|(_, count)| std::cmp::Reverse(*count));
    for (reason, count) in why {
        println!("{count:8} {reason}");
    }
    println!("intrinsics without code, by the number of crates and types that name them");
    let mut unknown: Vec<_> = unknown.into_iter().collect();
    unknown.sort_by_key(|(_, count)| std::cmp::Reverse(*count));
    for (name, count) in unknown {
        println!("{count:8} {name}");
    }
    Ok(())
}

fn sinew(files: &[&str]) -> Outcome {
    let mut why: BTreeMap<String, u32> = BTreeMap::new();
    let (mut all, mut done, mut code) = (0, 0, 0);
    let (mut importing, mut everything) = (Duration::ZERO, Duration::ZERO);
    for file in files {
        let bytes = read(file)?;
        let p = open(file, &bytes)?;
        if target(&p)? != Target::X64 {
            return Err(format!("{file}: no code from Sinew for {}", p.str(p.meta.target)));
        }
        let source = import::Program::new(p.export).map_err(|e| format!("{file}: {e}"))?;
        let here: Vec<InstId> = p.here().collect();
        let mut best = [Duration::MAX; 2];
        for round in 0..3 {
            let (mut importer, mut old) = (Importer::new(&source), Import::default());
            let start = Instant::now();
            for inst in &here {
                old = importer.import(*inst, old).unwrap_or_default();
            }
            best[0] = best[0].min(start.elapsed());

            let mut functions = Functions::new(&p, &source);
            let start = Instant::now();
            let made: Vec<_> = here.iter().map(|inst| functions.code(*inst).map(|code| code.bytes.len())).collect();
            best[1] = best[1].min(start.elapsed());
            if round == 0 {
                all += made.len();
                done += made.iter().filter(|one| one.is_ok()).count();
                code += made.iter().flatten().sum::<usize>();
                made.into_iter().filter_map(Result::err).for_each(|reason| *why.entry(reason.into()).or_default() += 1);
            }
        }
        importing += best[0];
        everything += best[1];
    }
    println!("{done} of {all} functions have code, {code} bytes");
    let mut why: Vec<_> = why.into_iter().collect();
    why.sort_by_key(|(_, count)| std::cmp::Reverse(*count));
    for (reason, count) in why {
        println!("{count:8} {reason}");
    }
    let each = |time: Duration| time.as_nanos() as f64 / all.max(1) as f64;
    println!("{:.0} ns per function, {:.0} ns of them for the import", each(everything), each(importing));
    Ok(())
}

fn time(files: &[&str]) -> Outcome {
    let (mut decoding, mut generating) = (Duration::ZERO, Duration::ZERO);
    let (mut functions, mut code, mut relocations) = (0, 0, 0);
    let mut times = Vec::new();
    for file in files {
        let bytes = read(file)?;
        let mut best = [Duration::MAX; 2];
        for round in 0..5 {
            let start = Instant::now();
            let p = open(file, &bytes)?;
            best[0] = best[0].min(start.elapsed());
            let start = Instant::now();
            let text = text_of(&p)?;
            best[1] = best[1].min(start.elapsed());
            if round == 0 {
                functions += text.functions.len();
                code += text.code.len();
                relocations += text.relocations.len();
            }
        }
        decoding += best[0];
        generating += best[1];
        let p = open(file, &bytes)?;
        let each = match target(&p)? {
            Target::X64 => each::<X64>(&p),
            Target::A64 => each::<A64>(&p),
        };
        let name = |inst: usize| p.instances[inst].symbol.map_or(String::new(), |name| p.str(name).to_string());
        times.extend(each.into_iter().map(|(time, bytes, inst)| (time, bytes, name(inst.index()))));
    }
    println!("{functions} functions, {code} bytes of code, {relocations} relocations");
    println!("decoding {decoding:?}, generating {generating:?}");
    println!("{:.0} ns per function", generating.as_nanos() as f64 / functions.max(1) as f64);
    println!("{:.1} MB of code per second", code as f64 / generating.as_secs_f64() / 1e6);
    spread(times);
    Ok(())
}
