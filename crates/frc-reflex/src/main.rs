//! Generates code from exports.
//!
//! ```text
//! frc-reflex object EXPORT OUT    an ELF object with everything that this crate defines
//! frc-reflex skipped EXPORT...    what has no code yet, and how many functions are left out for it
//! frc-reflex time EXPORT...       how long decoding and code generation take, and how much code there is
//! ```

use std::collections::BTreeMap;
use std::process::ExitCode;
use std::time::{Duration, Instant};

use frc_export::{Export, InstId, text};
use frc_reflex::machine::Machine;
use frc_reflex::object::{self, Target};
use frc_reflex::program::{Callee, Program};
use frc_reflex::x64::X64;
use frc_reflex::{Text, conventions, extra, generate};

type Outcome<T = ()> = Result<T, String>;

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let args: Vec<&str> = args.iter().map(String::as_str).collect();
    let done = match args[..] {
        ["object", export, out] => write_object(export, out),
        ["skipped", ref files @ ..] if !files.is_empty() => skipped(files),
        ["time", ref files @ ..] if !files.is_empty() => time(files),
        _ => {
            eprintln!("usage: frc-reflex object EXPORT OUT | skipped EXPORT... | time EXPORT...");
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
    generate(p, &conventions::<M>(p), &mut M::default(), p.here())
}

fn text_of(p: &Program<'_>) -> Outcome<Text> {
    match target(p)? {
        Target::X64 => Ok(all::<X64>(p)),
        Target::A64 => Err("no code for AArch64 yet".to_string()),
    }
}

fn write_object(file: &str, out: &str) -> Outcome {
    let bytes = read(file)?;
    let p = open(file, &bytes)?;
    let text = text_of(&p)?;
    let extra = extra(&p, &mut X64::default()).map_err(|why| why.0.to_string())?;
    let object = object::write(&p, target(&p)?, &text, &extra).map_err(|why| why.to_string())?;
    std::fs::write(out, object).map_err(|e| format!("{out}: {e}"))?;
    for (inst, why) in &text.skipped {
        println!("{}\t{}", p.instances[inst.index()].symbol.map_or("", |name| p.str(name)), why.0);
    }
    Ok(())
}

fn skipped(files: &[&str]) -> Outcome {
    let (mut why, mut unknown): (BTreeMap<&str, u32>, BTreeMap<String, u32>) = Default::default();
    let (mut done, mut left) = (0, 0);
    for file in files {
        let bytes = read(file)?;
        let p = open(file, &bytes)?;
        let text = text_of(&p)?;
        done += text.functions.len();
        left += text.skipped.len();
        for (_, reason) in &text.skipped {
            *why.entry(reason.0).or_default() += 1;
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

fn time(files: &[&str]) -> Outcome {
    let (mut decoding, mut generating) = (Duration::ZERO, Duration::ZERO);
    let (mut functions, mut code, mut relocations) = (0, 0, 0);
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
    }
    println!("{functions} functions, {code} bytes of code, {relocations} relocations");
    println!("decoding {decoding:?}, generating {generating:?}");
    println!("{:.0} ns per function", generating.as_nanos() as f64 / functions.max(1) as f64);
    println!("{:.1} MB of code per second", code as f64 / generating.as_secs_f64() / 1e6);
    Ok(())
}
