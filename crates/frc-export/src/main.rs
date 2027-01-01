//! Looks into export files.
//!
//! ```text
//! frc-export check FILE...        validate every record and reference, and find every field in a layout
//! frc-export uses FILE...         how often each MIR construct occurs in the bodies and links of all files together
//! frc-export info FILE            what the file holds
//! frc-export list FILE            the instances rustc generates in this crate, with their symbols
//! frc-export show FILE [PART]     bodies whose name contains PART, as written
//! frc-export code FILE [PART]     instances whose name contains PART, with types and callees filled in
//! frc-export calls FILE [PART]    how each instance is called, with those of other crates
//! frc-export layouts FILE [PART]  size and shape of the types whose name contains PART
//! ```

use std::collections::BTreeMap;
use std::io::Write;
use std::process::ExitCode;

use frc_export::text::{self, Printer};
use frc_export::*;

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let (Some(command), files) = (args.first(), args.get(1..).unwrap_or_default()) else {
        eprintln!("usage: frc-export check|uses|info|list|show|code|calls|layouts FILE [PART]");
        return ExitCode::from(2);
    };
    let part = files.get(1).map_or("", String::as_str);
    let mut failed = false;
    let mut out = std::io::BufWriter::new(std::io::stdout().lock());
    let mut used = BTreeMap::new();
    let files = if ["check", "uses"].contains(&command.as_str()) { files } else { files.get(..1).unwrap_or_default() };
    if files.is_empty() {
        eprintln!("frc-export: no file given");
        return ExitCode::from(2);
    }
    for file in files {
        let result = std::fs::read(file).map_err(|e| e.to_string()).and_then(|bytes| {
            let export = Export::open(&bytes).map_err(|e| e.to_string())?;
            let text = match command.as_str() {
                "check" => {
                    let good = |(_, Found { instances, places })| {
                        format!("{file}: good, with {instances} instances and {places} places in them\n")
                    };
                    return Tables::checked(export).map(good).map_err(|flaw| match flaw.at {
                        At::Record("Instance", n) | At::Code { inst: Some(InstId(n)), .. } => {
                            format!("{flaw}, in {}", text::instance(&export, InstId(n)).unwrap_or_default())
                        }
                        _ => flaw.to_string(),
                    });
                }
                "uses" => uses(&export, &mut used).map(|()| String::new()),
                "info" => info(&export),
                "list" => list(&export),
                "show" => show(&export, part),
                "code" => code(&export, part),
                "calls" => calls(&export, part),
                "layouts" => layouts(&export, part),
                other => return Err(format!("unknown command {other}")),
            };
            text.map_err(|e| e.to_string())
        });
        match result {
            Ok(text) => {
                // A closed pipe, as from `head`, is not an error worth reporting.
                if out.write_all(text.as_bytes()).is_err() {
                    return ExitCode::SUCCESS;
                }
            }
            Err(why) => {
                eprintln!("{file}: {why}");
                failed = true;
            }
        }
    }
    for ((of, variant), times) in used {
        let _ = writeln!(out, "{times:>10} {of}::{variant}");
    }
    let _ = out.flush();
    ExitCode::from(u8::from(failed))
}

type Used = BTreeMap<(&'static str, &'static str), u64>;

/// Counts constructs in what the back end receives: runtime bodies and the links of the instances.
fn uses(x: &Export<'_>, used: &mut Used) -> Result<(), Fault> {
    let mut count = |part: &dyn Part| {
        let (of, variant) = part.name();
        if !variant.is_empty() {
            *used.entry((of, variant)).or_default() += 1;
        }
    };
    for body in x.table::<Body>().iter() {
        let body = body?;
        if body.phase == Phase::Runtime {
            body.visit(&mut count);
        }
    }
    for instance in x.table::<Instance>().iter() {
        if let Some(filled) = instance?.filled {
            filled.visit(&mut count);
        }
    }
    Ok(())
}

fn info(x: &Export<'_>) -> Result<String, Fault> {
    let meta = x.meta()?;
    let instances = x.table::<Instance>();
    let mut here = 0;
    for instance in instances.iter() {
        here += u32::from(instance?.here);
    }
    let mut out = format!(
        "{} {:?}: {} bodies built and {} constants promoted from them, {} body records, {here} instances here of {} \
         named, {} types, {} layouts, {} allocations\n",
        x.str(meta.crate_name)?,
        meta.verdict,
        meta.built,
        meta.promoted,
        x.table::<Body>().len(),
        instances.len(),
        x.table::<Type>().len(),
        x.table::<Layout>().len(),
        x.table::<Alloc>().len(),
    );
    let mut sizes: Vec<_> = x.sizes().filter(|(_, bytes)| *bytes > 0).collect();
    sizes.sort_by_key(|(_, bytes)| std::cmp::Reverse(*bytes));
    let sizes: Vec<_> = sizes.iter().map(|(name, bytes)| format!("{name} {bytes}")).collect();
    out += &format!("  bytes: {}\n", sizes.join(", "));
    for rejection in x.table::<Rejection>().iter() {
        let rejection = rejection?;
        let code = rejection.code.map_or(Ok("error"), |code| x.str(code))?;
        let place = match rejection.place {
            Some(at) => format!("{}:{}:{}", x.str(at.file)?, at.line, at.column),
            None => "no place".into(),
        };
        out += &format!("  {code} at {place}: {}\n", x.str(rejection.message)?);
    }
    for shim in &meta.shims {
        let to = shim.to.map_or(Ok("nothing"), |to| x.str(to))?;
        out += &format!("  added by rustc: {} leads to {to}\n", x.str(shim.symbol)?);
    }
    for omitted in &meta.omitted {
        out += &format!("  not exported: {} ({} places)\n", x.str(omitted.what)?, omitted.places);
    }
    Ok(out)
}

fn list(x: &Export<'_>) -> Result<String, Fault> {
    let mut out = String::new();
    for (id, instance) in x.table::<Instance>().iter().enumerate() {
        let instance = instance?;
        if instance.here {
            let symbol = instance.symbol.map_or(Ok(""), |symbol| x.str(symbol))?;
            out += &format!("{symbol} {}\n", text::instance(x, InstId(id as u32))?);
        }
    }
    Ok(out)
}

/// All instances the crate names, with how each is called. Virtual calls and code from other crates are among them.
fn calls(x: &Export<'_>, part: &str) -> Result<String, Fault> {
    let mut out = String::new();
    for (id, instance) in x.table::<Instance>().iter().enumerate() {
        let instance = instance?;
        let name = text::instance(x, InstId(id as u32))?;
        if !name.contains(part) {
            continue;
        }
        let from = if instance.here { "here" } else { "elsewhere" };
        out += &format!("{name} // {from}\n  symbol {}\n", instance.symbol.map_or(Ok("none"), |symbol| x.str(symbol))?);
        if let Some(behind) = instance.behind {
            out += &format!("  behind it {}\n", text::instance(x, behind)?);
        }
        if let Some(abi) = instance.abi {
            let abi = x.table::<Abi>().get(abi.0)?;
            let unwind = if abi.can_unwind { "can unwind" } else { "never unwinds" };
            out += &format!("  convention {}, {unwind}\n", x.str(abi.convention)?);
            for pass in &abi.args {
                out += &format!("  argument {}: {:?}\n", text::ty(x, pass.ty)?, pass.mode);
            }
            out += &format!("  result {}: {:?}\n", text::ty(x, abi.ret.ty)?, abi.ret.mode);
        }
    }
    Ok(out)
}

fn layouts(x: &Export<'_>, part: &str) -> Result<String, Fault> {
    let mut out = String::new();
    for layout in x.table::<Layout>().iter() {
        let layout = layout?;
        let name = text::ty(x, layout.ty)?;
        if name.contains(part) {
            out += &format!("{name}\n  {layout:?}\n");
        }
    }
    Ok(out)
}

fn show(x: &Export<'_>, part: &str) -> Result<String, Fault> {
    let mut out = String::new();
    for id in 0..x.table::<Body>().len() {
        let body = x.table::<Body>().get(id)?;
        if text::code(x, &body.code)?.contains(part) {
            out += &Printer::generic(*x, BodyId(id))?.print()?;
            out.push('\n');
        }
    }
    Ok(out)
}

fn code(x: &Export<'_>, part: &str) -> Result<String, Fault> {
    let mut out = String::new();
    for id in (0..x.table::<Instance>().len()).map(InstId) {
        let name = text::instance(x, id)?;
        if name.contains(part)
            && let Some(printer) = Printer::instance(*x, id)?
        {
            out += &format!("// {name}\n{}\n", printer.print()?);
        }
    }
    Ok(out)
}
