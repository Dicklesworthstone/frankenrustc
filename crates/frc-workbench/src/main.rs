//! `frc-workbench`: makes a program for x86-64 Linux from Igor's exports of its crates. For trying the stages, not for users.
//!
//! `frc-workbench -o PROGRAM [--list] [--threads=N] EXPORT... -- LINKER-ARGUMENT...`
//!
//! The arguments after `--` are for the C compiler, which knows how to link here: libraries such as `-lc`, and archives
//! with what has no export. Each stage says how long it took and what it did. `--list` also names each function: the crate
//! that it comes from, its size, the crate that has its code, and its symbol.

use std::convert::Infallible;
use std::process::ExitCode;

use asupersync::runtime::RuntimeBuilder;
use asupersync::types::Budget;
use frc_spark::{Config, session};
use frc_workbench::{Order, build};

fn main() -> ExitCode {
    let Err(why) = run();
    eprintln!("frc-workbench: error: {why}");
    ExitCode::FAILURE
}

/// Ends the process when the program is there. It returns only if something went wrong.
fn run() -> Result<Infallible, String> {
    let mut order = Order::default();
    let (mut lists, mut workers) = (false, None);
    let mut words = std::env::args().skip(1);
    while let Some(word) = words.next() {
        match &*word {
            "-o" => order.output = words.next().unwrap_or_default().into(),
            "--list" => lists = true,
            "--" => order.others.extend(words.by_ref()),
            _ => match word.strip_prefix("--threads=") {
                Some(count) => workers = Some(count.parse().map_err(|_| format!("no number: {count}"))?),
                None if word.starts_with('-') => return Err(format!("no such option: {word}")),
                None => order.exports.push(word.into()),
            },
        }
    }
    if order.output.as_os_str().is_empty() {
        return Err("`-o` has to say where the program goes".into());
    }

    let runtime = RuntimeBuilder::new().worker_threads(1).enable_platform_reactor(false).build();
    let runtime = runtime.map_err(|error| format!("cannot start: {error}"))?;
    let cx = runtime.handle().request_cx_with_budget(Budget::INFINITE);
    let built = session(&cx, &Config { workers, unpinned: false }, |w| {
        build(w, &order, &mut |line| println!("{line}"), |crates, parts| {
            if lists {
                crates.list(parts).iter().for_each(|line| println!("{line}"));
            }
            // The system takes the memory back faster than we could free it.
            std::process::exit(0)
        })
    });
    built.map_err(|error| error.to_string())?.0
}
