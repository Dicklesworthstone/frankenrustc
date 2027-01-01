//! Links a program or a shared library for x86-64 Linux, with the arguments that a C compiler gives to `ld`. This is what
//! the command `frc-ld` does, and `frc` if somebody calls it `ld`.
//!
//! The C compiler knows where the start files and the libraries of the system are. It takes this linker if a folder that
//! `-B` names has it under the name `ld`.
//!
//! Whenever we fail, also because of an option that we do not know, the next `ld` in `PATH` gets the same arguments, and a
//! line says why. So its word counts when a program is refused, not ours. Two environment variables change what happens:
//!
//! - `FRC_LD_OTHER` is the path of the other linker. If it is empty there is none, and our errors are the last word.
//! - `FRC_LD_LOG` is a file. Each link adds a line to it, with tabs between who linked, the milliseconds, the program and
//!   the reason for the other linker. Then the reason is only there, and not on the standard error output as well.

use crate::command::{Arguments, words};
use asupersync::process::Command;
use asupersync::runtime::RuntimeBuilder;
use asupersync::types::Budget;
use frc_spark::{Config, session};
use std::convert::Infallible;
use std::ffi::OsString;
use std::io::Write as _;
use std::path::PathBuf;
use std::process::ExitCode;
use std::time::Instant;

/// Links as the arguments of this program say.
pub fn main() -> ExitCode {
    let start = Instant::now();
    let given: Vec<OsString> = std::env::args_os().skip(1).collect();
    let words = words(&given);
    let program = words.as_ref().ok().and_then(|words| words.iter().skip_while(|word| *word != "-o").nth(1).cloned());
    let log = |who: &str, why: &str| log(start, who, program.as_deref().unwrap_or_default(), why);
    let Err(why) = words.and_then(Arguments::parse).and_then(|arguments| {
        // The system takes the memory back faster than we could free it.
        run(&arguments, || std::process::exit(if log("frc-ld", "") { 0 } else { 1 }))
    });

    let other = match std::env::var_os("FRC_LD_OTHER") {
        Some(path) => Some(PathBuf::from(path)).filter(|path| !path.as_os_str().is_empty()),
        None => next_linker(),
    };
    let (who, is_linked) = match &other {
        None => {
            eprintln!("frc-ld: error: {why}");
            ("nobody".to_owned(), false)
        }
        Some(other) => {
            if std::env::var_os("FRC_LD_LOG").is_none() {
                eprintln!("frc-ld: {} links this program, because: {why}", other.display());
            }
            // If that is another copy of this linker, it is the last one.
            let status = Command::new(other).args(&given).env("FRC_LD_OTHER", "").status(); // ubs:ignore - the user's `ld`
            if let Err(error) = &status {
                eprintln!("frc-ld: error: {}: {error}", other.display());
            }
            (other.display().to_string(), status.is_ok_and(|status| status.success()))
        }
    };
    if log(&who, &why) && is_linked { ExitCode::SUCCESS } else { ExitCode::FAILURE }
}

/// Adds a line to the file in `FRC_LD_LOG`, if there is one. False if that failed.
fn log(start: Instant, who: &str, program: &str, why: &str) -> bool {
    let Some(log) = std::env::var_os("FRC_LD_LOG") else { return true };
    let time = start.elapsed().as_secs_f64() * 1000.0;
    let line = format!("{who}\t{time:.1}\t{program}\t{why:?}\n");
    let file = std::fs::OpenOptions::new().create(true).append(true).open(&log);
    // Links that run at the same time do not mix their lines, because each is written at once.
    let result = file.and_then(|mut file| file.write_all(line.as_bytes()));
    if let Err(error) = &result {
        eprintln!("frc-ld: error: {}: {error}", log.display());
    }
    result.is_ok()
}

/// Links, and calls `end` when the program is there. It returns only if something went wrong.
fn run(arguments: &Arguments, end: impl FnOnce() -> Infallible + Send) -> Result<Infallible, String> {
    let runtime = RuntimeBuilder::new().worker_threads(1).enable_platform_reactor(false).build();
    let runtime = runtime.map_err(|error| format!("cannot start: {error}"))?;
    let cx = runtime.handle().request_cx_with_budget(Budget::INFINITE);
    let config = Config { workers: arguments.workers, unpinned: false };
    session(&cx, &config, |w| arguments.link(w, &[], end)).map_err(|error| error.to_string())?.0
}

/// The first `ld` in `PATH` that is not this program.
fn next_linker() -> Option<PathBuf> {
    let own = std::env::current_exe().and_then(std::fs::canonicalize).ok()?;
    let is_other = |path: &PathBuf| path.is_file() && path.canonicalize().is_ok_and(|path| path != own);
    std::env::split_paths(&std::env::var_os("PATH")?).map(|folder| folder.join("ld")).find(is_other)
}
