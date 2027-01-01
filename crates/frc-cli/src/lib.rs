//! `frc`: builds what Cargo would build, puts the results in the same places, and says who did what.
//!
//! Cargo says what the build consists of (`frc-cargo`). Each crate then goes to Igor, which is rustc with the machine code of
//! frc, and programs are linked by frc. So rustc checks everything, and nothing is accepted that it refuses. This is rung R1
//! of the plan (section 5.4). Whatever does not fit, by [`rung`], is built by Cargo alone with the same arguments: rung R0.
//! So is everything again that fails on rung R1 for any other reason than an error in the program. What `run` and `test`
//! start comes after that ([`start`]), and nobody starts it a second time.
//!
//! The program has three names. As `cargo-frc` it is the command `cargo frc` and ends with the exit codes of Cargo. As `ld`
//! it is the linker: rustc calls it under this name.

#![cfg(unix)]

pub mod child;
pub mod common;
pub mod job;
pub mod linker;
pub mod publish;
pub mod record;
pub mod report;
pub mod rung;
pub mod schedule;
pub mod screen;
pub mod start;
pub mod tools;

use asupersync::cx::Cx;
use asupersync::process::{Command, Stdio};
use asupersync::runtime::RuntimeBuilder;
use asupersync::types::Budget;
use common::Common;
use frc_cargo::arguments::Task;
use frc_cargo::command::{Commands, Folders};
use frc_cargo::config::Environment;
use frc_cargo::graph::Profile;
use frc_cargo::tools::TERMINATE;
use frc_cargo::{Build, Problem, Request, Setting};
use job::Shared;
use schedule::{Built, Verdict};
use screen::{Screen, Steps, time};
use start::Starts;
use std::ffi::{OsStr, OsString};
use std::fs::{File, TryLockError};
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::Arc;
use std::time::Instant;
use std::{env, fs, io, thread};
use tools::Tools;

const USAGE: &str = "\
Builds Rust projects, with frc's own parts where they can do it and with Cargo where not.

Usage: frc build [OPTIONS]                       builds the current package
       frc check [OPTIONS]                       only looks for errors
       frc run [OPTIONS] [ARGUMENTS]             builds a program and starts it
       frc test [OPTIONS] [NAME] [-- OPTIONS]    builds all tests and starts them
       frc COMMAND ...                           everything else goes to Cargo as it is

The options are those of Cargo. The results are where Cargo puts them. Lines that start with `frc` say who did what, and why
Cargo or LLVM did what frc could not.

On Linux frc compiles a package that Cargo has downloaded once for all projects, and keeps the result in `~/.cache/frc`, or
below `XDG_CACHE_HOME`. These variables change that:

       FRC_STORE=FOLDER       another place
       FRC_STORE=off          each project compiles everything for itself
       FRC_STORE_LIMIT=20     how many gigabytes there may be before frc removes what nobody has used for the longest time

Exit codes: 0 good, 1 the program is wrong or a test failed, 2 the command or the configuration is wrong, 3 a tool is
missing, 4 a defect of frc. If Cargo builds, the exit code is Cargo's. `frc run` ends as the program does.
";

/// The exit codes of plan section 20.5.
const WRONG: u8 = 1;
const MISUSED: u8 = 2;
const NO_TOOL: u8 = 3;
const DEFECT: u8 = 4;
/// Cargo's for everything that fails.
const CARGO_FAILED: u8 = 101;

/// More threads have nothing to do: the work is done by other programs.
const MOST_WORKERS: usize = 8;

/// What somebody wants.
struct Call {
    arguments: Vec<OsString>,
    /// Whether Cargo has called us.
    is_for_cargo: bool,
}

/// Does what the name of this program and its arguments say.
pub fn main() -> ExitCode {
    let start = Instant::now();
    let mut arguments = env::args_os();
    let name = arguments.next().unwrap_or_default();
    let name = Path::new(&name).file_name();
    if name == Some(OsStr::new("ld")) {
        return linker::main();
    }
    let mut arguments: Vec<OsString> = arguments.collect();
    let is_for_cargo = name == Some(OsStr::new("cargo-frc"));
    if is_for_cargo && arguments.first().is_some_and(|first| first == "frc") {
        arguments.remove(0);
    }
    match &arguments[..] {
        [] => print!("{USAGE}"),
        [only] if only == "help" || only == "--help" || only == "-h" => print!("{USAGE}"),
        [only] if only == "--version" || only == "-V" => println!("frc {}", env!("CARGO_PKG_VERSION")),
        _ => return carry_out(&Call { arguments, is_for_cargo }, start),
    }
    ExitCode::SUCCESS
}

fn carry_out(call: &Call, start: Instant) -> ExitCode {
    let workers = thread::available_parallelism().map_or(1, usize::from).min(MOST_WORKERS);
    let runtime = match RuntimeBuilder::new().worker_threads(workers).build() {
        Ok(runtime) => runtime,
        Err(error) => {
            eprintln!("error: frc cannot start: {error}");
            return ExitCode::from(DEFECT);
        }
    };
    let cx = runtime.handle().request_cx_with_budget(Budget::INFINITE);
    ExitCode::from(runtime.block_on(async {
        let mut steps = Steps::new(start);
        let mut screen = Screen::new(None, &Environment::new());
        match build(&cx, call, &mut steps, &mut screen).await {
            Ok(code) => code,
            Err(why) => cargo(&cx, call, &why, &mut steps, &screen).await,
        }
    }))
}

/// Builds on rung R1. An error says why Cargo has to do it.
async fn build(cx: &Cx, call: &Call, steps: &mut Steps, screen: &mut Screen) -> Result<u8, String> {
    let environment = environment()?;
    *screen = Screen::new(None, &environment);
    let texts = call.arguments.iter().map(|argument| argument.to_str().map(str::to_owned));
    let arguments: Vec<String> = texts.collect::<Option<_>>().ok_or("an argument is not UTF-8")?;
    let folder = env::current_dir().map_err(|error| format!("the current folder: {error}"))?;
    let setting = Setting::read(&folder, &arguments, &environment)?;
    *screen = Screen::new(Some(&setting.arguments), &environment);
    rung::of_setting(&setting)?;

    let is_check = setting.arguments.task == Task::Check;
    let own = setting.target.join("frc");
    let kept = own.join("kept");
    make_target(&setting.target).map_err(|error| format!("{}: {error}", setting.target.display()))?;
    let tools = Tools::find(cx, &folder, &environment, &kept).await?;
    if !is_check {
        rung::of_tools(&tools)?;
    }
    let request = Request {
        cargo: &tools.cargo,
        rustc: &tools.rustc,
        folder: &folder,
        arguments: &arguments,
        environment: &environment,
        store: Some(&kept),
    };
    let build = match Build::find(cx, &request).await {
        Ok(build) => build,
        Err(Problem::Refused { code, messages }) => {
            screen.text(messages.trim_end());
            return Ok(if call.is_for_cargo { u8::try_from(code).unwrap_or(CARGO_FAILED) } else { MISUSED });
        }
        Err(Problem::Unsupported(why) | Problem::Failed(why)) => return Err(why),
    };
    if !build.messages.is_empty() {
        screen.text(build.messages.trim_end());
    }
    rung::of_graph(&build.graph, is_check)?;
    rung::of_start(&build, setting.arguments.task)?;

    let root = build.graph.roots.first().map(|root| build.graph.unit(*root).profile.clone());
    let common = Common::open(&build, &tools, &environment).unwrap_or_else(|why| {
        screen.status("frc", &format!("without the store for all projects: {why}"));
        None
    });
    let folders = Folders {
        units: own.join(setting.profile_folder()),
        common: common.as_ref().map(|common| common.folder.clone()),
        target: setting.target.clone(),
        profile: setting.profile_folder().to_owned(),
    };
    let lock = lock(&folders.units, screen).map_err(|error| format!("{}: {error}", folders.units.display()))?;
    let program = env::current_exe().map_err(|error| format!("the program frc itself: {error}"))?;
    let program = format!("{:?}", record::stamp(&program));
    let linkers = folders.units.join("linker");
    let goes_on = linker::prepare(&linkers).map_err(|error| format!("{}: {error}", linkers.display()))?;
    let shared = Arc::new(Shared { build, tools, environment, folders, common, own: program, goes_on });
    let mut commands = Commands::new(&shared.build, &shared.environment, &shared.folders, setting.jobs);
    steps.end("plan");
    let keeps_going = setting.arguments.keeps_going;
    let result = schedule::build(cx, Arc::clone(&shared), &mut commands, setting.jobs, keeps_going, screen).await;
    drop(lock);
    if let Some(Err(error)) = shared.common.as_ref().map(|common| common.clean(cx)) {
        screen.status("frc", &format!("the store cannot be cleaned: {error}"));
    }
    let Built { verdict, summary, said } = match result {
        Ok(built) => built,
        Err(why) => {
            steps.end("try");
            return Err(why);
        }
    };
    match verdict {
        Verdict::Good => {}
        Verdict::Wrong => return Ok(if call.is_for_cargo { CARGO_FAILED } else { WRONG }),
        Verdict::Again(why) => {
            steps.end("try");
            return Err(why);
        }
    }
    let arguments = &setting.arguments;
    let starts =
        Starts { shared: &shared, commands: &commands, said: &said, arguments, folder: &folder, screen: &*screen };
    let found = match arguments.task {
        Task::Run => starts.program().map(|program| (Some(program), Vec::new())),
        Task::Test => starts.tests().map(|tests| (None, tests)),
        _ => Ok((None, Vec::new())),
    };
    // If something cannot start, Cargo does all of it.
    let (program, tests) = found.inspect_err(|_| steps.end("try"))?;
    steps.end("build");
    let profile = &setting.profile;
    let kind = root.as_ref().map(kind).unwrap_or_default();
    screen.status("Finished", &format!("`{profile}` profile [{kind}] target(s) in {}", time(steps.total())));
    summary.lines().iter().for_each(|line| screen.status("frc", line));
    if let Some(program) = program {
        screen.status("frc", &steps.line());
        let error = starts.replace_us(&program);
        screen.error(&start::not_started(&program, &error.to_string()));
        return Ok(if call.is_for_cargo { CARGO_FAILED } else { NO_TOOL });
    }
    let result = if arguments.only_builds {
        starts.show(&tests);
        Ok(())
    } else {
        starts.run(cx, &tests, steps).await
    };
    screen.status("frc", &steps.line());
    Ok(match result {
        Ok(()) => 0,
        // The same code as from Cargo, which is that of the test.
        Err(code) if call.is_for_cargo => u8::try_from(code).unwrap_or(CARGO_FAILED),
        Err(_) => WRONG,
    })
}

/// Builds on rung R0: Cargo gets the same arguments and does everything.
async fn cargo(cx: &Cx, call: &Call, why: &str, steps: &mut Steps, screen: &Screen) -> u8 {
    steps.end("plan");
    screen.status("frc", &format!("rung R0, Cargo builds everything: {why}"));
    let program = env::var_os("CARGO").filter(|program| !program.is_empty()).unwrap_or_else(|| "cargo".into());
    let mut command = Command::new(&program); // ubs:ignore - the user's own Cargo
    command.args(&call.arguments).stdin(Stdio::inherit()).stdout(Stdio::inherit()).stderr(Stdio::inherit());
    if cfg!(target_os = "linux") {
        // Who ends us wants to end the build.
        command.parent_death_signal(Some(TERMINATE));
    }
    match command.status_async(cx).await {
        Ok(status) => {
            steps.end("cargo");
            screen.status("frc", &format!("rung R0: {}", steps.line()));
            // A shell says it in the same way if a signal ended a program.
            let code = status.code().or_else(|| Some(128 + status.signal()?));
            code.and_then(|code| u8::try_from(code).ok()).unwrap_or(CARGO_FAILED)
        }
        Err(error) => {
            screen.error(&format!("`{}` does not run: {error}", Path::new(&program).display()));
            NO_TOOL
        }
    }
}

/// What a profile is like, as Cargo says it.
fn kind(profile: &Profile) -> String {
    let optimized = if profile.opt_level == "0" { "unoptimized" } else { "optimized" };
    let debug = match profile.debug.as_str() {
        "0" | "none" => "",
        "2" | "full" => " + full debuginfo",
        _ => " + partial debuginfo",
    };
    format!("{optimized}{debug}")
}

/// All variables that we and our programs get.
fn environment() -> Result<Environment, String> {
    let texts = env::vars_os().map(|(name, value)| Some((name.into_string().ok()?, value.into_string().ok()?)));
    texts.collect::<Option<_>>().ok_or_else(|| "a variable of the environment is not UTF-8".into())
}

/// Makes the folder for results as Cargo does it, with a file that tells programs for backups to leave it out.
fn make_target(target: &Path) -> io::Result<()> {
    if target.is_dir() {
        return Ok(());
    }
    fs::create_dir_all(target)?;
    let tag = "Signature: 8a477f597d28d172789f06886806bc55\n\
        # This file is a cache directory tag created by frc.\n\
        # For information about cache directory tags see https://bford.info/cachedir/\n";
    fs::write(target.join("CACHEDIR.TAG"), tag)
}

/// Waits until no other frc builds in a folder, and keeps others from it as long as the file is open.
fn lock(folder: &Path, screen: &Screen) -> io::Result<File> {
    fs::create_dir_all(folder)?;
    let path: PathBuf = folder.join("lock");
    let file = File::options().create(true).truncate(false).write(true).open(path)?;
    match file.try_lock() {
        Ok(()) => {}
        Err(TryLockError::WouldBlock) => {
            screen.status("Blocking", "waiting for file lock on build directory");
            file.lock()?;
        }
        Err(TryLockError::Error(error)) => return Err(error),
    }
    Ok(file)
}
