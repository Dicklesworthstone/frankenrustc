//! Starts what was built: a program for `frc run`, and for `frc test` one test after the other.
//!
//! The lines, the order, the exit codes and what is said about a failure follow Cargo at commit
//! 09f5d233d6a3eca7f7eeae6b6d637bf81bc3c00d: `src/ops/cargo_run.rs`, `src/ops/cargo_test.rs`,
//! `crates/cargo-util/src/process_builder.rs` and `crates/cargo-util/src/process_error.rs`. Cargo is available under MIT or
//! Apache-2.0, and so is `shell-escape` 0.1.5, whose rule for quotes Cargo uses and `quoted` follows.

use crate::job::Shared;
use crate::screen::{Screen, Steps, time};
use asupersync::cx::Cx;
use asupersync::process::{self, ExitStatus};
use frc_cargo::arguments::Arguments;
use frc_cargo::command::{Command, Commands};
use frc_cargo::graph::{Kind, Mode};
use frc_cargo::script::Said;
use frc_cargo::tools::TERMINATE;
use frc_cargo::value::Value;
use frc_cargo::{json, tools};
use std::collections::BTreeSet;
use std::fmt::{self, Write as _};
use std::os::unix::process::CommandExt as _;
use std::path::Path;
use std::time::Instant;
use std::{io, process as std_process};

/// Cargo's exit code for a program that has none of its own, and for several that failed.
const FAILED: i32 = 101;

/// What a start needs to know about the build before it.
pub struct Starts<'a> {
    pub shared: &'a Shared,
    pub commands: &'a Commands<'a>,
    /// What the build scripts have said, for each unit.
    pub said: &'a [Option<Said>],
    pub arguments: &'a Arguments,
    /// Where the user is.
    pub folder: &'a Path,
    pub screen: &'a Screen,
}

/// A test program, or the examples in the documentation of a library.
pub struct Test {
    n: u32,
    command: Command,
}

/// How a program did not end well.
enum Failure {
    Status(ExitStatus),
    NotStarted(String),
}

impl Starts<'_> {
    fn said(&self, script: u32) -> Option<&Said> {
        self.said[script as usize].as_ref()
    }

    /// The command for the one program that the user wants to run.
    pub fn program(&self) -> Result<Command, String> {
        let graph = &self.shared.build.graph;
        let mut programs = graph.roots.iter().filter(|root| {
            let unit = graph.unit(**root);
            unit.mode == Mode::Build && unit.target.is_program()
        });
        match (programs.next(), programs.next()) {
            (Some(program), None) => {
                self.commands.run(*program, |script| self.said(script), &self.arguments.of_programs, self.folder)
            }
            _ => Err("Cargo did not name one program to run".into()),
        }
    }

    /// All tests in the order in which they have to start.
    pub fn tests(&self) -> Result<Vec<Test>, String> {
        let (graph, theirs, is_quiet) =
            (&self.shared.build.graph, &self.arguments.of_programs, self.arguments.is_quiet);
        let tests = graph.roots_for(Mode::Test).map(|n| {
            let command = self.commands.start(n, |script| self.said(script), theirs, is_quiet)?;
            Ok(Test { n, command })
        });
        let examples = graph.roots_for(Mode::DocTest).map(|n| {
            let color = self.screen.color;
            let command = self.commands.doc_test(n, |script| self.said(script), theirs, is_quiet, color)?;
            Ok(Test { n, command })
        });
        tests.chain(examples).collect()
    }

    /// Says where the test programs are, for `--no-run`.
    pub fn show(&self, tests: &[Test]) {
        tests.iter().filter(|test| !self.is_doc(test)).for_each(|test| self.announce("Executable", test));
    }

    /// Starts the program in our place. This only returns if that is not possible. asupersync has nothing for it, and nothing
    /// is left to wait for or to cancel.
    pub fn replace_us(&self, command: &Command) -> io::Error {
        self.screen.status("Running", &Shown(command).to_string());
        let mut program = std_process::Command::new(&command.program); // ubs:ignore - what the user wants to run
        program.args(&command.arguments).current_dir(&command.folder).envs(&command.variables).exec()
    }

    /// Runs the tests. An error is the exit code that Cargo would have.
    pub async fn run(&self, cx: &Cx, tests: &[Test], steps: &mut Steps) -> Result<(), i32> {
        let first = tests.iter().position(|test| self.is_doc(test)).unwrap_or(tests.len());
        let (programs, examples) = tests.split_at(first);
        let mut failed = Vec::new();
        let mut names_packages = None;
        let mut result = Ok(());
        for (tests, step) in [(programs, "tests"), (examples, "doc tests")] {
            let start = Instant::now();
            for test in tests {
                let Err(failure) = self.run_one(cx, test) else { continue };
                let names = match names_packages {
                    Some(names) => names,
                    None => *names_packages.insert(self.names_packages(cx).await),
                };
                let again = self.again(test, names);
                self.report(test, &failure, &again);
                failed.push(again);
                if !self.arguments.runs_all {
                    result = Err(failure.code());
                    break;
                }
            }
            if !tests.is_empty() {
                steps.end(step);
            }
            if step == "doc tests" && !tests.is_empty() {
                let names = tests.iter().map(|test| self.shared.build.graph.unit(test.n).target.name.as_str());
                let names: Vec<String> = names.map(|name| format!("`{name}`")).collect();
                let took = time(start.elapsed());
                let names = names.join(", ");
                self.screen.status("frc", &format!("rustdoc compiled the examples of {names} with LLVM: {took}"));
            }
            result?;
        }
        if failed.is_empty() {
            return Ok(());
        }
        let count = if failed.len() == 1 { "1 target".to_owned() } else { format!("{} targets", failed.len()) };
        let failed: Vec<String> = failed.iter().map(|again| format!("    `{again}`")).collect();
        self.screen.error(&format!("{count} failed:\n{}", failed.join("\n")));
        Err(FAILED)
    }

    fn is_doc(&self, test: &Test) -> bool {
        self.shared.build.graph.unit(test.n).mode == Mode::DocTest
    }

    fn run_one(&self, cx: &Cx, test: &Test) -> Result<(), Failure> {
        cx.checkpoint().map_err(|error| Failure::NotStarted(error.to_string()))?;
        if self.is_doc(test) {
            self.screen.status("Doc-tests", &self.shared.build.graph.unit(test.n).target.name);
            if self.screen.is_verbose {
                self.screen.status("Running", &Shown(&test.command).to_string());
            }
        } else {
            self.announce("Running", test);
        }
        let command = &test.command;
        let mut program = process::Command::new(&command.program); // ubs:ignore - a test of the user, or rustdoc
        program.args(&command.arguments).current_dir(&command.folder).envs(&command.variables);
        if cfg!(target_os = "linux") {
            // Who ends us wants to end the tests.
            program.parent_death_signal(Some(TERMINATE));
        }
        // The test has the terminal now, and nobody else has anything to do. This waits without looking again and again.
        match program.status() {
            Ok(status) if status.success() => Ok(()),
            Ok(status) => Err(Failure::Status(status)),
            Err(error) => Err(Failure::NotStarted(error.to_string())),
        }
    }

    /// Shows a line for a test program.
    fn announce(&self, what: &str, test: &Test) {
        let (target, package) = (&self.shared.build.graph.unit(test.n).target, self.shared.build.package(test.n));
        if self.screen.is_verbose {
            self.screen.status(what, &Shown(&test.command).to_string());
            return;
        }
        let source = target.source.strip_prefix(&package.folder).unwrap_or(&target.source);
        let program = test.command.program.strip_prefix(self.folder).unwrap_or(&test.command.program);
        let kind = if let Kind::Test | Kind::Bench = target.kind { "" } else { "unittests " };
        self.screen.status(what, &format!("{kind}{} ({})", source.display(), program.display()));
    }

    /// What has to stand behind `cargo test` so that only this test runs.
    fn again(&self, test: &Test, names_packages: bool) -> String {
        let (unit, package) = (self.shared.build.graph.unit(test.n), self.shared.build.package(test.n));
        let package = if names_packages { format!("-p {} ", package.name) } else { String::new() };
        let kind = match unit.target.kind {
            _ if unit.mode == Mode::DocTest => return package + "--doc",
            Kind::Library | Kind::Script => return package + "--lib",
            Kind::Program => "bin",
            Kind::Example => "example",
            Kind::Test => "test",
            Kind::Bench => "bench",
        };
        format!("{package}--{kind} {}", unit.target.name)
    }

    /// Whether a test has to be named together with its package.
    async fn names_packages(&self, cx: &Cx) -> bool {
        let Shared { build, tools, environment, .. } = self.shared;
        let packages: BTreeSet<&str> =
            build.graph.roots.iter().map(|root| build.graph.unit(*root).package.as_str()).collect();
        if self.arguments.has_packages || packages.len() > 1 {
            return true;
        }
        // All tests that we know are of one package, but the workspace can have others, without any.
        let mut question = vec!["metadata", "--no-deps", "--format-version", "1"];
        if let Some(manifest) = &self.arguments.manifest {
            question.extend(["--manifest-path", manifest]);
        }
        let answer = tools::run(cx, &tools.cargo, &question, Some(self.folder), environment).await;
        let answer = answer.ok().and_then(|answer| String::from_utf8(answer.stdout).ok());
        let answer = answer.and_then(|answer| {
            let key = if self.arguments.is_workspace { "workspace_members" } else { "workspace_default_members" };
            Some(json::read(&answer).ok()?.at(&[key]).and_then(Value::list)?.len())
        });
        // If Cargo does not answer, the line is only less exact.
        answer.is_some_and(|count| count > 1)
    }

    fn report(&self, test: &Test, failure: &Failure, again: &str) {
        let what = if self.is_doc(test) { "doctest failed" } else { "test failed" };
        let mut text = format!("{what}, to rerun pass `{again}`");
        let command = Shown(&test.command);
        match failure {
            // This is how the usual test program says that a test failed.
            Failure::Status(status) if status.code() == Some(FAILED) => {}
            Failure::Status(status) => {
                let how = ending(*status);
                let _ = write!(text, "\n\nCaused by:\n  process didn't exit successfully: {command} ({how})");
            }
            Failure::NotStarted(why) => {
                let _ = write!(text, "\n\nCaused by:\n  {}", not_started(&test.command, why));
            }
        }
        self.screen.error(&text);
        let has_harness = self.shared.build.package(test.n).has_harness(&self.shared.build.graph.unit(test.n).target);
        let is_shown = self.arguments.of_programs.iter().any(|own| own == "--nocapture" || own == "--no-capture");
        let has_code = |code: i32| code != FAILED;
        if let Failure::Status(status) = failure
            && status.code().is_some_and(has_code)
            && has_harness
            && !is_shown
        {
            self.screen.note("test exited abnormally; to see the full output pass --no-capture to the harness.");
        }
    }
}

impl Failure {
    fn code(&self) -> i32 {
        match self {
            Failure::Status(status) => status.code().unwrap_or(FAILED),
            Failure::NotStarted(_) => FAILED,
        }
    }
}

/// What to say about a program that did not start.
pub fn not_started(command: &Command, why: &str) -> String {
    format!("could not execute process {} (never executed)\n\nCaused by:\n  {why}", Shown(command))
}

/// How a program ended, for somebody who has to find out why.
fn ending(status: ExitStatus) -> String {
    let Some(signal) = status.signal() else {
        return status.code().map_or_else(|| "nobody knows how".to_owned(), |code| format!("exit status: {code}"));
    };
    let (bus, system) = if cfg!(target_os = "linux") { (7, 31) } else { (10, 12) };
    let name = match signal {
        1 => ", SIGHUP: hangup",
        2 => ", SIGINT: terminal interrupt signal",
        3 => ", SIGQUIT: terminal quit signal",
        4 => ", SIGILL: illegal instruction",
        5 => ", SIGTRAP: trace/breakpoint trap",
        6 => ", SIGABRT: process abort signal",
        8 => ", SIGFPE: erroneous arithmetic operation",
        9 => ", SIGKILL: kill",
        11 => ", SIGSEGV: invalid memory reference",
        13 => ", SIGPIPE: write on a pipe with no one to read",
        14 => ", SIGALRM: alarm clock",
        15 => ", SIGTERM: termination signal",
        _ if signal == bus => ", SIGBUS: access to undefined memory",
        _ if signal == system => ", SIGSYS: bad system call",
        _ => "",
    };
    format!("signal: {signal}{name}")
}

/// A command as Cargo writes it, so that a shell could read its arguments.
pub struct Shown<'a>(pub &'a Command);

impl fmt::Display for Shown<'_> {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(out, "`{}", self.0.program.display())?;
        for argument in &self.0.arguments {
            write!(out, " {}", quoted(argument))?;
        }
        out.write_str("`")
    }
}

/// An argument for a shell.
fn quoted(argument: &str) -> String {
    let is_plain = |letter: char| letter.is_ascii_alphanumeric() || "-_=/,.+".contains(letter);
    if !argument.is_empty() && argument.chars().all(is_plain) {
        return argument.to_owned();
    }
    let mut text = String::from("'");
    for letter in argument.chars() {
        // Neither of them can stand between quotes.
        if let '\'' | '!' = letter {
            text.extend(["'\\", letter.encode_utf8(&mut [0; 4]), "'"]);
        } else {
            text.push(letter);
        }
    }
    text + "'"
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_shell_can_read_arguments() {
        for (argument, text) in [
            ("--flag=a/b.c,d+e_f", "--flag=a/b.c,d+e_f"),
            ("", "''"),
            ("a b", "'a b'"),
            ("it's!", "'it'\\''s'\\!''"),
            ("cfg(test)", "'cfg(test)'"),
            ("é", "'é'"),
        ] {
            assert_eq!(quoted(argument), text);
        }
    }
}
