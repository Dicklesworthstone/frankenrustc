//! Runs frc and Cargo, and makes what they say comparable.

use crate::place::{Place, tools};
use std::fs::File;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

/// What a command did.
#[derive(Debug)]
pub struct Ran {
    pub code: Option<i32>,
    pub output: String,
    /// What it printed on the standard error output, without the lines that only frc has.
    pub messages: Vec<String>,
    /// The lines that only frc has: who did what.
    pub summary: Vec<String>,
}

impl Ran {
    fn new(output: Output) -> Ran {
        let text = |bytes: Vec<u8>| String::from_utf8(bytes).expect("UTF-8");
        let errors = text(output.stderr);
        let (summary, messages) = errors.lines().partition::<Vec<&str>, _>(|line| line.starts_with("         frc "));
        Ran {
            code: output.status.code(),
            output: text(output.stdout),
            messages: messages.into_iter().map(str::to_owned).collect(),
            summary: summary.into_iter().map(|line| line.trim_start()["frc ".len()..].to_owned()).collect(),
        }
    }

    /// Everything that it said, for a test that fails.
    pub fn all(&self) -> String {
        format!("{:?}\n{}\n{}\n{}", self.code, self.output, self.messages.join("\n"), self.summary.join("\n"))
    }

    /// The packages that were compiled or checked, sorted.
    pub fn built(&self) -> Vec<String> {
        let starts = ["   Compiling ", "    Checking "];
        let lines = self.messages.iter().filter_map(|line| starts.iter().find_map(|start| line.strip_prefix(start)));
        let mut names: Vec<String> = lines.map(|line| line.split(' ').next().unwrap_or_default().to_owned()).collect();
        names.sort();
        names
    }

    /// All messages in the order of the alphabet, without times. Cargo shows them as soon as it has them, so their order is
    /// another one each time. A package that is checked and also compiled for a macro has the word of what came first.
    pub fn sorted(&self) -> Vec<String> {
        let without_chance =
            |line: &String| match (line.split_once(" target(s) in "), line.strip_prefix("    Checking ")) {
                (Some((start, _)), _) if line.contains("Finished") => start.to_owned(),
                (_, Some(package)) => format!("   Compiling {package}"),
                _ => line.clone(),
            };
        let mut lines: Vec<String> = self.messages.iter().map(without_chance).filter(|line| !line.is_empty()).collect();
        lines.sort();
        lines
    }

    /// Whether a line of the summary has all these words.
    #[track_caller]
    pub fn assert_says(&self, words: &[&str]) {
        let is_there = self.summary.iter().any(|line| words.iter().all(|word| line.contains(word)));
        assert!(is_there, "no line with {words:?}:\n{}", self.all());
    }
}

/// The program under a name of its own, in a folder of the test.
pub fn named(place: &Place, name: &str) -> PathBuf {
    let path = place.folder.join(name);
    if !path.exists() {
        std::os::unix::fs::symlink(env!("CARGO_BIN_EXE_frc"), &path).expect("a link");
    }
    path
}

/// A program with the environment of the test and the Cargo that runs it.
pub fn command(place: &Place, program: &Path, folder: &Path) -> Command {
    let mut command = Command::new(program); // ubs:ignore - frc or Cargo
    // There can be an Igor beside frc in the folder for builds. Only the tests that name one use it.
    command.current_dir(folder).env_clear().env("FRC_IGOR", "/nowhere/frc-igor");
    command.envs(&place.environment).env("CARGO", tools().0);
    command
}

/// Runs a program of the test.
pub fn run(place: &Place, program: &Path, folder: &Path, arguments: &[&str], more: &[(&str, &str)]) -> Ran {
    let mut command = command(place, program, folder);
    command.args(arguments).envs(more.iter().copied());
    if let Ok(input) = File::open(place.folder.join("input")) {
        command.stdin(input);
    }
    Ran::new(command.output().unwrap_or_else(|error| panic!("{}: {error}", program.display()))) // ubs:ignore - the test fails
}

/// frc in the folder `work`.
pub fn frc(place: &Place, arguments: &[&str], more: &[(&str, &str)]) -> Ran {
    run(place, Path::new(env!("CARGO_BIN_EXE_frc")), &place.work(), arguments, more)
}

/// Cargo in the folder `work`, with another folder for the results.
pub fn cargo(place: &Place, arguments: &[&str], more: &[(&str, &str)]) -> Ran {
    let target = place.folder.join("of-cargo").display().to_string();
    let more: Vec<(&str, &str)> = more.iter().copied().chain([("CARGO_TARGET_DIR", target.as_str())]).collect();
    let mut ran = run(place, &tools().0, &place.work(), arguments, &more);
    // At the end Cargo names dependencies that no crate uses. frc does not do this yet, and it is the only such difference.
    if let Some(first) = ran.messages.iter().position(|line| line.starts_with("warning: unused dependency"))
        && let Some(last) = ran.messages.iter().rposition(|line| line.contains("` (manifest) generated "))
    {
        ran.messages.drain(first..=last);
    }
    ran
}
