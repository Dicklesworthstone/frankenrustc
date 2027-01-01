//! What the user sees: the same lines as from Cargo, and who did what.

use crate::report::{Code, Diagnostic, Report, plain};
use frc_cargo::Build;
use frc_cargo::arguments::Arguments;
use frc_cargo::config::Environment;
use frc_cargo::graph::{Kind, Mode};
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::io::IsTerminal as _;
use std::time::{Duration, Instant};

const GREEN: &str = "\u{1b}[1m\u{1b}[32m";
const YELLOW: &str = "\u{1b}[1m\u{1b}[33m";
const RED: &str = "\u{1b}[1m\u{1b}[31m";
const CYAN: &str = "\u{1b}[1m\u{1b}[36m";
const END: &str = "\u{1b}[0m";

pub struct Screen {
    /// What the user wants: `always`, `never` or `auto`.
    pub color: &'static str,
    has_color: bool,
    is_quiet: bool,
    pub is_verbose: bool,
    /// What rustc said already. Tests are the same code as the library, so it says much twice.
    seen: HashSet<String>,
}

impl Screen {
    /// `arguments` is not there if nobody could read them.
    pub fn new(arguments: Option<&Arguments>, environment: &Environment) -> Screen {
        let wanted = arguments.and_then(|arguments| arguments.color.as_ref()).or(environment.get("CARGO_TERM_COLOR"));
        let (color, has_color) = match wanted.map(String::as_str) {
            Some("always") => ("always", true),
            Some("never") => ("never", false),
            _ => {
                let may_have = environment.get("NO_COLOR").is_none_or(String::is_empty);
                ("auto", may_have && std::io::stderr().is_terminal())
            }
        };
        Screen {
            color,
            has_color,
            is_quiet: arguments.is_some_and(|arguments| arguments.is_quiet),
            is_verbose: arguments.is_some_and(|arguments| arguments.is_verbose),
            seen: HashSet::new(),
        }
    }

    fn colored(&self, color: &str, text: &str) -> String {
        if self.has_color { format!("{color}{text}{END}") } else { text.to_owned() }
    }

    /// Something to know: `   Compiling app v0.1.0`.
    pub fn status(&self, what: &str, text: &str) {
        if !self.is_quiet {
            eprintln!("{} {text}", self.colored(GREEN, &format!("{what:>12}")));
        }
    }

    pub fn warning(&self, text: &str) {
        eprintln!("{}: {text}", self.colored(YELLOW, "warning"));
    }

    pub fn error(&self, text: &str) {
        eprintln!("{}: {text}", self.colored(RED, "error"));
    }

    pub fn note(&self, text: &str) {
        if !self.is_quiet {
            eprintln!("{}: {text}", self.colored(CYAN, "note"));
        }
    }

    pub fn text(&self, text: &str) {
        eprintln!("{}", if self.has_color { text.to_owned() } else { plain(text) });
    }

    /// Shows what rustc said about a unit, and a line that counts it.
    pub fn diagnostics(&mut self, unit: &Name, diagnostics: &[Diagnostic], is_wrong: bool) {
        let (mut warnings, mut repeated, mut suggestions, mut errors) = (0, 0, 0, 0);
        for Diagnostic { level, text, can_fix } in diagnostics {
            let is_new = self.seen.insert(text.clone());
            if is_new {
                self.text(text);
            }
            match level.as_str() {
                "warning" => {
                    warnings += 1;
                    repeated += i32::from(!is_new);
                    suggestions += i32::from(is_new && *can_fix);
                }
                "error" => errors += 1,
                _ => {}
            }
        }
        let count = |count, what: &str| if count == 1 { format!("1 {what}") } else { format!("{count} {what}s") };
        let Name { text: unit, fix } = unit;
        if warnings > 0 {
            let again = if repeated > 0 { format!(" ({})", count(repeated, "duplicate")) } else { String::new() };
            let fix = fix.as_ref().filter(|_| suggestions > 0 && errors == 0).map(|fix| {
                let suggestions = count(suggestions, "suggestion");
                format!(" (run `cargo fix {fix}` to apply {suggestions})")
            });
            let fix = fix.unwrap_or_default();
            self.warning(&format!("{unit} generated {}{again}{fix}", count(warnings, "warning")));
        }
        if is_wrong {
            let emitted =
                if warnings > 0 { format!("; {} emitted", count(warnings, "warning")) } else { String::new() };
            self.error(&format!("could not compile {unit} due to {}{emitted}", count(errors, "previous error")));
        }
    }
}

/// A unit, as Cargo writes it.
pub struct Name {
    /// `` `app` (bin "app" test) ``
    text: String,
    /// What has to stand behind `cargo fix` for it: `--bin "app" -p app --tests`.
    fix: Option<String>,
}

pub fn name_of(build: &Build, n: u32) -> Name {
    let unit = build.graph.unit(n);
    let (target, package) = (&unit.target, build.package(n));
    let named = |kind: &str| format!("{kind} \"{}\"", target.name);
    let kind = match target.kind {
        Kind::Library => "lib".to_owned(),
        Kind::Program => named("bin"),
        Kind::Example => named("example"),
        Kind::Test => named("test"),
        Kind::Bench => named("bench"),
        Kind::Script => "build script".to_owned(),
    };
    let is_test = unit.mode == Mode::Test && !matches!(target.kind, Kind::Test | Kind::Bench);
    let (test, tests) = if is_test { (" test", " --tests") } else { ("", "") };
    let can_fix = package.is_local && target.kind != Kind::Script;
    Name {
        text: format!("`{}` ({kind}{test})", package.name),
        fix: can_fix.then(|| format!("--{kind} -p {}{tests}", package.name)),
    }
}

/// `1.23s` or `2m 03s`, as Cargo writes it.
pub fn time(time: Duration) -> String {
    let seconds = time.as_secs();
    if seconds >= 60 {
        format!("{}m {:02}s", seconds / 60, seconds % 60)
    } else {
        format!("{:.2}s", time.as_secs_f64())
    }
}

/// Who did what in a build.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Summary {
    /// Crates that were compiled, and runs of build scripts.
    compiled: u64,
    scripts: u64,
    fresh: u64,
    /// How many of the last ones are in the store.
    common: u64,
    /// Functions with our machine code.
    ours: u64,
    /// Why functions come from LLVM: how many, and in which crates.
    left: BTreeMap<String, (u64, BTreeSet<String>)>,
    /// Why whole crates do.
    crates: BTreeMap<String, BTreeSet<String>>,
    links: u64,
    /// Who else linked, and why.
    other_links: BTreeMap<(String, String), BTreeSet<String>>,
}

impl Summary {
    /// Something that was there already, perhaps in the store.
    pub fn add_fresh(&mut self, is_common: bool) {
        self.fresh += 1;
        self.common += u64::from(is_common);
    }

    pub fn add_script(&mut self) {
        self.scripts += 1;
    }

    /// A crate that was compiled. `otherwise` is why its code comes from LLVM if the report does not say who made it. It is
    /// not there if nobody made any, as for `check`.
    pub fn add(&mut self, name: &str, report: &Report, otherwise: Option<&str>) {
        self.compiled += 1;
        let name = || name.to_owned();
        match &report.code {
            Some(Code::Ours { count, left }) => {
                self.ours += count;
                for why in left {
                    let (count, crates) = self.left.entry(why.clone()).or_default();
                    *count += 1;
                    crates.insert(name());
                }
            }
            Some(Code::Llvm(why)) => drop(self.crates.entry(why.clone()).or_default().insert(name())),
            None => {
                if let Some(why) = otherwise {
                    self.crates.entry(why.to_owned()).or_default().insert(name());
                }
            }
        }
    }

    /// A program or library that was linked.
    pub fn add_link(&mut self, name: &str, who: &str, why: &str) {
        if who == "frc-ld" {
            self.links += 1;
        } else {
            self.other_links.entry((who.to_owned(), why.to_owned())).or_default().insert(name.to_owned());
        }
    }

    /// The parts of the summary, a line each.
    pub fn lines(&self) -> Vec<String> {
        let some = |names: &BTreeSet<String>| {
            let first: Vec<String> = names.iter().take(3).map(|name| format!("`{name}`")).collect();
            let more = if names.len() > 3 { format!(" and {} more", names.len() - 3) } else { String::new() };
            first.join(", ") + &more
        };
        let common = if self.common > 0 { format!(", {} of them in the store", self.common) } else { String::new() };
        let mut lines = vec![format!(
            "rung R1, rustc checks everything: {} compiled, {} build scripts run, {} up to date{common}",
            self.compiled, self.scripts, self.fresh
        )];
        let left: u64 = self.left.values().map(|(count, _)| count).sum();
        if self.ours + left > 0 {
            lines.push(format!("{} functions by frc, {left} by LLVM", self.ours));
        }
        for (why, (count, crates)) in &self.left {
            lines.push(format!("{count} by LLVM in {}: {why}", some(crates)));
        }
        for (why, crates) in &self.crates {
            lines.push(format!("all code by LLVM in {}: {why}", some(crates)));
        }
        if self.links > 0 {
            lines.push(format!("{} linked by frc", self.links));
        }
        for ((who, why), names) in &self.other_links {
            lines.push(format!("linked by {who}: {}: {why}", some(names)));
        }
        lines
    }
}

/// How the time of a build was spent: one step after the other, without gaps.
#[derive(Debug)]
pub struct Steps {
    last: Instant,
    done: Vec<(&'static str, Duration)>,
}

impl Steps {
    pub fn new(start: Instant) -> Steps {
        Steps { last: start, done: Vec::new() }
    }

    /// Everything since the last step was this one.
    pub fn end(&mut self, what: &'static str) {
        let now = Instant::now();
        self.done.push((what, now - self.last));
        self.last = now;
    }

    pub fn total(&self) -> Duration {
        self.done.iter().map(|(_, took)| *took).sum()
    }

    /// `plan 0.02s + build 1.50s = 1.52s`
    pub fn line(&self) -> String {
        let parts: Vec<String> = self.done.iter().map(|(what, took)| format!("{what} {}", time(*took))).collect();
        format!("{} = {}", parts.join(" + "), time(self.total()))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn times_are_written_as_by_cargo() {
        assert_eq!(time(Duration::from_millis(1234)), "1.23s");
        assert_eq!(time(Duration::from_secs(123)), "2m 03s");
    }

    #[test]
    fn everything_that_others_did_is_in_the_summary() {
        let mut summary = Summary::default();
        let left = vec!["a label in assembly".to_owned(), "a large float".to_owned(), "a label in assembly".to_owned()];
        let ours = Report { code: Some(Code::Ours { count: 10, left }), ..Report::default() };
        let llvm = Report { code: Some(Code::Llvm("optimization".into())), ..Report::default() };
        summary.add("atomic", &ours, Some("not this"));
        summary.add("similar", &llvm, Some("not this"));
        summary.add("old", &Report::default(), Some("there is no Igor"));
        summary.add("checked", &Report::default(), None);
        summary.add_script();
        summary.add_fresh(false);
        summary.add_link("app", "frc-ld", "");
        summary.add_link("tool", "/usr/bin/ld", "`-T` is not supported");
        let expected = [
            "rung R1, rustc checks everything: 4 compiled, 1 build scripts run, 1 up to date",
            "10 functions by frc, 3 by LLVM",
            "2 by LLVM in `atomic`: a label in assembly",
            "1 by LLVM in `atomic`: a large float",
            "all code by LLVM in `similar`: optimization",
            "all code by LLVM in `old`: there is no Igor",
            "1 linked by frc",
            "linked by /usr/bin/ld: `tool`: `-T` is not supported",
        ];
        assert_eq!(summary.lines(), expected);
    }

    #[test]
    fn steps_have_no_gaps() {
        let start = Instant::now().checked_sub(Duration::from_secs(90)).expect("a time before");
        let mut steps = Steps::new(start);
        steps.end("plan");
        steps.end("build");
        assert_eq!(steps.total(), steps.last - start);
        assert_eq!(steps.line(), "plan 1m 30s + build 0.00s = 1m 30s");
    }
}
