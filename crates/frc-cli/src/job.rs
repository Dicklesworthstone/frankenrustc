//! Builds one unit, or finds that it is built already.

use crate::child::run;
use crate::linker;
use crate::publish::{publish, remove};
use crate::record::{Record, contents, look, stamp};
use crate::report::{Diagnostic, Report};
use crate::start::Shown;
use crate::tools::{LIBRARY_PATH, Tools, add_folder};
use asupersync::channel::mpsc::UnboundedSender;
use asupersync::cx::Cx;
use frc_cargo::Build;
use frc_cargo::command::{Command, Folders};
use frc_cargo::config::Environment;
use frc_cargo::facts::digest;
use frc_cargo::graph::Mode;
use frc_cargo::listing::files;
use frc_cargo::manifest::Package;
use frc_cargo::script::{Said, folder_of};
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::time::{Duration, Instant, SystemTime};
use std::{fs, io, iter, str};

/// What all units have in common.
pub struct Shared {
    pub build: Build,
    pub tools: Tools,
    pub environment: Environment,
    pub folders: Folders,
    /// Which program we are ourselves. What we linked has to be linked again if that changes.
    pub own: String,
    /// The file that tells our linkers that this build goes on. See [`linker`].
    pub goes_on: PathBuf,
}

/// Who carries out a unit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Who {
    /// A build script, for the unit that runs it.
    Script,
    Rustc,
    /// rustc's front end with our machine code.
    Igor,
}

/// A unit that can start.
pub struct Job {
    pub n: u32,
    /// The name that no other unit has.
    pub name: String,
    pub who: Who,
    pub command: Command,
    /// What was built before that it needs, by [`Record::id`].
    pub needs: Vec<String>,
    /// The folder for the results.
    pub folder: PathBuf,
    pub results: Vec<PathBuf>,
    /// Where rustc says what it has read.
    pub sources: PathBuf,
    pub published: Vec<(PathBuf, PathBuf)>,
    /// Whether rustc calls a linker for it, and that is ours.
    pub links_with_us: bool,
}

pub enum Event {
    /// A unit was not there already, so this command is about to run.
    Started(u32, String),
    /// Others can read what they have to know about a unit. The text is its [`Record::id`].
    Metadata(u32, String),
    Done(u32, Box<Outcome>),
}

pub struct Outcome {
    pub end: End,
    pub id: String,
    /// Whether the results were there already.
    pub is_fresh: bool,
    pub report: Report,
    pub said: Option<Said>,
    pub links: Vec<Link>,
    pub time: Duration,
}

pub enum End {
    Good,
    /// rustc says that the program of the user is wrong.
    Wrong,
    /// It did not work, and it may be our fault. Cargo has the last word.
    Doubtful(String),
}

/// A program or library that was linked.
#[derive(Clone, Debug, PartialEq)]
pub struct Link {
    /// The linker. Ours has the name `frc-ld`.
    pub who: String,
    /// Why it was not ours.
    pub why: String,
}

impl Outcome {
    fn new(end: End, start: Instant) -> Outcome {
        Outcome {
            end,
            id: String::new(),
            is_fresh: false,
            report: Report::default(),
            said: None,
            links: Vec::new(),
            time: start.elapsed(),
        }
    }
}

/// Sends the outcome of a unit, also if the task ends without one.
struct Messenger {
    n: u32,
    sender: UnboundedSender<Event>,
    outcome: Option<Outcome>,
}

impl Drop for Messenger {
    fn drop(&mut self) {
        let lost = || Outcome::new(End::Doubtful("frc itself failed while it built a unit".into()), Instant::now());
        // Nobody listens any more if the build is over.
        drop(self.sender.send(Event::Done(self.n, Box::new(self.outcome.take().unwrap_or_else(lost)))));
    }
}

/// Does everything for a unit, and says how it went.
pub async fn carry_out(cx: Cx, shared: Arc<Shared>, job: Job, sender: UnboundedSender<Event>) {
    let mut messenger = Messenger { n: job.n, sender: sender.clone(), outcome: None };
    let start = Instant::now();
    let outcome = match job.who {
        Who::Script => script(&cx, &shared, &job, start, &sender).await,
        Who::Rustc | Who::Igor => compile(&cx, &shared, job, start, &sender).await,
    };
    messenger.outcome = Some(outcome.unwrap_or_else(|why| Outcome::new(End::Doubtful(why), start)));
}

/// For messages about files of our own.
fn at(path: &Path) -> impl Fn(io::Error) -> String + '_ {
    move |error| format!("{}: {error}", path.display())
}

impl Shared {
    /// The value of a variable for the program of a job.
    fn variable<'v>(&'v self, command: &'v Command, name: &str) -> Option<&'v String> {
        let ours = || self.environment.get(name).filter(|_| !command.without.contains(&name));
        command.variables.get(name).or_else(ours)
    }

    /// What the results of a job rest on, besides files and variables that only the run itself knows.
    fn inputs(&self, job: &Job) -> String {
        let Command { program, folder, arguments, variables, without } = &job.command;
        // These do not change the results. What a crate reads itself, rustc says.
        let is_none = |name: &str| matches!(name, "NUM_JOBS" | "CARGO_PRIMARY_PACKAGE" | LIBRARY_PATH | linker::BUILD);
        let variables = variables.iter().filter(|(name, _)| !is_none(name));
        let variables: Vec<_> = variables.collect();
        let who = match (job.who, &self.tools.igor) {
            (Who::Script, _) => "",
            (Who::Igor, Ok(igor)) => igor.identity.as_str(),
            _ => self.tools.version.as_str(),
        };
        let linker = if job.links_with_us { self.own.as_str() } else { "" };
        let unstable = self.environment.get("RUSTC_BOOTSTRAP");
        let needs = &job.needs;
        digest(
            format!("1 {program:?} {folder:?} {arguments:?} {variables:?} {without:?} {who:?} {linker} {unstable:?} {needs:?}")
                .as_bytes(),
        )
    }

    fn record(&self, job: &Job) -> PathBuf {
        self.folders.units.join("records").join(format!("{}.json", job.name))
    }

    /// The record of a job, if nothing has changed since then. A [`Record::package`] has to be looked at besides.
    fn old(&self, job: &Job, inputs: &str) -> Option<Record> {
        Record::read(&self.record(job)).filter(|record| record.holds(inputs, |name| self.variable(&job.command, name)))
    }

    /// Gets everything out of the way before the unit is built. From now on there is no record, until the new one is complete.
    fn prepare(&self, job: &Job, sender: &UnboundedSender<Event>) -> Result<(), String> {
        let command = Shown(&job.command).to_string();
        drop(sender.send(Event::Started(job.n, command)));
        // The names under which people know the old results are other names of the same files. Nobody may write into those.
        for path in iter::once(&self.record(job)).chain(&job.results) {
            remove(path).map_err(at(path))?;
        }
        fs::create_dir_all(&job.folder).map_err(at(&job.folder))
    }
}

/// Another text each time.
fn new_id(n: u32) -> String {
    let time = SystemTime::now().duration_since(SystemTime::UNIX_EPOCH).unwrap_or_default();
    format!("{}-{n}", time.as_nanos())
}

/// A unit for rustc or Igor.
async fn compile(
    cx: &Cx,
    shared: &Shared,
    mut job: Job,
    start: Instant,
    sender: &UnboundedSender<Event>,
) -> Result<Outcome, String> {
    let is_local = shared.build.package(job.n).is_local;
    if is_local && shared.build.is_nightly {
        // Then rustc says for each file what it has read, and not only that it has.
        job.command.arguments.push("-Zchecksum-hash-algorithm=sha256".into());
    }
    let log = shared.folders.units.join("records").join(format!("{}.links", job.name));
    if job.who == Who::Igor {
        for_igor(&mut job, shared, &log);
    }
    let inputs = shared.inputs(&job);
    if let Some(record) = shared.old(&job, &inputs) {
        publish_all(&job)?;
        let report = Report { diagnostics: record.diagnostics, ..Report::default() };
        return Ok(Outcome { id: record.id, is_fresh: true, report, ..Outcome::new(End::Good, start) });
    }

    shared.prepare(&job, sender)?;
    if job.links_with_us {
        fs::write(&log, "").map_err(at(&log))?;
    }
    let id = new_id(job.n);
    let began = SystemTime::now();
    let mut report = Report::default();
    let ending = run(cx, &job.command, &shared.environment, |line| {
        if report.add(line) {
            drop(sender.send(Event::Metadata(job.n, id.clone())));
        }
    });
    let ending = ending.await?;
    report.others.extend(String::from_utf8_lossy(&ending.output).lines().map(str::to_owned));
    let links = if job.links_with_us { links(&log) } else { Vec::new() };
    if !ending.status.success() {
        let is_verdict = ending.status.code() == Some(1) && report.count("error") > 0 && report.doubt.is_none();
        let end = if is_verdict {
            End::Wrong
        } else {
            let how = ending.status.code().map_or_else(
                || format!("ended with signal {}", ending.status.signal().unwrap_or_default()),
                |code| format!("ended with exit code {code}"),
            );
            let what = report.doubt.clone().unwrap_or(how);
            End::Doubtful(format!("`{}`: {what}", shared.build.package(job.n).name))
        };
        return Ok(Outcome { report, links, ..Outcome::new(end, start) });
    }

    let mut record = Record { inputs, id: id.clone(), ..Record::default() };
    let sources = fs::read_to_string(&job.sources).map_err(at(&job.sources))?;
    record.add_sources(&sources, &job.command.folder, began, is_local).map_err(at(&job.sources))?;
    for path in &job.results {
        let stamp = stamp(path).ok_or_else(|| format!("rustc has not made {}", path.display()))?;
        record.results.push((path.clone(), stamp));
    }
    if is_local {
        record.diagnostics.clone_from(&report.diagnostics);
    }
    let file = shared.record(&job);
    record.write(&file).map_err(at(&file))?;
    publish_all(&job)?;
    Ok(Outcome { id, report, links, ..Outcome::new(End::Good, start) })
}

/// Turns a command for rustc into one for Igor.
fn for_igor(job: &mut Job, shared: &Shared, log: &Path) {
    let Ok(igor) = &shared.tools.igor else { return };
    job.command.program.clone_from(&igor.path);
    let variables = &mut job.command.variables;
    // If nothing is set for the program, it has the variable of everybody.
    if !variables.contains_key(LIBRARY_PATH)
        && let Some(before) = shared.environment.get(LIBRARY_PATH)
    {
        variables.insert(LIBRARY_PATH.into(), before.clone());
    }
    add_folder(variables, &shared.tools.libraries());
    let set = [("FRC_IGOR_CODEGEN", "sinew"), ("FRC_IGOR_TIME", "1"), ("RUSTC_ICE", "0")];
    variables.extend(set.map(|(name, value)| (name.to_owned(), value.to_owned())));
    if job.links_with_us {
        variables.insert("FRC_LD_LOG".into(), log.display().to_string());
        variables.insert(linker::BUILD.into(), shared.goes_on.display().to_string());
        let folder = shared.folders.units.join("linker");
        job.command.arguments.push("-Clinker-features=-lld".into());
        job.command.arguments.push(format!("-Clink-arg=-B{}", folder.display()));
    }
}

/// What the linker wrote into its log: who linked, how long it took, what, and why it was not ours.
fn links(log: &Path) -> Vec<Link> {
    let text = fs::read_to_string(log).unwrap_or_default();
    let link = |line: &str| {
        let [who, _, _, why] = line.split('\t').collect::<Vec<_>>()[..] else { return None };
        Some(Link { who: who.to_owned(), why: why.trim_matches('"').to_owned() })
    };
    text.lines().filter_map(link).collect()
}

fn publish_all(job: &Job) -> Result<(), String> {
    job.published.iter().try_for_each(|(from, to)| publish(from, to).map(drop).map_err(at(to)))
}

/// How much of what a build script made is read to see whether it is something new.
const MOST: u64 = 16 << 20;

/// The run of a build script.
async fn script(
    cx: &Cx,
    shared: &Shared,
    job: &Job,
    start: Instant,
    sender: &UnboundedSender<Event>,
) -> Result<Outcome, String> {
    let package = shared.build.package(job.n);
    let inputs = shared.inputs(job);
    let mut old = shared.old(job, &inputs);
    if old.as_ref().is_some_and(|record| record.package.is_some()) {
        let now = look(&files(cx, package, &shared.folders.target, &shared.environment).await, None);
        old = old.filter(|record| record.package.as_ref() == Some(&now));
    }
    if let Some(record) = old {
        let said = Said::read(record.said.as_bytes(), package)?;
        let report = Report { diagnostics: warnings(&said, package), ..Report::default() };
        return Ok(Outcome {
            id: record.id,
            is_fresh: true,
            said: Some(said),
            report,
            ..Outcome::new(End::Good, start)
        });
    }

    shared.prepare(job, sender)?;
    let began = SystemTime::now();
    let mut errors = Vec::new();
    let ending = run(cx, &job.command, &shared.environment, |line| {
        errors.push(String::from_utf8_lossy(line).into_owned());
    });
    let ending = ending.await?;
    // A line that is not UTF-8 cannot be for Cargo.
    let printed = ending.output.split(|byte| *byte == b'\n').filter_map(|line| str::from_utf8(line).ok());
    let printed: String = printed.flat_map(|line| [line, "\n"]).collect();
    let said = Said::read(printed.as_bytes(), package)?;
    if !ending.status.success() || !said.errors.is_empty() {
        let what = said.errors.first().or(errors.last()).map(|line| format!(": {line}")).unwrap_or_default();
        return Err(format!("the build script of `{}` failed{what}", package.name));
    }

    let mut record = Record { inputs, ..Record::default() };
    // If it made the same again, what was built with it does not have to be built again. What lies elsewhere we do not know.
    let is_inside = said.library_folders.iter().all(|folder| folder_of(folder).starts_with(&job.folder));
    let same = if is_inside { contents(&job.folder, MOST) } else { None };
    record.id = same.map_or_else(|| new_id(job.n), |files| digest(format!("{files}\n{printed}").as_bytes()));
    record.watch(said.rerun_if_changed.iter().map(|path| package.folder.join(path)), began);
    for name in &said.rerun_if_variable_changed {
        record.variables.push((name.clone(), shared.variable(&job.command, name).cloned()));
    }
    let says_nothing = said.rerun_if_changed.is_empty() && said.rerun_if_variable_changed.is_empty();
    if says_nothing && package.is_local {
        let files = files(cx, package, &shared.folders.target, &shared.environment).await;
        record.package = Some(look(&files, Some(began)));
    }
    record.said = printed;
    let file = shared.record(job);
    record.write(&file).map_err(at(&file))?;
    let report = Report { diagnostics: warnings(&said, package), ..Report::default() };
    Ok(Outcome { id: record.id, said: Some(said), report, ..Outcome::new(End::Good, start) })
}

/// What a build script wants the user to read. About packages of others Cargo says nothing.
fn warnings(said: &Said, package: &Package) -> Vec<Diagnostic> {
    let warnings = said.warnings.iter().filter(|_| package.is_local);
    let text =
        |warning| format!("\u{1b}[1m\u{1b}[33mwarning\u{1b}[0m: {}@{}: {warning}", package.name, package.version);
    warnings.map(|warning| Diagnostic { level: "warning".into(), text: text(warning), can_fix: false }).collect()
}

/// Whether a run of rustc ends with a linker.
pub fn is_linked(build: &Build, n: u32) -> bool {
    let unit = build.graph.unit(n);
    let is_linked = |name: &String| matches!(name.as_str(), "bin" | "dylib" | "cdylib" | "proc-macro");
    unit.mode == Mode::Test || unit.mode == Mode::Build && unit.target.crate_types.iter().any(is_linked)
}
