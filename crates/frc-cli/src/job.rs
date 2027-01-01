//! Builds one unit, or finds that it is built already.

use crate::child::run;
use crate::common::{self, Common, Found};
use crate::linker;
use crate::publish::{publish, remove};
use crate::record::{Record, contents, look, stamp, stamps};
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
    /// The store, if there is one. Its folder is [`Folders::common`].
    pub common: Option<Common>,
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
    /// Whether it belongs to the store.
    pub is_common: bool,
    /// The [`Record::id`] of what the project has used from the store before.
    pub known: Option<String>,
    /// The folder with everything about the unit: that of the project, or the store.
    pub home: PathBuf,
    /// The folder for the results.
    pub folder: PathBuf,
    pub results: Vec<PathBuf>,
    /// Where rustc says what it has read.
    pub sources: PathBuf,
    pub published: Vec<(PathBuf, PathBuf)>,
    /// Whether rustc calls a linker for it, and that is ours.
    pub links_with_us: bool,
    /// For rustc's front end, if it should be another number than usual.
    pub threads: Option<usize>,
}

impl Job {
    /// The file that says what the results rest on.
    pub fn record(&self) -> PathBuf {
        self.home.join("records").join(format!("{}.json", self.name))
    }
}

pub enum Event {
    /// Somebody else builds the unit, in the store.
    Waiting(u32),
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

    /// Whether the results of a job would be the same again. A [`Record::package`] has to be looked at besides.
    pub fn holds(&self, job: &Job, record: &Record, inputs: &str) -> bool {
        record.holds(inputs, |name| self.variable(&job.command, name))
    }

    /// Gets everything out of the way before the unit is built. From now on there is no record, until the new one is complete.
    fn prepare(&self, job: &Job, sender: &UnboundedSender<Event>) -> Result<(), String> {
        let command = Shown(&job.command).to_string();
        drop(sender.send(Event::Started(job.n, command)));
        // The names under which people know the old results are other names of the same files. Nobody may write into those.
        for path in iter::once(&job.record()).chain(&job.results) {
            remove(path).map_err(at(path))?;
        }
        if job.is_common {
            // What a build that was killed has left must not get into something that others use.
            return start_empty(&job.folder);
        }
        fs::create_dir_all(&job.folder).map_err(at(&job.folder))
    }
}

/// Makes a folder of the store with nothing in it.
fn start_empty(folder: &Path) -> Result<(), String> {
    common::empty(folder).and_then(|()| fs::create_dir_all(folder)).map_err(at(folder))
}

/// Another text each time.
fn new_id(n: u32) -> String {
    let time = SystemTime::now().duration_since(SystemTime::UNIX_EPOCH).unwrap_or_default();
    format!("{}-{n}", time.as_nanos())
}

/// A text for what rustc made in the store. If somebody removes it and it is built again, what was built with it still fits.
fn common_id(inputs: &str, made: Option<&PathBuf>) -> Result<String, String> {
    let made = made.ok_or("rustc makes nothing")?;
    let bytes = fs::read(made).map_err(at(made))?;
    Ok(digest(format!("{inputs} {}", digest(&bytes)).as_bytes()))
}

/// A unit for rustc or Igor.
async fn compile(
    cx: &Cx,
    shared: &Shared,
    mut job: Job,
    start: Instant,
    sender: &UnboundedSender<Event>,
) -> Result<Outcome, String> {
    let package = shared.build.package(job.n);
    let is_local = package.is_local;
    if is_local && shared.build.is_nightly {
        // Then rustc says for each file what it has read, and not only that it has.
        job.command.arguments.push("-Zchecksum-hash-algorithm=sha256".into());
    }
    let log = job.home.join("records").join(format!("{}.links", job.name));
    if job.who == Who::Igor {
        for_igor(&mut job, shared, &log);
    }
    let inputs = shared.inputs(&job);
    let mut lock = None;
    let old = if job.is_common {
        match common::find(cx, shared, &job, &inputs, sender).await? {
            Found::Ready(record) => Some(*record),
            Found::Free(free) => {
                lock = Some(free);
                None
            }
        }
    } else {
        Record::read(&job.record()).filter(|record| shared.holds(&job, record, &inputs))
    };
    if let Some(record) = old {
        publish_all(&job)?;
        let report = Report { diagnostics: record.diagnostics, ..Report::default() };
        return Ok(Outcome { id: record.id, is_fresh: true, report, ..Outcome::new(End::Good, start) });
    }

    // This comes after everything that looks for results of an earlier build, because it does not change them.
    let threads = job.threads.filter(|_| shared.tools.is_parallel() && !says_threads(&job.command.arguments));
    job.command.arguments.extend(threads.map(|threads| format!("-Zthreads={threads}")));
    shared.prepare(&job, sender)?;
    if job.links_with_us {
        fs::write(&log, "").map_err(at(&log))?;
    }
    // What others need to know about a crate, or the program.
    let is_metadata = |path: &&PathBuf| path.extension().is_some_and(|extension| extension == "rmeta");
    let made = job.results.iter().find(is_metadata).or(job.results.first());
    let mut id = if job.is_common { None } else { Some(new_id(job.n)) };
    let source = job.is_common.then(|| common::look_at(package));
    let began = SystemTime::now();
    let mut report = Report::default();
    let ending = run(cx, &job.command, &shared.environment, |line| {
        if report.add(line) {
            // If it cannot be read, that is an error at the end.
            id = id.take().or_else(|| common_id(&inputs, made).ok());
            id.iter().for_each(|id| drop(sender.send(Event::Metadata(job.n, id.clone()))));
        }
    });
    let ending = match &mut lock {
        Some(lock) => lock.during(ending).await?,
        None => ending.await?,
    };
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
            End::Doubtful(format!("`{}`: {what}", package.name))
        };
        return Ok(Outcome { report, links, ..Outcome::new(end, start) });
    }

    let id = id.map_or_else(|| common_id(&inputs, made), Ok)?;
    let mut record = Record { inputs, id: id.clone(), ..Record::default() };
    let sources = fs::read_to_string(&job.sources).map_err(at(&job.sources))?;
    // A macro can read a file of the user for a package that Cargo has downloaded.
    let is_elsewhere = |path: &Path| !path.starts_with(&package.folder) && !path.starts_with(&job.home);
    let can_change = |path: &Path| is_local || job.is_common && is_elsewhere(path);
    record.add_sources(&sources, &job.command.folder, began, can_change).map_err(at(&job.sources))?;
    for path in &job.results {
        let stamp = stamp(path).ok_or_else(|| format!("rustc has not made {}", path.display()))?;
        record.results.push((path.clone(), stamp));
    }
    if is_local {
        record.diagnostics.clone_from(&report.diagnostics);
    }
    // If somebody has changed it in the meantime, nobody else uses this.
    record.package = source.filter(|source| *source == common::look_at(package));
    let file = job.record();
    record.write(&file).map_err(at(&file))?;
    if let Some(common) = shared.common.as_ref().filter(|_| job.is_common) {
        common.add(&record);
    }
    publish_all(&job)?;
    Ok(Outcome { id, report, links, ..Outcome::new(End::Good, start) })
}

/// Whether the user has told rustc how many threads it gets. Then nobody else has a say.
fn says_threads(arguments: &[String]) -> bool {
    let is_about = |argument: &String| {
        argument.strip_prefix("-Z").unwrap_or(argument).starts_with("threads=") || argument.starts_with("--jobs")
    };
    arguments.iter().any(is_about)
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
        let folder = job.home.join("linker");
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
/// The same for the store. What cannot be compared has no place there, and neither has all that is built with it.
const MOST_IN_STORE: u64 = 64 << 20;
/// How many files of a build script are looked at each time to see whether they are still there.
const MOST_FILES: usize = 1_000;

/// The run of a build script.
///
/// Nobody knows what it reads. So each project runs it once. If it makes the same as what is in the store, the project uses
/// that, and if not, it gets results of its own.
async fn script(
    cx: &Cx,
    shared: &Shared,
    job: &Job,
    start: Instant,
    sender: &UnboundedSender<Event>,
) -> Result<Outcome, String> {
    let package = shared.build.package(job.n);
    let inputs = shared.inputs(job);
    // In the store there is another record, of the run that has made what is there.
    let own = shared.folders.units.join("records").join(format!("{}.json", job.name));
    let mut old = Record::read(&own).filter(|record| shared.holds(job, record, &inputs));
    let (mut lock, mut theirs) = (None, None);
    if job.is_common {
        let file = job.record();
        let is_same = |old: &Record, theirs: &Option<Record>| theirs.as_ref().is_some_and(|theirs| theirs.id == old.id);
        theirs = Record::read(&file);
        old = old.filter(|old| is_same(old, &theirs));
        if old.is_none() || !common::is_safe(&file) {
            lock = Some(common::lock(cx, job, sender).await?);
            theirs = Record::read(&file).filter(Record::is_complete);
            old = old.filter(|old| is_same(old, &theirs));
            if theirs.is_some() {
                common::touch(&file)?;
            }
        }
    }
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

    if let Some(theirs) = &theirs
        && (theirs.id.is_empty() || theirs.inputs != inputs)
    {
        return Err(format!("the store cannot have what the build script of `{}` makes here", package.name));
    }
    let mut command = job.command.clone();
    let mut folder = job.folder.clone();
    if let (Some(_), Some(common)) = (&theirs, &shared.common) {
        folder = common.trial(&job.name);
        start_empty(&folder)?;
        command.variables.insert("OUT_DIR".into(), folder.display().to_string());
        drop(sender.send(Event::Started(job.n, Shown(&command).to_string())));
    } else {
        shared.prepare(job, sender)?;
    }
    let began = SystemTime::now();
    let mut errors = Vec::new();
    let ending = run(cx, &command, &shared.environment, |line| {
        errors.push(String::from_utf8_lossy(line).into_owned());
    });
    let ending = match &mut lock {
        Some(lock) => lock.during(ending).await?,
        None => ending.await?,
    };
    // A line that is not UTF-8 cannot be for Cargo.
    let printed = ending.output.split(|byte| *byte == b'\n').filter_map(|line| str::from_utf8(line).ok());
    let printed: String = printed.flat_map(|line| [line, "\n"]).collect();
    let printed = printed.replace(&folder.display().to_string(), &job.folder.display().to_string());
    let said = Said::read(printed.as_bytes(), package)?;
    if !ending.status.success() || !said.errors.is_empty() {
        let what = said.errors.first().or(errors.last()).map(|line| format!(": {line}")).unwrap_or_default();
        return Err(format!("the build script of `{}` failed{what}", package.name));
    }

    let mut record = Record { inputs, ..Record::default() };
    // If it made the same again, what was built with it does not have to be built again. What lies elsewhere we do not know.
    let is_inside = said.library_folders.iter().all(|folder| folder_of(folder).starts_with(&job.folder));
    let most = if job.is_common { MOST_IN_STORE } else { MOST };
    let same = if is_inside { contents(&folder, &job.folder, most) } else { None };
    let id = same.map(|files| digest(format!("{files}\n{printed}").as_bytes()));
    match (id, &theirs) {
        (Some(id), Some(theirs)) if id == theirs.id => {
            record.id = id;
            record.results.clone_from(&theirs.results);
            common::empty(&folder).map_err(at(&folder))?;
        }
        (_, Some(_)) => return Err(format!("the build script of `{}` makes something else here", package.name)),
        (None, None) if job.is_common => {
            // Without an id it tells the next project not to try it.
            let file = job.record();
            record.write(&file).map_err(at(&file))?;
            return Err(format!("nobody can compare what the build script of `{}` makes", package.name));
        }
        (id, None) => record.id = id.unwrap_or_else(|| new_id(job.n)),
    }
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
    if let Some(common) = shared.common.as_ref().filter(|_| job.is_common && theirs.is_none()) {
        record.results = stamps(&job.folder, MOST_FILES);
        let file = job.record();
        record.write(&file).map_err(at(&file))?;
        common.add(&record);
    }
    record.write(&own).map_err(at(&own))?;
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
