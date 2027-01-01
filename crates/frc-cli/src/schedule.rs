//! Builds all units, as many at a time as the user allows, and the one with the longest way to the end first.

use crate::job::{End, Event, Job, Outcome, Shared, Who, carry_out, is_linked};
use crate::rung::{self, PLATFORM};
use crate::screen::{Screen, Summary, name_of};
use crate::tools::replace;
use asupersync::channel::mpsc::{self, UnboundedReceiver, UnboundedSender};
use asupersync::cx::Cx;
use asupersync::runtime::TaskHandle;
use frc_cargo::command::{Commands, Part};
use frc_cargo::graph::{Kind, Mode};
use frc_cargo::json;
use frc_cargo::script::Said;
use frc_cargo::value::{Table, Value};
use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet, BinaryHeap};
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::{fs, io, mem};

/// How a build ended.
pub enum Verdict {
    Good,
    /// The program is wrong. The user has read why.
    Wrong,
    /// Here is why Cargo has to do it.
    Again(String),
}

/// How long we think that a unit takes, in milliseconds, if nobody has built it yet.
const UNKNOWN: u64 = 1_000;

/// The most threads for rustc's front end. More of them take time from the processor and save none for the user.
const MOST_THREADS: usize = 12;
/// How many it has if nobody says anything.
const USUAL_THREADS: usize = 2;

/// How many threads rustc's front end gets for a unit, if so many units run or could. `None` leaves that to rustc.
///
/// Near the end, and wherever a long chain of crates waits for each other, only few units can run. Then the other cores
/// would have nothing to do.
fn threads(jobs: usize, busy: usize) -> Option<usize> {
    Some((jobs / busy.max(1)).min(MOST_THREADS)).filter(|threads| *threads > USUAL_THREADS)
}

/// What is left of a build.
pub struct Built {
    pub verdict: Verdict,
    pub summary: Summary,
    /// What the build scripts have said, for each unit.
    pub said: Vec<Option<Said>>,
}

struct Schedule<'a, 'b> {
    shared: Arc<Shared>,
    commands: &'a mut Commands<'b>,
    screen: &'a mut Screen,
    summary: Summary,
    /// Who waits for a unit, and for how much of it.
    dependents: Vec<Vec<(u32, Part)>>,
    /// For how many others each unit still waits.
    missing: Vec<usize>,
    /// The order of the needs of a unit, for which it is given their names.
    needs: Vec<Vec<u32>>,
    /// The time to the end of the build, starting with a unit.
    way: Vec<u64>,
    ready: BinaryHeap<(u64, Reverse<u32>)>,
    /// What was built, by `Record::id`. That something is here means that its metadata is there.
    ids: Vec<Option<String>>,
    said: Vec<Option<Said>>,
    outcomes: BTreeMap<u32, Box<Outcome>>,
    running: BTreeMap<u32, TaskHandle<()>>,
    sender: UnboundedSender<Event>,
    /// Packages that the user has seen a line for.
    named: BTreeSet<String>,
    /// Whether the user knows that we wait for somebody else.
    is_waiting: bool,
    uses: Uses,
    /// Or why Igor cannot make any machine code here. Then rustc does it, and LLVM.
    igor: Result<(), String>,
}

/// Builds everything. An error is a reason for Cargo to do it, as in [`Verdict::Again`].
pub async fn build(
    cx: &Cx,
    shared: Arc<Shared>,
    commands: &mut Commands<'_>,
    jobs: usize,
    keeps_going: bool,
    screen: &mut Screen,
) -> Result<Built, String> {
    let units = &shared.folders.units;
    let failed = |path: &Path, error: io::Error| format!("{}: {error}", path.display());
    for folder in [units.join("records"), units.join("tmp")] {
        fs::create_dir_all(&folder).map_err(|error| failed(&folder, error))?;
    }

    let times_file = units.join("times.json");
    let mut times = read_times(&times_file);
    let uses = Uses::read(units.join("uses"), shared.folders.common.as_deref());
    let (sender, receiver) = mpsc::unbounded();
    let mut schedule = Schedule::new(shared, commands, screen, sender, &times, uses);
    let verdict = schedule.run(cx, receiver, jobs, keeps_going).await;
    schedule.stop(cx).await;
    // Without the file the next build only finds out again.
    drop(schedule.uses.write());
    if !matches!(verdict, Ok(Verdict::Again(_)) | Err(_)) {
        // Otherwise Cargo says the same again.
        schedule.show_warnings();
    }
    for (n, outcome) in schedule.outcomes.iter().filter(|(_, outcome)| !outcome.is_fresh) {
        times.insert(schedule.commands.unique_name(*n), u64::try_from(outcome.time.as_millis()).unwrap_or(UNKNOWN));
    }
    if schedule.outcomes.values().any(|outcome| !outcome.is_fresh) {
        // Without the file the next build only has a worse order.
        drop(write_times(&times_file, &times));
    }
    Ok(Built { verdict: verdict?, summary: schedule.summary, said: schedule.said })
}

/// What a project knows about the units that can be in the store.
struct Uses {
    file: PathBuf,
    /// The store. Nothing is known about another one.
    common: String,
    /// The `Record::id` of what the project has used from there. Empty if it needs results of its own.
    units: BTreeMap<String, String>,
    is_new: bool,
}

impl Uses {
    fn read(file: PathBuf, common: Option<&Path>) -> Uses {
        let common = common.map(|common| common.display().to_string()).unwrap_or_default();
        let text = fs::read_to_string(&file).unwrap_or_default();
        let mut lines = text.lines();
        let is_same = lines.next() == Some(common.as_str());
        let units = lines.filter(|_| is_same).filter_map(|line| line.split_once(' '));
        let units = units.map(|(name, id)| (name.to_owned(), id.to_owned())).collect();
        Uses { file, common, units, is_new: false }
    }

    fn write(&self) -> io::Result<()> {
        if !self.is_new {
            return Ok(());
        }
        let units: String = self.units.iter().flat_map(|(name, id)| [name, " ", id, "\n"]).collect();
        replace(&self.file, &format!("{}\n{units}", self.common))
    }

    fn add(&mut self, name: String, id: &str) {
        if self.units.get(&name).is_none_or(|before| before != id) {
            self.units.insert(name, id.to_owned());
            self.is_new = true;
        }
    }
}

impl<'a, 'b> Schedule<'a, 'b> {
    fn new(
        shared: Arc<Shared>,
        commands: &'a mut Commands<'b>,
        screen: &'a mut Screen,
        sender: UnboundedSender<Event>,
        times: &BTreeMap<String, u64>,
        uses: Uses,
    ) -> Schedule<'a, 'b> {
        let count = shared.build.graph.units.len();
        for n in shared.build.graph.order() {
            if uses.units.get(&commands.unique_name(n)).is_some_and(String::is_empty) {
                commands.keep_apart(n);
            }
        }
        let mut schedule = Schedule {
            igor: rung::of_tools(&shared.tools),
            commands,
            screen,
            summary: Summary::default(),
            dependents: vec![Vec::new(); count],
            missing: vec![0; count],
            needs: vec![Vec::new(); count],
            way: vec![0; count],
            ready: BinaryHeap::new(),
            ids: vec![None; count],
            said: vec![None; count],
            outcomes: BTreeMap::new(),
            running: BTreeMap::new(),
            sender,
            named: BTreeSet::new(),
            is_waiting: false,
            uses,
            shared,
        };
        let mut order = schedule.shared.build.graph.order();
        // rustdoc compiles and runs the examples in documentation when everything else is there.
        order.retain(|n| schedule.shared.build.graph.unit(*n).mode != Mode::DocTest);
        for n in &order {
            let needs = schedule.commands.waits_for(*n);
            schedule.missing[*n as usize] = needs.len();
            needs.iter().for_each(|(need, part)| schedule.dependents[*need as usize].push((*n, *part)));
            // A program for a build script is only something for its run. The others get what it says and makes.
            let units = |n: u32| schedule.shared.build.graph.unit(n);
            let is_run = units(*n).mode == Mode::RunScript;
            let counts =
                |need: &u32| is_run || units(*need).target.kind != Kind::Script || units(*need).mode == Mode::RunScript;
            schedule.needs[*n as usize] = needs.into_iter().map(|(need, _)| need).filter(counts).collect();
        }
        for n in order.iter().rev() {
            let own = times.get(&schedule.commands.unique_name(*n)).copied().unwrap_or(UNKNOWN);
            let after = schedule.dependents[*n as usize].iter().map(|(next, _)| schedule.way[*next as usize]).max();
            schedule.way[*n as usize] = own + after.unwrap_or_default();
        }
        for n in order {
            schedule.start_if_ready(n);
        }
        schedule
    }

    fn start_if_ready(&mut self, n: u32) {
        if self.missing[n as usize] == 0 {
            self.ready.push((self.way[n as usize], Reverse(n)));
        }
    }

    async fn run(
        &mut self,
        cx: &Cx,
        mut receiver: UnboundedReceiver<Event>,
        jobs: usize,
        keeps_going: bool,
    ) -> Result<Verdict, String> {
        let mut is_wrong = false;
        loop {
            while self.running.len() < jobs
                && (!is_wrong || keeps_going)
                && let Some((_, Reverse(n))) = self.ready.pop()
            {
                let busy = 1 + self.running.len() + self.ready.len();
                let job = Job { threads: threads(jobs, busy), ..self.job(n)? };
                let (shared, sender) = (Arc::clone(&self.shared), self.sender.clone());
                let task = cx.spawn(move |cx| carry_out(cx, shared, job, sender));
                self.running.insert(n, task.map_err(|error| format!("cannot start a task: {error}"))?);
            }
            if self.running.is_empty() {
                break;
            }
            let event = receiver.recv(cx).await.map_err(|error| format!("the build was interrupted: {error}"))?;
            let (n, outcome) = match event {
                Event::Waiting(n) => {
                    if !mem::replace(&mut self.is_waiting, true) {
                        let name = &self.shared.build.package(n).name;
                        self.screen.status("Blocking", &format!("waiting for another build of `{name}` in the store"));
                    }
                    continue;
                }
                Event::Started(n, command) => {
                    self.name(n);
                    if self.screen.is_verbose {
                        self.screen.status("Running", &command);
                    }
                    continue;
                }
                Event::Metadata(n, id) => {
                    self.give(n, id, Part::Metadata);
                    continue;
                }
                Event::Done(n, outcome) => (n, outcome),
            };
            self.running.remove(&n);
            if !matches!(outcome.end, End::Good) && self.commands.is_common(n) && self.ids[n as usize].is_none() {
                self.build_here(n, &outcome);
                continue;
            }
            if !matches!(outcome.end, End::Doubtful(_)) {
                outcome.report.others.iter().for_each(|line| self.screen.text(line));
            }
            match &outcome.end {
                End::Good => {
                    if self.commands.is_common(n) {
                        self.uses.add(self.commands.unique_name(n), &outcome.id);
                    }
                    self.said[n as usize].clone_from(&outcome.said);
                    self.give(n, outcome.id.clone(), Part::Metadata);
                    self.give(n, outcome.id.clone(), Part::Everything);
                }
                End::Wrong => {
                    let name = name_of(&self.shared.build, n);
                    self.screen.diagnostics(&name, &outcome.report.diagnostics, true);
                    if !is_wrong && !self.running.is_empty() && !keeps_going {
                        self.screen.warning("build failed, waiting for other jobs to finish...");
                    }
                    is_wrong = true;
                }
                // If the program is wrong, it does not matter what else is.
                End::Doubtful(_) if is_wrong => {}
                End::Doubtful(why) => return Ok(Verdict::Again(why.clone())),
            }
            self.count(n, &outcome);
            self.outcomes.insert(n, outcome);
        }
        match self.missing.iter().position(|missing| *missing > 0) {
            _ if is_wrong => Ok(Verdict::Wrong),
            Some(n) => Err(format!("the unit {n} waits for something that nobody builds")),
            None => Ok(Verdict::Good),
        }
    }

    /// Builds a unit in the folder of the project, because the store cannot have it. If something is wrong with it, the user
    /// hears that now.
    fn build_here(&mut self, n: u32, outcome: &Outcome) {
        if self.screen.is_verbose {
            let why = if let End::Doubtful(why) = &outcome.end { why } else { "rustc refuses it" };
            self.screen.status("frc", &format!("only for this project: `{}`: {why}", self.commands.unique_name(n)));
        }
        self.uses.add(self.commands.unique_name(n), "");
        self.commands.keep_apart(n);
        self.start_if_ready(n);
    }

    /// Ends all programs that still run, and waits until they are gone.
    async fn stop(&mut self, cx: &Cx) {
        self.running.values().for_each(TaskHandle::abort);
        for (_, mut task) in mem::take(&mut self.running) {
            // How it ended does not matter any more. One that never ran sends no event, so we cannot wait for that.
            drop(task.join(cx).await);
        }
    }

    /// Tells those who wait for a part of a unit that it is there.
    fn give(&mut self, n: u32, id: String, part: Part) {
        if part == Part::Metadata && self.ids[n as usize].is_some() {
            return;
        }
        self.ids[n as usize] = Some(id);
        for (next, wanted) in self.dependents[n as usize].clone() {
            if wanted == part {
                self.missing[next as usize] -= 1;
                self.start_if_ready(next);
            }
        }
    }

    /// Shows a line for the package of a unit, if it is the first one of it that is built.
    fn name(&mut self, n: u32) {
        let build = &self.shared.build;
        let unit = build.graph.unit(n);
        if self.named.insert(unit.package.clone()) {
            let what = if unit.mode == Mode::Check { "Checking" } else { "Compiling" };
            self.screen.status(what, &build.package(n).described());
        }
    }

    fn count(&mut self, n: u32, outcome: &Outcome) {
        let build = &self.shared.build;
        let (unit, name) = (build.graph.unit(n), &build.package(n).name);
        match unit.mode {
            _ if outcome.is_fresh => self.summary.add_fresh(self.commands.is_common(n)),
            Mode::RunScript => self.summary.add_script(),
            Mode::Check => self.summary.add(name, &outcome.report, None),
            _ => {
                let why = self.igor.as_ref().err().map_or("nobody said who made the code", String::as_str);
                self.summary.add(name, &outcome.report, Some(why));
            }
        }
        if is_linked(build, n) && !outcome.is_fresh && matches!(outcome.end, End::Good) {
            for link in &outcome.links {
                self.summary.add_link(name, &link.who, &link.why);
            }
            if outcome.links.is_empty() {
                let why = self.other_linker(n).unwrap_or_else(|| "nobody said who linked".into());
                self.summary.add_link(name, "another linker", &why);
            }
        }
    }

    /// Shows the warnings about everything that was built, always in the same order.
    fn show_warnings(&mut self) {
        for (n, outcome) in &self.outcomes {
            if matches!(outcome.end, End::Good) && !outcome.report.diagnostics.is_empty() {
                let name = name_of(&self.shared.build, *n);
                if self.shared.build.graph.unit(*n).mode == Mode::RunScript {
                    outcome.report.diagnostics.iter().for_each(|warning| self.screen.text(&warning.text));
                } else {
                    self.screen.diagnostics(&name, &outcome.report.diagnostics, false);
                }
            }
        }
    }

    fn job(&mut self, n: u32) -> Result<Job, String> {
        // Now it is clear where everything is that it needs.
        self.commands.follow(n);
        let build = &self.shared.build;
        let unit = build.graph.unit(n);
        let who = match unit.mode {
            Mode::RunScript => Who::Script,
            Mode::Build | Mode::Test if self.igor.is_ok() && build.platform(unit).triple == PLATFORM => Who::Igor,
            _ => Who::Rustc,
        };
        let command = self.commands.command(n, |script| self.said[script as usize].as_ref())?;
        let files = if who == Who::Script { Vec::new() } else { self.commands.files(n)? };
        let need = |need: &u32| self.ids[*need as usize].clone().ok_or("something starts before what it needs");
        let name = self.commands.unique_name(n);
        Ok(Job {
            n,
            known: self.uses.units.get(&name).cloned(),
            name,
            who,
            command,
            needs: self.needs[n as usize].iter().map(need).collect::<Result<_, _>>()?,
            is_common: self.commands.is_common(n),
            home: self.commands.home(n).to_owned(),
            folder: self.commands.folder(n),
            results: files.into_iter().map(|file| file.path).collect(),
            sources: self.commands.sources(n),
            published: self.commands.published(n)?,
            links_with_us: who == Who::Igor && is_linked(build, n) && self.other_linker(n).is_none(),
            threads: None,
        })
    }

    /// Why it is not ours to link a unit: what rustc makes alone it also links alone, and the user can want a certain linker.
    fn other_linker(&self, n: u32) -> Option<String> {
        let build = &self.shared.build;
        let unit = build.graph.unit(n);
        let platform = build.platform(unit);
        if let Err(why) = &self.igor {
            return Some(why.clone());
        }
        if let Some(linker) = &platform.linker {
            return Some(format!("the configuration names `{linker}`"));
        }
        let is_about =
            |flag: &&String| ["linker", "fuse-ld", "link-self-contained"].iter().any(|word| flag.contains(word));
        let flag = platform.flags.iter().chain(&unit.profile.rustflags).find(is_about)?;
        Some(format!("the flags for rustc say `{flag}`"))
    }
}

fn read_times(file: &Path) -> BTreeMap<String, u64> {
    let text = fs::read_to_string(file).unwrap_or_default();
    let times = json::read(&text).ok();
    let times = times.as_ref().and_then(Value::table).into_iter().flatten();
    times.filter_map(|(name, time)| Some((name.to_string(), time.number()?.try_into().ok()?))).collect()
}

fn write_times(file: &Path, times: &BTreeMap<String, u64>) -> io::Result<()> {
    let number = |time: &u64| Value::Word(time.to_string().into());
    let table: Table = times.iter().map(|(name, time)| (name.as_str().into(), number(time))).collect();
    let mut text = String::new();
    json::write(&Value::Table(table), &mut text);
    replace(file, &text)
}

#[cfg(test)]
mod tests {
    use super::threads;

    #[test]
    fn who_is_alone_gets_more_threads() {
        for (jobs, busy, expected) in [
            (128, 1, Some(12)),
            (128, 10, Some(12)),
            (128, 11, Some(11)),
            (128, 42, Some(3)),
            (128, 43, None),
            (8, 1, Some(8)),
            (8, 3, None),
            (2, 1, None),
            (1, 1, None),
        ] {
            assert_eq!(threads(jobs, busy), expected, "{busy} of {jobs}");
        }
    }
}
