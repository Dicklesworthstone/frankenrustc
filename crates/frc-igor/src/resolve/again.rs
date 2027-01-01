//! Expands the crate once more without rustc, to measure Scalpel alone.
//!
//! [`alone`](super::alone) writes down every answer that Scalpel gets while it expands the crate by itself: what other
//! crates contain, and what the functions of macro crates made. Here it gets the same answers again, in the same order. So
//! neither reading metadata nor calling those functions counts, and nothing is compared on the way. Files are read again.
//!
//! `FRC_IGOR_WORKERS` is a list of numbers such as `1,8,64`. For each of them, so many workers read the files ahead, read what
//! calls made and go through the signatures and bodies together, and they must find the same.

use std::collections::HashMap;
use std::ops::Range;
use std::path::Path;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

use asupersync::runtime::RuntimeBuilder;
use asupersync::types::Budget;
use frc_scalpel::crew::{Crew, Next};
use frc_scalpel::expand::{Crate, Effort, Left, Loaded, Meanings, Others, Shared};
use frc_scalpel::files::{Disk, Files};
use frc_scalpel::hygiene::Expansion;
use frc_scalpel::macros::Output;
use frc_scalpel::names::{Children, Contexts, Def, Fault, ForeignModule, Lint, Name, Words, World};
use frc_scalpel::piece::Rules;
use frc_scalpel::text::Text;
use frc_scalpel::token::Stream;
use frc_spark::{Config, Priority, Worker, scope, session};

use super::replay::{Replay, Setup, Step};
use crate::types::start_all;

/// What is needed to do it again.
pub struct Again<'a> {
    pub root: &'a Path,
    pub setup: &'a Setup,
    pub rules: &'a Rules,
    pub deepest: u32,
    /// What was said the first time, and the features that were asked for.
    pub steps: &'a [Step],
    pub features: &'a HashMap<String, bool>,
    /// All words of the first time.
    pub words: &'a Words,
}

/// Everything that came out.
pub struct Found {
    meanings: Meanings,
    /// What is wrong in signatures and bodies.
    faults: Vec<Fault>,
    lints: Vec<(Lint, Name)>,
    /// So many tokens, nodes, contexts and expansions there are.
    counts: [usize; 4],
}

/// The fastest of some tries.
#[derive(Default)]
pub struct Measured {
    pub effort: Effort,
    /// What the expansion takes, and the walk through signatures and bodies.
    pub alone: [Duration; 2],
    /// What reading the files ahead, the rest of the expansion and the walk take for so many workers.
    pub together: Vec<(usize, [Duration; 3])>,
}

fn counts<W: Others>(krate: &Crate<'_, W>) -> [usize; 4] {
    let [contexts, expansions] = krate.names.contexts.hygiene.counts();
    [krate.output.tokens.len(), krate.files.nodes as usize, contexts, expansions]
}

impl Found {
    /// Whether this crate came out the same.
    pub fn is_of<W: Others>(&self, krate: &Crate<'_, W>, meanings: &Meanings) -> bool {
        self.meanings == *meanings && self.counts == counts(krate)
    }
}

/// Walks, and returns only what the walk itself complained about.
fn walk<'a>(
    krate: &mut Crate<'a, Told<'a>>,
    bodies: impl FnOnce(&mut Crate<'a, Told<'a>>) -> Result<Meanings, Left>,
) -> Result<(Duration, Found), Left> {
    let before = [krate.names.faults.len(), krate.names.lints.len()];
    let start = Instant::now();
    let meanings = bodies(krate)?;
    let spent = start.elapsed();
    let (faults, lints) = (krate.names.faults.split_off(before[0]), krate.names.lints.split_off(before[1]));
    Ok((spent, Found { meanings, faults, lints, counts: counts(krate) }))
}

impl Again<'_> {
    pub fn measure(&self, tries: usize, is_same: impl Fn(&Found) -> bool) -> Result<Measured, String> {
        let left = |left: Left| format!("{left:?}");
        let mut measured = Measured { alone: [Duration::MAX; 2], ..Measured::default() };
        let teams = std::env::var("FRC_IGOR_WORKERS").unwrap_or_default();
        let teams = teams.split(',').filter(|team| !team.is_empty());
        let teams: Vec<_> = teams.map(|team| team.parse().expect("FRC_IGOR_WORKERS is a list of numbers")).collect();
        for number in 1..=tries {
            let ([_, expanded], mut krate) = self.expand(None).map_err(left)?;
            let (walked, found) = walk(&mut krate, Crate::bodies).map_err(left)?;
            if !is_same(&found) {
                return Err(format!("{:?}", found.counts));
            }
            measured.effort = krate.effort;
            measured.alone = [measured.alone[0].min(expanded), measured.alone[1].min(walked)];
            if number == tries && !teams.is_empty() {
                measured.together = self.together(&krate.names.world, &found, tries, &teams)?;
            }
        }
        Ok(measured)
    }

    /// Returns what reading the files ahead took, if there is a crew, and the rest.
    fn expand(&self, crew: Option<&dyn Crew>) -> Result<([Duration; 2], Crate<'_, Told<'_>>), Left> {
        let files = Files::new(self.setup.edition, Box::new(Disk));
        let world = Told {
            replay: Replay { steps: self.steps, next: 0 },
            words: self.words.clone(),
            features: self.features,
            variables: HashMap::new(),
            places: Arc::default(),
            in_any_order: false,
        };
        let mut krate = Crate::new(world, &self.setup.options(), self.rules, files, self.deepest);
        let start = Instant::now();
        if let Some(crew) = crew {
            krate.files.read_ahead(self.root, &self.rules.config, crew);
        }
        let read = start.elapsed();
        match crew {
            Some(crew) => krate.expand_with(self.root, crew)?,
            None => krate.expand(self.root)?,
        }
        krate.names.finish();
        let spent = [read, start.elapsed() - read];
        // The comparison asked for them here, and that brings in more of other crates.
        drop(krate.names.modules());
        Ok((spent, krate))
    }

    /// Lets teams do it. `done` was told all that they can ask for, and `expected` is what has to come out.
    fn together(
        &self,
        done: &Told<'_>,
        expected: &Found,
        tries: usize,
        teams: &[usize],
    ) -> Result<Vec<(usize, [Duration; 3])>, String> {
        let runtime = RuntimeBuilder::new().worker_threads(1).enable_platform_reactor(false);
        let most = teams.iter().copied().max().unwrap_or(1);
        let runtime = runtime.scoped_cpu_worker_limit(most).build().map_err(|error| error.to_string())?;
        let cx = runtime.handle().request_cx_with_budget(Budget::INFINITE);
        let measure = |&team: &usize| {
            // Other programs may hold some of the cores.
            let config = Config { workers: Some(team), unpinned: true };
            let result = session(&cx, &config, |w| {
                start_all(w, team);
                let mut fastest = [Duration::MAX; 3];
                for _ in 0..tries {
                    let ([read, expanded], mut krate) = self.expand(Some(&Team(w)))?;
                    // Answers have numbers of contexts in them, and every worker must have them under the same numbers.
                    for step in &self.steps[krate.names.world.replay.next..done.replay.next] {
                        step.change(&mut krate.names.contexts);
                    }
                    krate.names.world.places = done.places.clone();
                    krate.names.world.in_any_order = true;
                    // The walk does not change the crate.
                    for _ in 0..WALKS {
                        let (walked, found) = walk(&mut krate, |krate| krate.bodies_with(&Team(w)))?;
                        let is_same = found.meanings == expected.meanings
                            && (&found.faults, &found.lints) == (&expected.faults, &expected.lints);
                        if !is_same {
                            return Ok(None);
                        }
                        let spent = [read, expanded, walked];
                        fastest = [0, 1, 2].map(|at| fastest[at].min(spent[at]));
                    }
                }
                Ok(Some(fastest))
            });
            let (result, _) = result.map_err(|error| error.to_string())?;
            let fastest = result.map_err(|left: Left| format!("{left:?}"))?;
            Ok((team, fastest.ok_or_else(|| format!("{team} workers found something else"))?))
        };
        teams.iter().map(measure).collect()
    }
}

/// The workers of a session as a crew.
struct Team<'w>(&'w Worker);

impl Crew for Team<'_> {
    fn share(&self, count: usize, work: &(dyn Fn(&mut Next<'_>) + Sync)) {
        let started = AtomicUsize::new(0);
        let started = &started;
        let work = move |w: &Worker| {
            work(&mut || {
                w.checkpoint();
                let next = started.fetch_add(1, Ordering::Relaxed);
                (next < count).then_some(next)
            });
        };
        scope(self.0, Priority::Bulk, |all| {
            for _ in 1..self.0.team().min(count) {
                all.spawn(self.0, work);
            }
            work(self.0);
        });
    }
}

/// A question to the rest of the world. Each has always the same answer.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Asked {
    Crate(Name),
    Joined(Name, Name),
    Module(Def),
    Children(Def),
    Home(Def),
    Helpers(Def),
    Builtin(Def),
    ConstantInputs(Def),
    Lifetimes(Def),
}

/// Gives the answers from before.
struct Told<'a> {
    replay: Replay<'a>,
    words: Words,
    features: &'a HashMap<String, bool>,
    variables: HashMap<String, Option<String>>,
    /// The place of each answer that was given.
    places: Arc<HashMap<Asked, usize>>,
    /// Whether the questions come as they like. Then all answers must have been given once.
    in_any_order: bool,
}

const ANOTHER: &str = "Scalpel asks something else than before";

/// So many times a team walks over each expansion.
const WALKS: usize = 5;

/// Adds texts where the first answer did.
fn add(texts: &[Arc<Text>], files: &mut Files) {
    for text in texts {
        files.add_text(text.clone()).expect("they fitted before");
    }
}

impl<'a> Told<'a> {
    fn ask<T>(&mut self, asked: Asked, answer: impl FnOnce(&mut Replay<'a>) -> T) -> T {
        if self.in_any_order {
            self.replay.next = *self.places.get(&asked).expect(ANOTHER);
        }
        let told = answer(&mut self.replay);
        if !self.in_any_order {
            Arc::make_mut(&mut self.places).insert(asked, self.replay.next - 1);
        }
        told
    }
}

impl World for Told<'_> {
    fn crate_named(&mut self, name: Name) -> Option<Def> {
        self.ask(Asked::Crate(name), |replay| replay.crate_named(name))
    }

    fn joined(&mut self, outer: Name, inner: Name) -> Name {
        self.ask(Asked::Joined(outer, inner), |replay| replay.joined(outer, inner))
    }

    fn module(&mut self, module: Def, contexts: &mut Contexts) -> ForeignModule {
        self.ask(Asked::Module(module), |replay| replay.module(module, contexts))
    }

    fn children(&mut self, module: Def, contexts: &mut Contexts) -> Arc<Children> {
        self.ask(Asked::Children(module), |replay| replay.children(module, contexts))
    }

    fn home_of(&mut self, of_macro: Def) -> Def {
        self.ask(Asked::Home(of_macro), |replay| replay.home_of(of_macro))
    }

    fn helpers(&mut self, of_macro: Def) -> Vec<Name> {
        self.ask(Asked::Helpers(of_macro), |replay| replay.helpers(of_macro))
    }

    fn builtin(&mut self, of_macro: Def) -> Option<Name> {
        self.ask(Asked::Builtin(of_macro), |replay| replay.builtin(of_macro))
    }

    fn constant_inputs(&mut self, function: Def) -> Vec<u32> {
        self.ask(Asked::ConstantInputs(function), |replay| replay.constant_inputs(function))
    }

    fn lifetimes(&mut self, def: Def) -> u32 {
        self.ask(Asked::Lifetimes(def), |replay| {
            let Step::Lifetimes(count) = replay.answer() else { panic!("{ANOTHER}") };
            *count
        })
    }
}

impl<'a> Shared for Told<'a> {
    type Own = Told<'a>;

    fn own(&self) -> Told<'a> {
        let (replay, words) = (Replay { steps: self.replay.steps, next: 0 }, self.words.clone());
        let places = self.places.clone();
        Told { replay, words, features: self.features, variables: HashMap::new(), places, in_any_order: true }
    }
}

impl Others for Told<'_> {
    fn words(&mut self) -> &mut Words {
        &mut self.words
    }

    fn load(&mut self, _: Def, files: &mut Files, contexts: &mut Contexts) -> Result<Loaded, Left> {
        let Step::Loaded(texts, loaded) = self.replay.answer_in(contexts) else { panic!("{ANOTHER}") };
        add(texts, files);
        Ok(loaded.clone())
    }

    fn run(
        &mut self,
        _: Expansion,
        files: &mut Files,
        contexts: &mut Contexts,
        output: &mut Output,
    ) -> Result<Range<usize>, Left> {
        let Step::Made(texts, tokens) = self.replay.answer_in(contexts) else { panic!("{ANOTHER}") };
        add(texts, files);
        let Stream { list, starts, marks, .. } = tokens;
        let first = output.tokens.len();
        output.tokens.list.extend_from_slice(list);
        output.tokens.starts.extend_from_slice(starts);
        output.tokens.marks.extend_from_slice(marks);
        Ok(first..output.tokens.len())
    }

    fn declare(&mut self, _: Def, _: Name, _: &[Name]) {}

    fn variable(&mut self, name: &str) -> Option<String> {
        self.variables.entry(name.to_owned()).or_insert_with(|| std::env::var(name).ok()).clone()
    }

    fn has_feature(&mut self, name: &str) -> bool {
        *self.features.get(name).expect(ANOTHER)
    }
}
