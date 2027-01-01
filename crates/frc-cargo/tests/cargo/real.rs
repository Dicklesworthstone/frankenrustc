//! Our command lines against Cargo's for real workspaces. Nothing is compiled: instead of rustc, something starts that only
//! makes the files that Cargo waits for, and the build scripts have nothing to say. So this is about what follows from
//! manifests, lock files and configuration. What follows from the words of build scripts is in [`crate::commands`].

use crate::calls::{self, Call};
use crate::commands::{both_empty, folders, pairs, starts, texts, to_build};
use crate::kept::said;
use crate::place::Place;
use frc_cargo::Problem;
use frc_cargo::command::Commands;
use frc_cargo::graph::Mode;
use frc_cargo::script::Said;
use std::collections::BTreeMap;
use std::fs;
use std::path::Path;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::Instant;

const BUILDS: [&[&str]; 4] = [
    &["build", "--workspace", "--all-targets"],
    &["build", "--release"],
    &["check", "--workspace"],
    // This also compares how all tests start, and the examples in the documentation.
    &["test", "--workspace"],
];

/// How a comparison ended. The text says how many calls there were, or why it ended like this.
#[derive(Clone, Copy, PartialEq)]
enum End {
    Same,
    Different,
    /// We say that only Cargo can do it.
    OnlyForCargo,
    /// Cargo does not build this either, for example because a package is not on this machine.
    NotByCargo,
}

const ENDS: [(End, &str); 4] = [
    (End::Same, "the same"),
    (End::Different, "DIFFERENT"),
    (End::OnlyForCargo, "only for Cargo"),
    (End::NotByCargo, "not built by Cargo"),
];

/// `FRC_WORKSPACES` names a file with the folder of a workspace in each line. Nothing in these folders is changed. Packages
/// have to be there already, in Cargo's usual folder or in the one that `FRC_CARGO_HOME` names.
#[test]
#[ignore = "needs a list of workspaces in FRC_WORKSPACES"]
fn real_workspaces_are_the_same() {
    let list = std::env::var("FRC_WORKSPACES").expect("FRC_WORKSPACES names a list");
    let list = fs::read_to_string(list).expect("a list");
    let list: Vec<&str> = list.lines().filter(|line| !line.trim().is_empty()).collect();
    let mut place = Place::new("real");
    // The packages can be in another folder than those of the Cargo that runs this test.
    for (name, from) in [("HOME", "HOME"), ("CARGO_HOME", "CARGO_HOME"), ("CARGO_HOME", "FRC_CARGO_HOME")] {
        if let Ok(value) = std::env::var(from) {
            place.environment.insert(name.to_owned(), value);
        } else if name == from {
            place.environment.remove(name);
        }
    }
    let recorder = calls::recorder(&place);
    let (next, ends) = (AtomicUsize::new(0), Mutex::new(Vec::new()));
    std::thread::scope(|scope| {
        for _ in 0..8 {
            scope.spawn(|| {
                while let Some(folder) = list.get(next.fetch_add(1, Ordering::Relaxed)) {
                    for (n, build) in BUILDS.iter().enumerate() {
                        let (end, calls, why) = match compare(&place, &recorder, Path::new(folder), build) {
                            Ok((calls, times)) => (End::Same, calls, format!("{calls} calls, {times}")),
                            Err((end, why)) => (end, 0, why),
                        };
                        let name = ENDS.iter().find(|(own, _)| *own == end).map_or("", |(_, name)| name);
                        println!("{folder}: {}: {name}: {why}", build.join(" "));
                        ends.lock().expect("nobody failed").push((n, end, calls));
                    }
                }
            });
        }
    });
    let ends = ends.into_inner().expect("nobody failed");
    for (n, build) in BUILDS.iter().enumerate() {
        let calls: usize = ends.iter().filter(|(own, ..)| *own == n).map(|(_, _, calls)| calls).sum();
        let count = |end: End| ends.iter().filter(|(own, is, _)| *own == n && *is == end).count();
        let counts = ENDS.map(|(end, name)| format!("{} {name}", count(end))).join(", ");
        println!("{}: {counts}; {calls} calls are the same", build.join(" "));
    }
    assert!(ends.iter().all(|(_, end, _)| *end != End::Different), "some are different");
    assert!(ends.iter().any(|(_, end, _)| *end == End::Same), "nothing was compared");
}

/// Gives the number of calls if all are the same, and how long it took to find out about them.
fn compare(place: &Place, recorder: &Path, folder: &Path, build: &[&str]) -> Result<(usize, String), (End, String)> {
    static COUNT: AtomicUsize = AtomicUsize::new(0);
    let own = place.folder.join(COUNT.fetch_add(1, Ordering::Relaxed).to_string());
    let (records, target) = (own.join("records"), own.join("target"));
    fs::create_dir_all(&records).expect("a folder");
    let arguments = [build, &["--locked", "--offline", "-j", "4"]].concat();
    let to_target = ["--target-dir", target.to_str().expect("UTF-8")];
    let (for_cargo, mut more) = calls::for_cargo(recorder, &records, &[&arguments[..], &to_target].concat());
    more.push(("STAND_IN", "1".to_owned()));
    let cargo = place.cargo(folder, &texts(&for_cargo), &pairs(&more));
    let (store, start) = (own.join("store"), Instant::now());
    let found = place.find(folder, &arguments, Some(&store));
    let asked = start.elapsed();
    if !cargo.status.success() {
        let said = String::from_utf8_lossy(&cargo.stderr);
        let error = said.lines().find(|line| line.starts_with("error")).unwrap_or_default().to_owned();
        // Then we have to say no as well, unless the stand-in for rustc is the reason.
        let end = if found.is_ok() && !said.contains("could not compile") { End::Different } else { End::NotByCargo };
        return Err((end, error));
    }
    let build = found.map_err(|problem| match problem {
        Problem::Unsupported(why) => (End::OnlyForCargo, why),
        problem => (End::Different, format!("Cargo builds it, and we say: {problem}")),
    })?;
    let folders = folders(&build, &own.join("output"));
    let commands = Commands::new(&build, &place.environment, &folders, 4);
    let scripts: BTreeMap<u32, Said> = (0..build.graph.units.len() as u32)
        .filter(|unit| build.graph.unit(*unit).mode == Mode::RunScript)
        .map(|unit| (unit, Said::read(b"", build.package(unit)).expect("nothing is nothing wrong")))
        .collect();
    let (mut ours, mut theirs) = both_empty(&build, &commands, &folders, &target);
    let only_for_cargo = |why: String| (End::OnlyForCargo, why);
    for unit in to_build(&build) {
        let command = commands.command(unit, |script| scripts.get(&script)).map_err(only_for_cargo)?;
        ours.add(&commands.folder(unit), Call::of(&command, &place.environment));
    }
    let of_all = place.setting(folder, &arguments).map_err(only_for_cargo)?.arguments;
    for command in starts(&build, &commands, &scripts, &of_all, folder).map_err(only_for_cargo)? {
        ours.add_start(Call::of(&command, &place.environment));
    }
    calls::add_cargo(&mut theirs, &records, &target);
    let count = calls::compare(ours, theirs).map_err(|why| (End::Different, why))?;
    // The second time nobody asks Cargo, and the answer is the same.
    let start = Instant::now();
    let again = place.find(folder, &arguments, Some(&store));
    let times = format!("asked in {} ms, kept in {} ms", asked.as_millis(), start.elapsed().as_millis());
    let again = again.map_err(|problem| (End::Different, format!("the second time we say: {problem}")))?;
    if !again.was_kept {
        return Err((End::Different, format!("the answer was not kept: {:?}", build.not_kept)));
    }
    let is_same = said(again) == said(build);
    if is_same { Ok((count, times)) } else { Err((End::Different, "another answer was kept".into())) }
}
