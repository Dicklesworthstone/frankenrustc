//! Nobody makes code from a damaged export.
//!
//! [`tables`] and [`code`] know one way to break each rule on purpose, in any place of any export, and where the checker
//! has to find it. [`blind`] changes files without knowing what that means. Then only those files matter that the checker
//! accepts: whoever reads them must not stumble.
//!
//! The tests take a few places and a few changes. `for_a_long_time` goes on for as long as somebody asks, over the exports
//! of whole projects.

mod blind;
mod code;
#[path = "../support/exports.rs"]
mod exports;
mod records;
mod tables;

use std::collections::{BTreeMap, BTreeSet};
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::Path;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

use frc_export::*;
use rustix::time::{ClockId, clock_gettime};

use crate::blind::{Judge, Random};
use crate::records::Records;

/// The exports of the test programs, with one that contains what they lack. Says which compiler has made them.
fn exports(of: &str) -> Vec<(&'static str, Vec<u8>)> {
    let igor = std::process::Command::new(env!("CARGO_BIN_EXE_frc-igor")).arg("-vV").output().unwrap();
    println!("{}", String::from_utf8_lossy(&igor.stdout));
    let flags = ["--edition=2024", "--crate-type=rlib", "-Copt-level=3", "-Cdebuginfo=2"];
    let mut all = exports::exports(of);
    all.push(("parts", exports::export("mutate/parts", &format!("{of}-parts"), &flags)));
    all
}

/// A way to break a rule: the rule, a part of what the checker says, and who does it in the place with some number. That
/// returns where the flaw is, or nothing if there are not so many places.
pub struct Fault(pub Rule, pub &'static str, pub fn(&mut Records, usize) -> Option<At>);

fn faults() -> impl Iterator<Item = &'static Fault> {
    tables::FAULTS.iter().chain(code::FAULTS)
}

pub fn check(file: &[u8]) -> Result<Found, Flaw> {
    Tables::checked(Export::open(file)?).map(|(_, found)| found)
}

/// Does some work for each of these numbers, on every core.
fn on_all_cores(numbers: impl Iterator<Item = usize> + Send, work: impl Fn(usize) + Sync) {
    let numbers = Mutex::new(numbers);
    std::thread::scope(|scope| {
        for _ in 0..std::thread::available_parallelism().map_or(4, |count| count.get()).min(32) {
            scope.spawn(|| {
                loop {
                    // The lock is free again while somebody works.
                    let Some(number) = numbers.lock().unwrap().next() else { break };
                    work(number);
                }
            });
        }
    });
}

#[test]
fn good_exports_are_accepted_and_survive_being_taken_apart() {
    for (name, file) in exports("apart") {
        let found = check(&file).unwrap_or_else(|flaw| panic!("{name}: {flaw}"));
        assert!(found.instances > 5 && found.places > 100, "{name}: {found:?}");
        assert!(Records::read(&file).write() == file, "{name} has become another file");
    }
}

/// What became of the files that one fault was put into.
#[derive(Default)]
struct Tried {
    files: usize,
    /// How often the checker found the fault where it is, and called it by its name.
    hits: usize,
    /// How often it found something else first, and one of these flaws.
    others: usize,
    other: Option<String>,
}

#[test]
fn every_fault_is_found_where_it_is() {
    /// In how many places of each export.
    const PLACES: usize = 4;
    let files = exports("faults");
    let records: Vec<_> = files.iter().map(|(name, file)| (*name, Records::read(file))).collect();
    let all: Vec<_> = faults().collect();
    let tried: Vec<_> = all.iter().map(|_| Mutex::new(Tried::default())).collect();
    let accepted = Mutex::new(Vec::new());
    on_all_cores(0..all.len() * records.len() * PLACES, |at| {
        let (at, place) = (at / PLACES, at % PLACES);
        let (fault, (name, good)) = (at / records.len(), &records[at % records.len()]);
        let Fault(rule, why, make) = all[fault];
        let mut file = good.clone();
        let Some(here) = make(&mut file, place) else { return };
        let found = catch_unwind(|| check(&file.write()));
        let mut tried = tried[fault].lock().unwrap();
        tried.files += 1;
        match found {
            Ok(Err(flaw)) if flaw.rule == *rule && flaw.why.contains(why) && flaw.at == here => tried.hits += 1,
            Ok(Err(flaw)) => {
                tried.others += 1;
                tried.other.get_or_insert_with(|| format!("{name} {place}: {flaw}, and not at {here:?}"));
            }
            Ok(Ok(_)) => accepted.lock().unwrap().push(format!("{rule:?} `{why}`, {name} {place}, at {here:?}")),
            Err(_) => accepted.lock().unwrap().push(format!("PANIC: {rule:?} `{why}`, {name} {place}, at {here:?}")),
        }
    });
    let mut missed = Vec::new();
    for (Fault(rule, why, _), tried) in all.iter().zip(&tried) {
        let Tried { files, hits, others, other } = &*tried.lock().unwrap();
        let other = other.as_ref().filter(|_| *hits == 0);
        println!("{rule:?} `{why}`: {files} files, {hits} found there, {others} found otherwise {other:?}");
        if *hits == 0 {
            missed.push(format!("{rule:?} `{why}`: {files} files, {other:?}"));
        }
    }
    let accepted = accepted.into_inner().unwrap();
    assert!(accepted.is_empty(), "{} damaged files were accepted:\n{}", accepted.len(), accepted.join("\n"));
    assert!(missed.is_empty(), "{} faults were never found where they are:\n{}", missed.len(), missed.join("\n"));
    let rules: BTreeSet<_> = all.iter().map(|one| one.0).collect();
    assert!(Rule::ALL.iter().all(|rule| rules.contains(rule)), "each rule is broken by somebody");
}

/// What became of files that were changed without knowing what that means.
#[derive(Default)]
struct Blindly {
    files: usize,
    refused: BTreeMap<Rule, usize>,
    accepted: usize,
    /// What the readers of accepted files do not know how to handle, and how often that came.
    missing: BTreeMap<String, usize>,
    /// Files that a reader stumbled over.
    wrong: Vec<String>,
}

impl Blindly {
    fn report(&self) -> String {
        let refused: usize = self.refused.values().sum();
        let mut text =
            format!("{} files, {refused} refused {:?}, {} accepted\n", self.files, self.refused, self.accepted);
        for (why, count) in &self.missing {
            text += &format!("{count:>7} {why}\n");
        }
        text
    }
}

/// Changes one of the exports in the way that the number says, and judges it.
fn once(files: &[(String, Records)], seed: u64, all: &Mutex<Blindly>) {
    let mut random = Random::new(seed);
    let (name, good) = random.one_of(files);
    let mut file = good.clone();
    let changes: Vec<_> = (0..1 + random.below(2)).map(|_| blind::change(&mut file, &mut random)).collect();
    let bytes = file.write();
    let what = || format!("FRC_SEED={seed}: {name}: {}", changes.join(", then "));
    let checked = catch_unwind(|| check(&bytes));
    let judged = match &checked {
        Ok(Ok(_)) => Some(catch_unwind(AssertUnwindSafe(|| Judge::of(&bytes, good)))),
        _ => None,
    };
    let mut all = all.lock().unwrap();
    all.files += 1;
    match (checked, judged) {
        (Err(_), _) => all.wrong.push(format!("the checker panics: {}", what())),
        (Ok(Err(flaw)), _) => *all.refused.entry(flaw.rule).or_default() += 1,
        (_, Some(Err(_))) => all.wrong.push(format!("a reader panics: {}", what())),
        (_, judged) => {
            let judge = judged.and_then(Result::ok).unwrap();
            all.accepted += 1;
            judge.missing.into_iter().for_each(|why| *all.missing.entry(why).or_default() += 1);
            let wrong = judge.wrong.into_iter().take(3).map(|why| format!("{why}: {}", what()));
            all.wrong.extend(wrong);
        }
    }
}

#[test]
fn what_is_accepted_can_be_read() {
    let seed = std::env::var("FRC_SEED").ok().map(|seed| seed.parse::<u64>().unwrap());
    let count = if seed.is_some() { 1 } else { 1_500 };
    let files: Vec<_> = exports("blind").iter().map(|(name, file)| (name.to_string(), Records::read(file))).collect();
    let all = Mutex::new(Blindly::default());
    on_all_cores(0..count, |at| once(&files, seed.unwrap_or(at as u64), &all));
    let all = all.into_inner().unwrap();
    println!("{}", all.report());
    assert!(all.wrong.is_empty(), "{} files:\n{}", all.wrong.len(), all.wrong.join("\n"));
    if seed.is_none() {
        assert!(all.accepted > count / 20 && all.refused.len() > 8, "{}", all.report());
    }
}

/// The checker knows the number of a lane as a number like all others. Whoever makes code knows what it means.
#[test]
fn lanes_that_no_vector_has_get_a_name() {
    let file = exports("lanes").pop().unwrap().1;
    let good = Records::read(&file);
    let (mut in_memory, mut in_constants) = (good.clone(), good.clone());
    for memory in &good.allocs {
        if let Alloc::Memory { data, pointers, .. } = memory
            && pointers.is_empty()
        {
            in_memory.bytes[data.start as usize..][..data.len as usize].fill(0xFF);
        }
    }
    for value in &mut in_constants.consts {
        let is_u32 = value.ty.is_some_and(|ty| matches!(good.types[ty.index()], Type::Uint { bytes: 4 }));
        if let (ConstValue::Bits { bits, .. }, true) = (&mut value.value, is_u32) {
            *bits = 99;
        }
    }
    let of_both = [
        (in_memory, "a shuffle with a lane that neither vector has"),
        (in_constants, "a lane that the vector does not have"),
    ];
    for (changed, why) in of_both {
        let file = changed.write();
        check(&file).unwrap_or_else(|flaw| panic!("{flaw}"));
        let Judge { missing, wrong } = Judge::of(&file, &good);
        assert!(wrong.is_empty(), "{}", wrong.join("\n"));
        assert!(missing.iter().any(|one| one.contains(why)), "`{why}` is not in {missing:?}");
    }
    assert!(Judge::of(&file, &good).missing.is_empty(), "nothing has changed");
}

/// Values lie in each other as deep as somebody declares them, and types go as deep as the format allows. Both have to fit
/// into the stack of a thread, which has 2 MiB here.
#[test]
fn what_is_deep_does_not_need_a_deep_stack() {
    const CLOSURES: u32 = 100_000;
    let holds_one = |(_, file): &(_, Vec<u8>)| {
        let file = Records::read(file);
        file.layout(0, tables::only_holds_one).map(|at| (file, at))
    };
    let (good, innermost) = exports("deep").iter().find_map(holds_one).expect("a closure that captures one thing");
    let mut file = good.clone();
    // Each closure holds the next one, and the last one what it held before. Only a region tells them apart.
    let innermost = file.layouts[innermost].clone();
    let Type::Closure { def, .. } = file.types[innermost.ty.index()] else { unreachable!() }; // ubs:ignore - a test
    let all: Vec<_> = (0..CLOSURES)
        .map(|index| {
            let region = Region::Param { index, name: StrId(0) };
            file.push_type(Type::Closure { def, args: vec![Arg::Region { region }] })
        })
        .collect();
    let next = all[1..].iter().copied().chain([innermost.ty]);
    let holds = |ty: TyId, one: TyId| {
        let shape = Shape::Struct { fields: vec![Placed { offset: 0, ty: one }] };
        Layout { ty, shape, ..innermost.clone() }
    };
    file.layouts.extend(all.iter().zip(next).map(|(ty, next)| holds(*ty, next)));

    // Two types that are the same up to a lifetime in their innermost part, and a tuple of one with a field of the other.
    let (u32_, steps) = (file.u32_(), DEEPEST - 3);
    let mut deep = |region: Region, mutable: bool| {
        let first = file.push_type(Type::Ref { region, to: u32_, mutable });
        let pointer = Scalar { kind: ScalarKind::Pointer { space: 0 }, valid: None };
        let (size, repr) = (file.metas[0].pointer_bytes.into(), AbiRepr::Scalar { value: pointer });
        let shape = Shape::Primitive;
        let of_first =
            Layout { ty: first, size, align: size, sized: true, uninhabited: false, repr, shape, ..innermost.clone() };
        file.layouts.push(of_first.clone());
        (0..steps).fold(first, |one, _| {
            let ty = file.push_type(Type::Tuple { of: vec![one] });
            let shape = Shape::Struct { fields: vec![Placed { offset: 0, ty: one }] };
            file.layouts.push(Layout { ty, shape, ..of_first.clone() });
            ty
        })
    };
    let (one, same, other) = (deep(Region::Static, false), deep(Region::Erased, false), deep(Region::Erased, true));
    let whole = file.push_type(Type::Tuple { of: vec![one] });
    let mut of_whole = file.layout_of(one).unwrap().clone();
    of_whole.ty = whole;
    file.layouts.push(of_whole);
    let last = file.layouts.len() - 1;

    for (field, is_good) in [(one, true), (same, true), (other, false)] {
        file.layouts[last].shape = Shape::Struct { fields: vec![Placed { offset: 0, ty: field }] };
        let bytes = file.write();
        match check(&bytes) {
            Ok(_) => {
                assert!(is_good, "a reference is not a mutable one");
                // The program has functions that nobody can make yet, so something is missing in any case.
                let Judge { wrong, .. } = Judge::of(&bytes, &good);
                assert!(wrong.is_empty(), "{}", wrong.join("\n"));
            }
            Err(flaw) => {
                assert!(!is_good, "{flaw}");
                assert_eq!((flaw.rule, flaw.at), (Rule::Layout, records::record("Layout", last)), "{}", flaw.why);
            }
        }
    }
    file.layouts.pop();
    check(&file.write()).unwrap_or_else(|flaw| panic!("{flaw}"));
    file.push_type(Type::Tuple { of: vec![whole] });
    let flaw = check(&file.write()).expect_err("this is one step too many");
    assert!(flaw.rule == Rule::Form && flaw.why.contains("steps deep"), "{flaw}");
}

/// Goes on for `FRC_SECONDS` on every core, over the exports in the folder `FRC_EXPORTS`, from `FRC_SEED` on. One of three
/// files gets a fault whose place is known, and the others are changed blindly.
///
/// A panic is caught and reported with the seed. Nobody can catch a stack that overflows, so each thread writes the seed it
/// works on into a file of its own first.
///
/// A release build does not notice numbers that overflow. With `--config profile.release.package.frc-export.overflow-checks=true`
/// the checker does.
#[test]
#[ignore = "needs a folder with exports and a lot of time"]
fn for_a_long_time() {
    let number = |name: &str| std::env::var(name).ok().map(|text| text.parse::<u64>().unwrap());
    let (first, seconds) = (number("FRC_SEED").unwrap_or(1 << 32), number("FRC_SECONDS").unwrap_or(60));
    let mut files: Vec<_> =
        exports("long").iter().map(|(name, file)| (name.to_string(), Records::read(file))).collect();
    if let Some(folder) = std::env::var_os("FRC_EXPORTS") {
        let mut paths: Vec<_> = std::fs::read_dir(folder).unwrap().map(|file| file.unwrap().path()).collect();
        paths.retain(|path| path.extension().is_some_and(|ending| ending == "frcx"));
        paths.sort();
        for path in paths {
            let file = std::fs::read(&path).unwrap();
            check(&file).unwrap_or_else(|flaw| panic!("{}: {flaw}", path.display()));
            files.push((path.file_name().unwrap().to_string_lossy().into_owned(), Records::read(&file)));
        }
    }
    let seeds = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("seeds-{}", std::process::id()));
    std::fs::create_dir(&seeds).unwrap();
    println!("{} exports, seeds from {first} on, for {seconds} s", files.len());
    println!("the seeds that threads work on are in {}", seeds.display());
    let (begin, end) = (Instant::now(), Duration::from_secs(seconds));
    let (planted, hits) = (AtomicUsize::new(0), AtomicUsize::new(0));
    let (all, known) = (Mutex::new(Blindly::default()), faults().collect::<Vec<_>>());
    on_all_cores((0..).take_while(|_| begin.elapsed() < end), |at| {
        let seed = first + at as u64;
        std::fs::write(seeds.join(format!("{:?}", std::thread::current().id())), seed.to_string()).unwrap();
        if !seed.is_multiple_of(3) {
            return once(&files, seed, &all);
        }
        let mut random = Random::new(seed);
        let (name, good) = random.one_of(&files);
        let Fault(rule, why, make) = random.one_of(&known);
        let most = 1 << random.below(12);
        let place = random.below(most);
        let mut file = good.clone();
        let Some(here) = make(&mut file, place) else { return };
        planted.fetch_add(1, Ordering::Relaxed);
        let what = || format!("FRC_SEED={seed}: {name}: {rule:?} `{why}` in place {place}, at {here:?}");
        match catch_unwind(|| check(&file.write())) {
            Ok(Err(flaw)) => {
                let is_it = flaw.rule == *rule && flaw.why.contains(why) && flaw.at == here;
                hits.fetch_add(is_it.into(), Ordering::Relaxed);
            }
            Ok(Ok(_)) => all.lock().unwrap().wrong.push(format!("accepted: {}", what())),
            Err(_) => all.lock().unwrap().wrong.push(format!("the checker panics: {}", what())),
        }
    });
    let all = all.into_inner().unwrap();
    let hours = clock_gettime(ClockId::ProcessCPUTime).tv_sec as f64 / 3600.0;
    println!("{hours:.2} hours of CPU time, {} exports, seeds from {first} on", files.len());
    println!("{} faults planted, {} found where they are", planted.into_inner(), hits.into_inner());
    println!("changed blindly: {}", all.report());
    assert!(all.wrong.is_empty(), "{} files:\n{}", all.wrong.len(), all.wrong.join("\n"));
}
