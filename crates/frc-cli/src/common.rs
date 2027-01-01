//! The store: a folder with what all projects of a user have in common. These are the packages that Cargo has downloaded,
//! compiled once for each way in which somebody needs them. Which units that are, [`Commands::is_common`] says.
//!
//! What is complete in there never changes, because others use it at any time. Who needs something else under the same name
//! builds it in the folder of their project, and so does everybody if the store does not work. So the store can make a build
//! faster, but it cannot make it fail.
//!
//! rustc makes the same from the same input, and it says which files and variables it has read. It does not know of those that
//! a macro reads without saying so, and then neither do Cargo and we. What build scripts read nobody knows. So each project
//! runs each of them once, as with Cargo, and uses the common result only if its own run has made the same.
//!
//! Each combination of tools and settings has a folder of its own. In it everything has the same place as in a project.
//!
//! [`Commands::is_common`]: frc_cargo::command::Commands::is_common

use crate::job::{Event, Job, Shared};
use crate::linker::be_the_linker;
use crate::make_target;
use crate::record::{Record, stamp, stamps};
use crate::tools::{Tools, in_path};
use asupersync::channel::mpsc::UnboundedSender;
use asupersync::cx::Cx;
use asupersync::time::sleep_cx;
use frc_cargo::Build;
use frc_cargo::config::Environment;
use frc_cargo::facts::digest;
use frc_cargo::manifest::Package;
use std::collections::BTreeSet;
use std::fs::{File, Permissions, TryLockError};
use std::os::unix::fs::{MetadataExt as _, PermissionsExt as _};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant, SystemTime};
use std::{env, fs, io, process};

/// How many bytes may be in there if the user says nothing (plan section 8.5).
const LIMIT: u64 = 20_000_000_000;
/// What was used so lately is not removed, and its time is not written down again.
const LATELY: Duration = Duration::from_secs(3 * 60 * 60);
const HOUR: Duration = Duration::from_secs(60 * 60);
/// How long programs that a killed build has left may still work.
const PATIENCE: Duration = Duration::from_secs(10);
/// How long the name of a folder for some tools and settings is.
const SECTION: usize = 16;

pub struct Common {
    /// The folder for our tools and settings.
    pub folder: PathBuf,
    /// That with the folders for all others.
    all: PathBuf,
    limit: u64,
    /// How many bytes this build has put there.
    added: AtomicU64,
}

impl Common {
    /// Makes the folder ready. None if the user does not want it, or if nothing in this build is for all.
    pub fn open(build: &Build, tools: &Tools, environment: &Environment) -> Result<Option<Common>, String> {
        let units = 0..u32::try_from(build.graph.units.len()).unwrap_or(u32::MAX);
        // Elsewhere a program that was started does not get our locks, so one of a killed build could do harm.
        if !cfg!(target_os = "linux") || !units.into_iter().any(|n| build.package(n).is_downloaded) {
            return Ok(None);
        }
        let set = |name: &str| environment.get(name).filter(|value| !value.is_empty()).map(String::as_str);
        let all = match (set("FRC_STORE"), set("XDG_CACHE_HOME"), set("HOME")) {
            (Some("off"), ..) => return Ok(None),
            (Some(folder), ..) => PathBuf::from(folder),
            (_, Some(folder), _) if Path::new(folder).is_absolute() => Path::new(folder).join("frc"),
            (.., Some(home)) => Path::new(home).join(".cache/frc"),
            _ => return Err("neither `FRC_STORE` nor `HOME` names a folder".into()),
        };
        let limit = match set("FRC_STORE_LIMIT") {
            Some(limit) => {
                let limit = limit.parse::<u64>().ok().and_then(|limit| limit.checked_mul(1_000_000_000));
                limit.ok_or("`FRC_STORE_LIMIT` has to be a number of gigabytes")?
            }
            None => LIMIT,
        };
        let make = || {
            if !all.is_dir() {
                make_target(&all)?;
                fs::set_permissions(&all, Permissions::from_mode(0o700))?;
            }
            // Names of folders are in the results, and Cargo's rules compare them.
            let all = all.canonicalize()?;
            let folder = all.join(&section(build, tools, environment)?[..SECTION]);
            for name in ["units", "trial", "records", "locks", "linker"] {
                fs::create_dir_all(folder.join(name))?;
            }
            be_the_linker(&folder.join("linker/ld"))?;
            Ok(Common { folder, all, limit, added: AtomicU64::new(0) })
        };
        make().map(Some).map_err(|error: io::Error| format!("{}: {error}", all.display()))
    }

    /// The folder in which a build script runs to see what it makes here. Its name is as long as that of the folder for the
    /// results, because with another length a C compiler makes another file.
    pub fn trial(&self, name: &str) -> PathBuf {
        self.folder.join("trial").join(name)
    }

    /// Notes that something new is there.
    pub fn add(&self, record: &Record) {
        let bytes = record.results.iter().map(|(_, (length, _))| length).sum();
        self.added.fetch_add(bytes, Ordering::Relaxed);
    }

    /// Removes what nobody has used for the longest time, if there is more than the user allows. It looks only after a build
    /// that added something, and only if all builds since the last look have added a tenth of the limit.
    pub fn clean(&self, cx: &Cx) -> io::Result<()> {
        let mut added = self.added.load(Ordering::Relaxed);
        if added == 0 {
            return Ok(());
        }
        let lock = open(&self.all.join("lock"))?;
        match lock.try_lock() {
            Ok(()) => {}
            // Then somebody else looks. A build that is not counted makes the next look a little later.
            Err(TryLockError::WouldBlock) => return Ok(()),
            Err(TryLockError::Error(error)) => return Err(error),
        }
        let file = self.all.join("added");
        added += fs::read_to_string(&file).ok().and_then(|text| text.parse::<u64>().ok()).unwrap_or_default();
        if added > self.limit / 10 {
            self.remove_oldest(cx)?;
            added = 0;
        }
        fs::write(&file, added.to_string())
    }

    fn remove_oldest(&self, cx: &Cx) -> io::Result<()> {
        let mut entries = Vec::new();
        for section in folders(&self.all)?.into_iter().filter(|folder| is_section(folder)) {
            for unit in folders(&section.join("units"))? {
                let name = unit.file_name().unwrap_or_default().to_owned();
                let used = used(&record(&section, &name.to_string_lossy())).or_else(|| used(&unit));
                entries.push((used.unwrap_or(SystemTime::UNIX_EPOCH), bytes(&unit), section.clone(), name));
            }
        }
        let mut all: u64 = entries.iter().map(|(_, bytes, ..)| bytes).sum();
        entries.sort();
        for (used, bytes, section, name) in entries {
            if all <= self.limit || is_within(used, LATELY) || cx.checkpoint().is_err() {
                break;
            }
            if remove(&section, &name.to_string_lossy(), used)? {
                all -= bytes;
            }
        }
        Ok(())
    }
}

/// Everything that decides about results and is not in the name of a unit.
fn section(build: &Build, tools: &Tools, environment: &Environment) -> io::Result<String> {
    let own = env::current_exe()?;
    let igor = tools.igor.as_ref().ok().map(|igor| (&igor.path, &igor.identity));
    // It links programs of frc too.
    let compiler = in_path("cc", environment);
    let compiler = compiler.as_ref().map(|compiler| (compiler, stamp(compiler)));
    let linkers: BTreeSet<_> = build.platforms.iter().filter_map(|platform| platform.linker.as_ref()).collect();
    let names = ["CARGO_HOME", "HOME", "RUSTC_BOOTSTRAP", "LIBRARY_PATH", "LD_RUN_PATH", "COMPILER_PATH"];
    let variables = names.map(|name| environment.get(name));
    // Several machines can have the same home.
    let machine = fs::read_to_string("/etc/machine-id").unwrap_or_default();
    let all = (own.clone(), stamp(&own), igor, &tools.rustc, &tools.version, compiler, linkers, variables, machine);
    Ok(digest(format!("1 {all:?} {:?}", build.variables).as_bytes()))
}

/// Whether a folder is one of ours. The user may have named one with other things in it, and nobody may remove those.
fn is_section(folder: &Path) -> bool {
    let name = folder.file_name().unwrap_or_default().as_encoded_bytes();
    name.len() == SECTION && name.iter().all(u8::is_ascii_hexdigit) && folder.join("units").is_dir()
}

fn record(folder: &Path, name: &str) -> PathBuf {
    folder.join("records").join(format!("{name}.json"))
}

fn open(lock: &Path) -> io::Result<File> {
    File::options().create(true).truncate(false).read(true).write(true).open(lock)
}

/// When something was used for the last time. None if it is not there.
fn used(file: &Path) -> Option<SystemTime> {
    fs::metadata(file).ok()?.modified().ok()
}

/// Whether a time is not longer ago than that. One in the future is.
fn is_within(time: SystemTime, span: Duration) -> bool {
    time.elapsed().is_ok_and(|elapsed| elapsed < span)
}

fn folders(folder: &Path) -> io::Result<Vec<PathBuf>> {
    let inside = fs::read_dir(folder)?.collect::<io::Result<Vec<_>>>()?;
    Ok(inside.iter().map(|entry| entry.path()).filter(|path| path.is_dir()).collect())
}

/// The bytes of all files in a folder. What lies behind links is not counted.
fn bytes(folder: &Path) -> u64 {
    let inside = fs::read_dir(folder).into_iter().flatten().flatten();
    let bytes_of = |entry: fs::DirEntry| match entry.metadata() {
        Ok(data) if data.is_dir() => bytes(&entry.path()),
        Ok(data) => data.len(),
        Err(_) => 0,
    };
    inside.map(bytes_of).sum()
}

/// Removes a unit, unless somebody builds it or has used it again. The record goes first, so nobody takes half of a unit.
fn remove(section: &Path, name: &str, last: SystemTime) -> io::Result<bool> {
    let (path, record) = (section.join("locks").join(name), record(section, name));
    let lock = open(&path)?;
    if lock.try_lock().is_err() || used(&record).is_some_and(|used| used != last) {
        return Ok(false);
    }
    crate::publish::remove(&record)?;
    for folder in ["units", "trial"] {
        empty(&section.join(folder).join(name))?;
    }
    crate::publish::remove(&path)?;
    Ok(true)
}

/// Removes a folder of a unit with everything in it, if it is there.
pub fn empty(folder: &Path) -> io::Result<()> {
    match fs::remove_dir_all(folder) {
        Err(error) if error.kind() != io::ErrorKind::NotFound => Err(error),
        _ => Ok(()),
    }
}

/// The right to change a unit in the store.
///
/// Programs that we start have it too. If we are killed it lasts until all of them are gone, also those that a build script
/// or a C compiler has started.
pub struct Lock {
    file: File,
    /// Whether a program may still work.
    is_busy: bool,
}

impl Lock {
    /// Waits for a program. If it is stopped, or nobody knows how it ended, those that it has started keep the lock.
    pub async fn during<T>(&mut self, program: impl Future<Output = Result<T, String>>) -> Result<T, String> {
        self.is_busy = true;
        let result = program.await;
        self.is_busy = result.is_err();
        result
    }
}

impl Drop for Lock {
    fn drop(&mut self) {
        if !self.is_busy {
            // Otherwise it would last until every program is gone that we have started in the meantime.
            drop(self.file.unlock());
        }
    }
}

/// Waits until nobody else builds a unit or removes it.
pub async fn lock(cx: &Cx, job: &Job, sender: &UnboundedSender<Event>) -> Result<Lock, String> {
    let path = job.home.join("locks").join(&job.name);
    let failed = |error: io::Error| format!("{}: {error}", path.display());
    let start = Instant::now();
    let mut pause = Duration::from_millis(5);
    loop {
        let file = open(&path).map_err(failed)?;
        match file.try_lock() {
            Ok(()) => {
                // Somebody can have removed it with the whole unit.
                if file.metadata().map_err(failed)?.nlink() > 0 {
                    frc_unsafe_sys::leave_open(&file).map_err(failed)?;
                    fs::write(&path, process::id().to_string()).map_err(failed)?;
                    return Ok(Lock { file, is_busy: false });
                }
                continue;
            }
            Err(TryLockError::WouldBlock) => {}
            Err(TryLockError::Error(error)) => return Err(failed(error)),
        }
        let owner = fs::read_to_string(&path).unwrap_or_default();
        let is_gone = !owner.is_empty() && !Path::new("/proc").join(owner).exists();
        if is_gone && start.elapsed() > PATIENCE {
            return Err("programs of a build that was killed still work on it".into());
        }
        if start.elapsed() > Duration::from_secs(1) {
            drop(sender.send(Event::Waiting(job.n)));
        }
        sleep_cx(cx, pause).await.map_err(|error| format!("the build was interrupted: {error}"))?;
        pause = (pause * 2).min(Duration::from_millis(100));
    }
}

/// What the store has for a job.
pub enum Found {
    Ready(Box<Record>),
    /// Nothing. As long as we have this, nobody else builds it.
    Free(Lock),
}

/// Looks for the results of rustc in the store. An error if something else has their place.
pub async fn find(
    cx: &Cx,
    shared: &Shared,
    job: &Job,
    inputs: &str,
    sender: &UnboundedSender<Event>,
) -> Result<Found, String> {
    let (file, package) = (job.record(), shared.build.package(job.n));
    let mut own = None;
    loop {
        match Record::read(&file).filter(Record::is_complete) {
            Some(record) if !shared.holds(job, &record, inputs) => {
                return Err("the store has it with other files or variables".into());
            }
            // Somebody looks for a defect in a package and changes it where Cargo has put it. Cargo sees that when nothing
            // is there yet in the project, and so do we.
            Some(record) if job.known.as_ref() != Some(&record.id) && record.package != Some(look_at(package)) => {
                return Err("the store has it from other source files".into());
            }
            Some(record) if own.is_some() || used(&file).is_some_and(|used| is_within(used, HOUR)) => {
                if own.is_some() {
                    touch(&file)?;
                }
                return Ok(Found::Ready(Box::new(record)));
            }
            None if let Some(lock) = own.take() => return Ok(Found::Free(lock)),
            // Somebody may remove it just now, or build it.
            _ => own = Some(lock(cx, job, sender).await?),
        }
    }
}

/// How the files of a package look. What git keeps beside them does not count.
pub fn look_at(package: &Package) -> String {
    let mut files = stamps(&package.folder, usize::MAX);
    files.retain(|(path, _)| !path.components().any(|part| part.as_os_str() == ".git"));
    digest(format!("{files:?}").as_bytes())
}

/// Whether something was used so lately that nobody removes it during this build.
pub fn is_safe(record: &Path) -> bool {
    used(record).is_some_and(|used| is_within(used, HOUR))
}

/// Notes that a unit is used now. Nobody else may remove it at the same time.
pub fn touch(record: &Path) -> Result<(), String> {
    let touch = File::open(record).and_then(|file| file.set_modified(SystemTime::now()));
    touch.map_err(|error| format!("{}: {error}", record.display()))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn what_is_old_and_too_much_goes() {
        let all = env::temp_dir().join(format!("frc-common-{}", process::id()));
        let section = all.join("0123456789abcdef");
        // This is not ours, although it looks a little like it.
        let other = all.join("photos/units/old");
        fs::create_dir_all(&other).unwrap();
        File::open(&other).unwrap().set_modified(SystemTime::UNIX_EPOCH).unwrap();
        let hours = |hours: u32| SystemTime::now() - hours * HOUR;
        // The names say when they were used. Nobody has built `broken` to the end.
        for (name, time) in [("5", hours(5)), ("9", hours(9)), ("7", hours(7)), ("1", hours(1)), ("busy", hours(99))] {
            fs::create_dir_all(section.join("units").join(name).join("more")).unwrap();
            fs::write(section.join("units").join(name).join("more/file"), [0; 1000]).unwrap();
            fs::create_dir_all(section.join("records")).unwrap();
            fs::create_dir_all(section.join("locks")).unwrap();
            fs::write(record(&section, name), "").unwrap();
            File::open(record(&section, name)).unwrap().set_modified(time).unwrap();
        }
        let broken = section.join("units/broken");
        fs::create_dir_all(&broken).unwrap();
        fs::write(broken.join("file"), [0; 1000]).unwrap();
        File::open(&broken).unwrap().set_modified(hours(8)).unwrap();
        let busy = open(&section.join("locks/busy")).unwrap();
        busy.lock().unwrap();

        let runtime = asupersync::runtime::RuntimeBuilder::new().worker_threads(1).build().unwrap();
        let cx = runtime.handle().request_cx_with_budget(asupersync::types::Budget::INFINITE);
        let clean = |limit, added| {
            let common = Common { folder: section.clone(), all: all.clone(), limit, added: AtomicU64::new(added) };
            common.clean(&cx).unwrap();
            let mut names = folders(&section.join("units")).unwrap();
            names.sort();
            names.iter().map(|unit| unit.file_name().unwrap().to_str().unwrap().to_owned()).collect::<Vec<_>>()
        };
        // There are 6,000 bytes.
        assert_eq!(clean(3_500, 0).len(), 6, "nothing is new");
        assert_eq!(clean(3_500, 200).len(), 6, "not enough is new");
        assert_eq!(clean(3_500, 200), ["1", "5", "busy"]);
        assert!(!record(&section, "9").exists() && !section.join("locks/9").exists());
        // What was used lately stays, however much it is.
        assert_eq!(clean(0, 1), ["1", "busy"]);
        drop(busy);
        assert_eq!(clean(1_500, 1_000), ["1"]);
        assert!(other.exists());
        fs::remove_dir_all(&all).unwrap();
    }
}
