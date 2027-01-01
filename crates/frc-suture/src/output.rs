//! Files: a new one from its [`Contents`], and a changed one from a clone of the old.
//!
//! These are plain calls of `std::fs`. asupersync's file operations hand the bytes to a thread of a blocking pool, but
//! here the worker that made the bytes writes them, because they are still in its cache.

use crate::sign::{PAGE, digest, page_hashes};
use crate::{Contents, Error, Signature, Trying};
use frc_spark::{Priority, Worker, scope};
use frc_unsafe_map::NewFile;
use std::ffi::OsString;
use std::fs::{self, File, OpenOptions};
use std::os::unix::fs::{FileExt, OpenOptionsExt};
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::sync::atomic::{AtomicU32, Ordering};
use std::time::{Duration, Instant};

/// How much of the file one task makes. A multiple of [`PAGE`].
pub const UNIT: usize = 1 << 20;

/// How the bytes get into the file.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Way {
    /// Each unit is made in a buffer and written with `pwrite`.
    Write,
    /// The file is mapped, and each unit is made in place.
    Map,
}

/// Where the time went.
#[derive(Clone, Copy, Debug, Default)]
pub struct Costs {
    /// Wall time to create the file with its full length.
    pub create: Duration,
    /// Wall time for all units, with their hashes.
    pub units: Duration,
    /// Wall time to make the signature and write it.
    pub sign: Duration,
    /// Wall time to close the file and give it its name.
    pub publish: Duration,
    /// Time of all workers to copy and relocate, to hash, and to write.
    pub work: [Duration; 3],
}

/// What a file says about its own contents. It comes from the hashes of all pages.
#[derive(Clone, Copy, Debug)]
pub enum Seal<'a> {
    /// Nothing.
    None,
    /// macOS: a signature behind the contents.
    Signature(&'a Signature<'a>),
    /// Linux: 20 bytes at this place in the file, which are zeros in the contents. They are a hash of the hashes.
    Identifier(u64),
}

/// Everybody may do everything, except for what the user's file mode mask forbids. This is what other linkers do.
const MODE: u32 = 0o777;

/// Writes an executable and gives it its name when it is complete. A file that had the name before is replaced then, and
/// stays as it is if anything fails.
pub fn write(w: &Worker, path: &Path, image: &impl Contents, seal: Seal<'_>, way: Way) -> Result<Costs, Error> {
    let start = Instant::now();
    let unfinished = Unfinished::beside(path)?;
    let size = image.size();
    let hash = !matches!(seal, Seal::None);
    let len = size + if let Seal::Signature(signature) = seal { signature.size() } else { 0 };
    let mut target = match way {
        Way::Write => {
            let mut options = OpenOptions::new();
            let file = options.write(true).create_new(true).mode(MODE).open(&unfinished.path);
            let file = file.trying_to("create a file")?;
            file.set_len(len).trying_to("set the length of a file")?;
            Target::File(file)
        }
        Way::Map => Target::Map(NewFile::create(&unfinished.path, len, MODE).trying_to("create and map a file")?),
    };
    let created = Instant::now();

    let mut done: Vec<Option<Result<Done, Error>>> = Vec::new();
    done.resize_with(size.div_ceil(UNIT as u64) as usize, || None);
    let buffers = Mutex::new(Vec::new());
    scope(w, Priority::Bulk, |s| {
        let (mut map, file) = match &mut target {
            Target::File(file) => (None, Some(&*file)),
            Target::Map(map) => (Some(map.bytes()), None),
        };
        for (slot, offset) in done.iter_mut().zip((0..).step_by(UNIT)) {
            let len = (size - offset).min(UNIT as u64) as usize;
            let memory = map.take().map(|bytes| {
                let (unit, rest) = bytes.split_at_mut(len);
                map = Some(rest);
                unit
            });
            let buffers = &buffers;
            s.spawn(w, move |w| {
                w.checkpoint();
                *slot = Some(match (memory, file) {
                    (Some(memory), _) => make_unit(image, offset, memory, hash, None),
                    (None, file) => {
                        let mut buffer = buffers.lock().unwrap().pop().unwrap_or_else(|| vec![0; UNIT]);
                        let done = make_unit(image, offset, &mut buffer[..len], hash, file);
                        buffers.lock().unwrap().push(buffer);
                        done
                    }
                });
            });
        }
    });
    let done = done.into_iter().map(|done| done.expect("a scope returns when its tasks are over"));
    let done = done.collect::<Result<Vec<Done>, Error>>()?;
    let made = Instant::now();

    let hashes = done.iter().flat_map(|unit| &unit.hashes);
    let (at, bytes) = match seal {
        Seal::None => (0, Vec::new()),
        Seal::Signature(signature) => {
            assert_eq!(signature.at, size, "a signature covers everything before it");
            (size, signature.bytes(hashes))
        }
        Seal::Identifier(at) => (at, digest(hashes)[..20].to_vec()),
    };
    match &mut target {
        Target::File(file) => file.write_all_at(&bytes, at).trying_to("write a signature")?,
        Target::Map(map) => map.bytes()[at as usize..][..bytes.len()].copy_from_slice(&bytes),
    }
    let signed = Instant::now();
    drop(target);
    unfinished.publish(path)?;

    let mut work = [Duration::ZERO; 3];
    for unit in &done {
        work.iter_mut().zip(unit.work).for_each(|(sum, time)| *sum += time);
    }
    Ok(Costs { create: created - start, units: made - created, sign: signed - made, publish: signed.elapsed(), work })
}

enum Target {
    File(File),
    Map(NewFile),
}

/// What a task tells about its unit.
struct Done {
    hashes: Vec<[u8; 32]>,
    work: [Duration; 3],
}

fn make_unit(
    image: &impl Contents,
    offset: u64,
    out: &mut [u8],
    hash: bool,
    file: Option<&File>,
) -> Result<Done, Error> {
    let start = Instant::now();
    image.fill(offset, out)?;
    let filled = Instant::now();
    let hashes = if hash { page_hashes(out) } else { Vec::new() };
    let hashed = Instant::now();
    if let Some(file) = file {
        file.write_all_at(out, offset).trying_to("write to a file")?;
    }
    Ok(Done { hashes, work: [filled - start, hashed - filled, hashed.elapsed()] })
}

/// New bytes for a place in an executable.
#[derive(Clone, Copy, Debug)]
pub struct Edit<'a> {
    /// The place in the file.
    pub at: u64,
    /// What will be there.
    pub bytes: &'a [u8],
}

/// Changes an executable by way of a clone: running copies keep the old file. `from` and `to` may be the same.
///
/// `signature` is the one that the file was written with. It gets new hashes for the pages that change.
pub fn patch(from: &Path, to: &Path, edits: &[Edit<'_>], signature: Option<&Signature<'_>>) -> Result<(), Error> {
    let unfinished = Unfinished::beside(to)?;
    // On APFS this shares all blocks. On Linux it does so if the file system can.
    fs::copy(from, &unfinished.path).trying_to("clone an executable")?;
    let mut options = OpenOptions::new();
    let file = options.read(true).write(true).open(&unfinished.path).trying_to("open a clone")?;
    for edit in edits {
        file.write_all_at(edit.bytes, edit.at).trying_to("write to a clone")?;
    }
    if let Some(signature) = signature {
        let size = PAGE as u64;
        let last = edits.iter().map(|edit| edit.at + edit.bytes.len() as u64).max();
        assert!(last <= Some(signature.at), "an edit of the signature itself");
        let pages = edits.iter().filter(|edit| !edit.bytes.is_empty());
        let pages = pages.flat_map(|edit| edit.at / size..(edit.at + edit.bytes.len() as u64).div_ceil(size));
        let mut pages: Vec<u64> = pages.collect();
        pages.sort_unstable();
        pages.dedup();
        let mut page = [0; PAGE];
        for start in pages.into_iter().map(|number| number * size) {
            let page = &mut page[..(signature.at - start).min(size) as usize];
            file.read_exact_at(page, start).trying_to("read a clone")?;
            file.write_all_at(page_hashes(page).as_flattened(), signature.hash_of(start))
                .trying_to("write the hash of a page")?;
        }
    }
    drop(file);
    unfinished.publish(to)
}

/// A file with a temporary name in the folder where it will be. It is removed unless it is published.
struct Unfinished {
    path: PathBuf,
}

impl Unfinished {
    fn beside(path: &Path) -> Result<Unfinished, Error> {
        static NEXT: AtomicU32 = AtomicU32::new(0);
        let name = path.file_name().ok_or(std::io::ErrorKind::InvalidInput.into()).trying_to("name the output")?;
        let mut temporary = OsString::from(".");
        temporary.push(name);
        temporary.push(format!(".frc-{}-{}", std::process::id(), NEXT.fetch_add(1, Ordering::Relaxed)));
        Ok(Unfinished { path: path.with_file_name(temporary) })
    }

    /// A file that has the name already keeps it until this one is complete.
    ///
    /// The two change their names if they can. If a new file takes the place of an old one, btrfs writes it to the disk
    /// first, which took longer than all the rest of a link.
    fn publish(self, path: &Path) -> Result<(), Error> {
        let has_old = fs::symlink_metadata(path).is_ok_and(|old| old.is_file());
        if has_old && frc_unsafe_sys::exchange(&self.path, path).is_ok() {
            // Now the old one has the temporary name, and goes with `self`.
            return Ok(());
        }
        fs::rename(&self.path, path).trying_to("give the output its name")?;
        // There is nothing left to remove.
        std::mem::forget(self);
        Ok(())
    }
}

impl Drop for Unfinished {
    fn drop(&mut self) {
        // It may not exist yet. And if it cannot be removed, the first error is the one to report.
        let _ = fs::remove_file(&self.path);
    }
}
