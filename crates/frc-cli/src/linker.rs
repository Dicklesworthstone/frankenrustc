//! frc as the linker: rustc starts the C compiler, and that starts this program under the name `ld`.
//!
//! If a build is killed, a linker that it started in this way goes on for a while. It must not put the program of the old
//! build where the next one has put its own. So each build has a file that its linkers lock as long as they work. The next
//! build waits for them and removes the file. A linker that comes later finds no file, and ends without writing anything.

use crate::publish::remove;
use std::fs::{self, File};
use std::os::unix::fs::{MetadataExt as _, symlink};
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::{env, io, process};

/// The variable with the path of the file of the build.
pub const BUILD: &str = "FRC_LD_BUILD";

/// Links, if the build still goes on.
pub fn main() -> ExitCode {
    // This is open until the process ends, and so long the lock lasts.
    let build = env::var_os(BUILD).map(|file| join(Path::new(&file)));
    if let Some(Err(error)) = build {
        eprintln!("frc-ld: error: the build that wants this is over: {error}");
        return ExitCode::FAILURE;
    }
    frc_suture::linker::main()
}

/// Becomes a part of a build. As long as the file is open, no other build starts.
pub fn join(build: &Path) -> io::Result<File> {
    let file = File::open(build)?;
    file.lock_shared()?;
    // The next build can have removed it while we waited.
    if file.metadata()?.nlink() == 0 { Err(io::ErrorKind::NotFound.into()) } else { Ok(file) }
}

/// Prepares a folder for `-B` with our linker in it, and waits for linkers of an earlier build. Returns the file of the new
/// build. Nobody else may do this at the same time.
pub fn prepare(folder: &Path) -> io::Result<PathBuf> {
    fs::create_dir_all(folder)?;
    be_the_linker(&folder.join("ld"))?;
    for entry in fs::read_dir(folder)? {
        let path = entry?.path();
        if path.extension().is_some_and(|extension| extension == "build") {
            let file = File::open(&path)?;
            file.lock()?;
            remove(&path)?;
        }
    }
    let build = folder.join(format!("{}.build", process::id()));
    File::create_new(&build)?;
    Ok(build)
}

/// Makes this program known to the C compiler as its linker.
pub fn be_the_linker(link: &Path) -> io::Result<()> {
    let own = env::current_exe()?;
    if fs::read_link(link).is_ok_and(|now| now == own) {
        return Ok(());
    }
    let beside = link.with_extension(format!("{}.new", process::id()));
    remove(&beside)?;
    symlink(own, &beside)?;
    fs::rename(&beside, link)
}
