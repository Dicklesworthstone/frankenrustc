//! Gives results the names under which people look for them: `target/debug/app`.

use std::os::unix::fs::MetadataExt as _;
use std::path::Path;
use std::{fs, io};

/// Makes `to` another name of the file `from`, or a copy of it if that is not possible. At every moment there is a whole file
/// under the name, the old one or the new one. False if it was there already.
pub fn publish(from: &Path, to: &Path) -> io::Result<bool> {
    let new = fs::metadata(from)?;
    let old = fs::symlink_metadata(to);
    if old.as_ref().is_ok_and(|old| (old.dev(), old.ino()) == (new.dev(), new.ino())) {
        return Ok(false);
    }
    let (Some(folder), Some(name)) = (to.parent(), to.file_name()) else {
        return Err(io::ErrorKind::InvalidInput.into());
    };
    fs::create_dir_all(folder)?;
    // Only one build at a time has this folder. What another one left when it was killed is in the way.
    let beside = folder.join(format!(".{}.frc-new", name.display()));
    remove(&beside)?;
    if fs::hard_link(from, &beside).is_err() {
        fs::copy(from, &beside)?;
    }
    // If a new file takes the place of an old one, btrfs writes it to the disk first, and that takes long. This does not.
    if old.is_ok_and(|old| old.is_file()) && frc_unsafe_sys::exchange(&beside, to).is_ok() {
        fs::remove_file(&beside)?;
    } else {
        fs::rename(&beside, to)?;
    }
    Ok(true)
}

/// Removes a file, if there is one.
pub fn remove(file: &Path) -> io::Result<()> {
    match fs::remove_file(file) {
        Err(error) if error.kind() != io::ErrorKind::NotFound => Err(error),
        _ => Ok(()),
    }
}
