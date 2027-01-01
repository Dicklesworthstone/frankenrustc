//! Which files belong to a package. A build script that does not say what it reads may have read any of them.
//!
//! The rules follow `src/sources/path.rs` of Cargo at commit 09f5d233d6a3eca7f7eeae6b6d637bf81bc3c00d (MIT or Apache-2.0).
//! Where we do not know what Cargo would do, a file counts: a script that runs once too often costs time, and one that does
//! not run leaves an old result.

use crate::config::Environment;
use crate::manifest::Package;
use crate::tools::run;
use asupersync::cx::Cx;
use std::ffi::OsStr;
use std::fs;
use std::os::unix::ffi::OsStrExt as _;
use std::path::{Path, PathBuf};

/// These name another repository than the one around the package, or parts of one. Cargo follows some of them.
const ELSEWHERE: [&str; 5] = ["GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE", "GIT_COMMON_DIR", "GIT_PREFIX"];

/// The files of a package, in the order of their names. `target` is the folder for results.
///
/// If git tracks the manifest, these are all files that git does not ignore. Otherwise it is everything whose name does not
/// start with a dot. What `include` and `exclude` in the manifest say is not looked at, so there may be more files than in
/// Cargo's list.
pub async fn files(cx: &Cx, package: &Package, target: &Path, environment: &Environment) -> Vec<PathBuf> {
    let folder = &package.folder;
    // Cargo looks for a repository above the folder as it is named, and git above the folder that it really is.
    let repository = |folder: &Path| folder.ancestors().find(|above| above.join(".git").exists())?.canonicalize().ok();
    let (named, real) = (repository(folder), folder.canonicalize().ok().and_then(|real| repository(&real)));
    let is_elsewhere = ELSEWHERE.iter().any(|name| environment.contains_key(*name));
    let mut environment = environment.clone();
    environment.retain(|name, _| !ELSEWHERE.contains(&name.as_str()));
    let known = if real.is_some() { ask_git(cx, folder, &environment).await } else { None };
    // Whether Cargo goes by the same rule. If that is not sure, everything counts.
    let is_known = !package.has_include && !is_elsewhere && named == real && (real.is_none() || known.is_some());

    let mut found = Vec::new();
    if let Some(known) = known.filter(|known| known.contains(&(true, folder.join("Cargo.toml")))) {
        let known = known.into_iter().filter(|(is_tracked, path)| *is_tracked || !path.starts_with(target));
        add_known(cx, folder, known.collect(), &environment, &mut found).await;
        if is_known {
            return in_order(found);
        }
    }
    let results = folder.join("target");
    let is_left_out = |path: &Path| {
        let name = path.file_name().unwrap_or_default().as_bytes();
        path == results || path == target || if is_known { name.starts_with(b".") } else { name == b".git" }
    };
    add_all(folder, 0, &is_left_out, &mut found);
    in_order(found)
}

fn in_order(mut files: Vec<PathBuf>) -> Vec<PathBuf> {
    files.sort();
    // A file can come from git and from the folder, and git names one with a conflict more than once.
    files.dedup();
    files
}

/// What git does not ignore below a folder, and whether it is tracked. None if git does not answer.
async fn ask_git(cx: &Cx, folder: &Path, environment: &Environment) -> Option<Vec<(bool, PathBuf)>> {
    // A repository can name a program that says what has changed. That is not needed here.
    let arguments =
        ["-c", "core.fsmonitor=false", "ls-files", "-z", "-t", "--cached", "--others", "--exclude-standard"];
    let output = run(cx, Path::new("git"), &arguments, Some(folder), environment).await.ok()?;
    if !output.status.success() {
        return None;
    }
    let results = folder.join("target");
    let is_root = folder.join(".git").exists();
    let mut known = Vec::new();
    for line in output.stdout.split(|byte| *byte == 0).filter(|line| !line.is_empty()) {
        // `H src/lib.rs`, with another letter for what is special, and `?` for what git does not track.
        let [tag, b' ', name @ ..] = line else { return None };
        let (is_tracked, path) = (*tag != b'?', folder.join(OsStr::from_bytes(name)));
        // Cargo makes this file itself. It leaves it out at the top of a repository, and nowhere else.
        let is_made = path.starts_with(&results) || is_root && name == b"Cargo.lock";
        if is_tracked || !is_made {
            known.push((is_tracked, path));
        }
    }
    Some(known)
}

/// Adds what git knows, but no packages inside. Folders in git's answer are other repositories and links.
async fn add_known(
    cx: &Cx,
    folder: &Path,
    known: Vec<(bool, PathBuf)>,
    environment: &Environment,
    found: &mut Vec<PathBuf>,
) {
    let is_manifest = |path: &&PathBuf| path.file_name() == Some(OsStr::new("Cargo.toml")) && path.exists();
    let others = known.iter().map(|(_, path)| path).filter(is_manifest).filter_map(|path| path.parent());
    let others: Vec<PathBuf> = others.filter(|other| *other != folder).map(Path::to_owned).collect();
    for (_, path) in known {
        if others.iter().any(|other| path.starts_with(other)) {
            continue;
        }
        if !path.is_dir() {
            // git still tracks files that somebody has removed.
            if path.symlink_metadata().is_ok() {
                found.push(path);
            }
        } else if !path.join("Cargo.toml").exists() {
            let inside = if path.join(".git").exists() { ask_git(cx, &path, environment).await } else { None };
            match inside {
                Some(inside) => Box::pin(add_known(cx, &path, inside, environment, found)).await,
                None => add_all(&path, 0, &|path| path.file_name() == Some(OsStr::new(".git")), found),
            }
        }
    }
}

/// Adds everything in a folder, also behind links, but no packages. `depth` says how far we are below the first folder.
fn add_all(folder: &Path, depth: usize, is_left_out: &dyn Fn(&Path) -> bool, found: &mut Vec<PathBuf>) {
    for path in fs::read_dir(folder).into_iter().flatten().flatten().map(|entry| entry.path()) {
        if is_left_out(&path) {
            continue;
        }
        if !path.is_dir() {
            found.push(path);
        } else if !path.join("Cargo.toml").exists() && !leads_back(&path, depth + 1) {
            add_all(&path, depth + 1, is_left_out, found);
        }
    }
}

/// Whether this is a link to one of the folders in which it lies itself. Who follows it never comes to an end. `depth` says
/// how many of these folders count.
pub fn leads_back(path: &Path, depth: usize) -> bool {
    if !path.is_symlink() {
        return false;
    }
    let Ok(end) = path.canonicalize() else { return false };
    path.ancestors().skip(1).take(depth).any(|above| above.canonicalize().is_ok_and(|above| above == end))
}
