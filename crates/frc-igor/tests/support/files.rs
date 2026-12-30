//! Files for the comparisons with rustc's lexer and parser, and sessions of rustc to read them with.
//!
//! `FRC_SOURCES` is either a folder, and then every `.rs` file below it counts, or a list of files, in which a line
//! `# name` starts a crate.

use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

use frc_scalpel::lex::Edition;
use rustc_errors::DiagCtxt;
use rustc_errors::emitter::SilentEmitter;
use rustc_session::parse::ParseSess;
use rustc_span::source_map::{FilePathMapping, SourceMap};

// `ParseSess` wants an `Arc`, also in a compiler with one thread.
#[allow(clippy::arc_with_non_send_sync)]
pub fn session() -> ParseSess {
    let map = Arc::new(SourceMap::new(FilePathMapping::empty()));
    ParseSess::with_dcx(DiagCtxt::new(Box::new(SilentEmitter)), map)
}

/// Whether rustc has nothing against the text so far. Names such as `😀` it reports only when it has expanded the crate
/// (see `early_lint_checks` in `rustc_interface/src/passes.rs`), but the lexer notes them.
pub fn accepts(session: &ParseSess) -> bool {
    session.dcx().has_errors().is_none() && session.bad_unicode_identifiers.borrow().is_empty()
}

pub const EDITIONS: [(Edition, rustc_span::edition::Edition); 4] = [
    (Edition::E2015, rustc_span::edition::Edition::Edition2015),
    (Edition::E2018, rustc_span::edition::Edition::Edition2018),
    (Edition::E2021, rustc_span::edition::Edition::Edition2021),
    (Edition::E2024, rustc_span::edition::Edition::Edition2024),
];

/// Runs `body` as rustc in this edition.
pub fn with_rustc<R>(edition: Edition, body: impl FnOnce() -> R) -> R {
    let (_, theirs) = EDITIONS[edition as usize];
    rustc_span::create_session_globals_then(theirs, &[], None, body)
}

/// The crates of `FRC_SOURCES` with their files. A folder counts as one crate.
pub fn sources() -> Vec<(String, Vec<PathBuf>)> {
    let from = PathBuf::from(std::env::var_os("FRC_SOURCES").expect("FRC_SOURCES names a folder or a list of files"));
    if from.is_dir() {
        let (mut files, mut folders) = (Vec::new(), vec![from.clone()]);
        while let Some(folder) = folders.pop() {
            for entry in std::fs::read_dir(&folder).unwrap() {
                let entry = entry.unwrap();
                let kind = entry.file_type().unwrap();
                if kind.is_dir() {
                    folders.push(entry.path());
                } else if kind.is_file() && entry.path().extension().is_some_and(|extension| extension == "rs") {
                    files.push(entry.path());
                }
            }
        }
        files.sort();
        return vec![(from.display().to_string(), files)];
    }
    let mut crates: Vec<(String, Vec<PathBuf>)> = Vec::new();
    for line in std::fs::read_to_string(&from).unwrap().lines() {
        match line.strip_prefix("# ") {
            Some(name) => crates.push((name.to_owned(), Vec::new())),
            None => crates.last_mut().expect("a line with # comes first").1.push(line.into()),
        }
    }
    crates
}

/// The edition in the nearest manifest, or in the header of one of rustc's own tests.
pub fn edition_of(file: &Path, source: &str) -> Edition {
    let from_text = |text: &str| match text.get(..4) {
        Some("2015") => Some(Edition::E2015),
        Some("2018") => Some(Edition::E2018),
        Some("2021") => Some(Edition::E2021),
        Some("2024") => Some(Edition::E2024),
        _ => None,
    };
    if let Some(edition) =
        source.lines().find_map(|line| line.trim_start().strip_prefix("//@")?.trim_start().strip_prefix("edition"))
    {
        // `//@ edition: 2021`, or a range such as `2015..2021` or `2021..`, of which rustc's tests take the start.
        return from_text(edition.trim_start_matches([':', ' ', '='])).unwrap_or(Edition::E2015);
    }
    for folder in file.ancestors().skip(1) {
        let Ok(manifest) = std::fs::read_to_string(folder.join("Cargo.toml")) else { continue };
        let line = manifest.lines().find(|line| line.trim_start().starts_with("edition"));
        match line {
            // The workspace has it, further out.
            Some(line) if line.contains("workspace") => continue,
            Some(line) => {
                return line.split('"').nth(1).and_then(from_text).unwrap_or(Edition::E2015);
            }
            None if manifest.contains("[package]") => return Edition::E2015,
            None => {}
        }
    }
    Edition::E2015
}

/// Calls `work` for each of them on `FRC_THREADS` threads, 8 if nothing is said.
pub fn for_each<T: Sync>(all: &[T], work: impl Fn(&T) + Sync) {
    let next = AtomicUsize::new(0);
    let threads = std::env::var("FRC_THREADS").ok().and_then(|threads| threads.parse().ok()).unwrap_or(8);
    std::thread::scope(|scope| {
        for _ in 0..threads {
            let run = || {
                while let Some(one) = all.get(next.fetch_add(1, Ordering::Relaxed)) {
                    work(one);
                }
            };
            // rustc's parser recurses, and its own threads have 8 MB.
            std::thread::Builder::new().stack_size(64 << 20).spawn_scoped(scope, run).unwrap();
        }
    });
}
