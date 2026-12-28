//! What it costs Scalpel to read the files of a crate as far as their items (spike K9).
//!
//! This runs in the process in which rustc has just parsed and expanded the same crate. What that cost is in rustc's own
//! profile (`-Zself-profile`), in the intervals `parse_crate` and `expand_crate`. The number of the process joins the two.
//!
//! The two do not do the same. rustc's interval also holds the expansion of macros and the loading of other crates. So the
//! text says how many files call macros where items stand: what these stand for, Scalpel does not know.

use std::fs::File;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

use frc_scalpel::item::{self, ItemKind, Items};
use frc_scalpel::lex::{self, Edition};
use frc_scalpel::text::{PADDING, Text};
use frc_scalpel::token::Tokens;
use rustc_middle::ty::TyCtxt;
use rustc_span::{FileName, edition};

/// Later rounds find the caches warm. The first one is reported as well.
const ROUNDS: usize = 5;

/// The time of each step for all files of the crate.
#[derive(Clone, Copy)]
struct Round {
    read: Duration,
    lex: Duration,
    items: Duration,
}

impl Round {
    fn sum(self) -> Duration {
        self.read + self.lex + self.items
    }
}

/// One line for the crate, after a line that names the columns.
pub fn text(tcx: TyCtxt<'_>, crate_name: &str, since_root: Duration) -> String {
    let edition = match tcx.sess.edition() {
        edition::Edition::Edition2015 => Edition::E2015,
        edition::Edition::Edition2018 => Edition::E2018,
        edition::Edition::Edition2021 => Edition::E2021,
        _ => Edition::E2024,
    };
    let files = files(tcx);
    let mut rounds = Vec::new();
    let mut found = Vec::new();
    for _ in 0..ROUNDS {
        let (round, files) = round(&files, edition);
        rounds.push(round);
        found = files;
    }
    let first = rounds[0];
    let fastest = rounds.into_iter().min_by_key(|round| round.sum()).expect("there are rounds");
    let mut sums = [0; 7];
    for (text, tokens, items) in &found {
        let input = macro_input(tokens, items);
        let calls = input > 0;
        let of_file = [
            text.len(),
            tokens.list.len(),
            items.list.len(),
            usize::from(items.fault.is_some()),
            usize::from(calls),
            if calls { text.len() } else { 0 },
            input,
        ];
        sums = std::array::from_fn(|column| sums[column] + of_file[column]);
    }
    let [bytes, tokens, items, faults, macro_files, macro_file_bytes, macro_input] = sums;
    let times = [first, fastest].map(|round| {
        let [read, lex, items] = [round.read, round.lex, round.items].map(|time| time.as_nanos());
        format!("{read}\t{lex}\t{items}")
    });
    format!(
        "crate\tprocess\tfiles\tbytes\ttokens\titems\tfaults\tmacro_files\tmacro_file_bytes\tmacro_input_bytes\t\
         first_read\tfirst_lex\tfirst_items\tfastest_read\tfastest_lex\tfastest_items\trustc_root_to_expanded\n\
         {crate_name}\t{}\t{}\t{bytes}\t{tokens}\t{items}\t{faults}\t{macro_files}\t{macro_file_bytes}\t{macro_input}\t\
         {}\t{}\t{}\n",
        std::process::id(),
        found.len(),
        times[0],
        times[1],
        since_root.as_nanos(),
    )
}

/// The source files that rustc has read for this crate. What `include_str!` has read is not Rust as a rule.
fn files(tcx: TyCtxt<'_>) -> Vec<PathBuf> {
    let files = tcx.sess.source_map().files();
    let local = files.iter().filter(|file| file.src.is_some());
    let paths = local.filter_map(|file| match &file.name {
        FileName::Real(name) => name.local_path().map(ToOwned::to_owned),
        _ => None,
    });
    paths.filter(|path| path.extension().is_some_and(|extension| extension == "rs")).collect()
}

/// The bytes of a file, with room behind them for what the lexer wants there.
fn read(path: &Path) -> std::io::Result<Vec<u8>> {
    let mut file = File::open(path)?;
    let mut bytes = Vec::with_capacity(file.metadata()?.len() as usize + PADDING);
    file.read_to_end(&mut bytes)?;
    Ok(bytes)
}

fn round(files: &[PathBuf], edition: Edition) -> (Round, Vec<(Text, Tokens, Items)>) {
    let start = Instant::now();
    let texts: Vec<Text> = files.iter().filter_map(|file| Text::new(read(file).ok()?).ok()).collect();
    let after_read = Instant::now();
    let tokens: Vec<Tokens> = texts.iter().map(|text| lex::lex(text, edition)).collect();
    let after_lex = Instant::now();
    let items: Vec<Items> = texts.iter().zip(&tokens).map(|(text, tokens)| item::items(text, tokens)).collect();
    let after_items = Instant::now();
    let round = Round { read: after_read - start, lex: after_lex - after_read, items: after_items - after_lex };
    (round, texts.into_iter().zip(tokens).zip(items).map(|((text, tokens), items)| (text, tokens, items)).collect())
}

/// How many bytes the calls of macros have that stand where a module has its items.
fn macro_input(tokens: &Tokens, items: &Items) -> usize {
    let mut bytes = 0;
    let mut at = 0;
    while let Some(item) = items.list.get(at) {
        if item.kind == ItemKind::MacroCall {
            bytes += tokens.place(item.end - 1).end - tokens.starts[item.start as usize] as usize;
        }
        // Only modules are looked into. A call in a trait or impl can add members, but no names to a module.
        at = if item.kind == ItemKind::Mod { at + 1 } else { item.next as usize };
    }
    bytes
}
