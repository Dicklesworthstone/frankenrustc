//! How fast one core reads files as far as their items. `cargo bench -p frc-scalpel` takes the sources of this repository,
//! and with `FRC_SOURCES` those in another folder, or those in a list with one file per line. Lines with `#` do not count.
//! The first round is what a process pays that reads all files once, if the system has them in memory. The numbers depend on
//! the machine and on what else runs there; they support no comparison by themselves.

use std::fs::File;
use std::hint::black_box;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

use frc_scalpel::item::{self, Items};
use frc_scalpel::lex::{self, Edition};
use frc_scalpel::text::{PADDING, Text};
use frc_scalpel::token::Tokens;

const ROUNDS: usize = 41;
const STEPS: [&str; 5] = ["read", "text", "tokens", "items", "all"];

fn sources_in(folder: &Path, out: &mut Vec<PathBuf>) {
    for entry in std::fs::read_dir(folder).unwrap() {
        let path = entry.unwrap().path();
        if path.is_dir() && !path.is_symlink() {
            sources_in(&path, out);
        } else if path.extension().is_some_and(|extension| extension == "rs") {
            out.push(path);
        }
    }
}

/// The bytes of a file, with room behind them for what the lexer wants there.
fn read(path: &Path) -> std::io::Result<Vec<u8>> {
    let mut file = File::open(path)?;
    let mut bytes = Vec::with_capacity(file.metadata()?.len() as usize + PADDING);
    file.read_to_end(&mut bytes)?;
    Ok(bytes)
}

fn main() {
    let ours = concat!(env!("CARGO_MANIFEST_DIR"), "/..");
    let from = std::env::var_os("FRC_SOURCES").map_or(PathBuf::from(ours), PathBuf::from);
    let mut files = Vec::new();
    if from.is_dir() {
        sources_in(&from, &mut files);
    } else {
        let list = std::fs::read_to_string(&from).unwrap();
        files.extend(list.lines().filter(|line| !line.starts_with('#')).map(PathBuf::from));
    }
    files.sort();
    // Whatever the system does not have in memory yet, it gets now.
    files.retain(|file| std::fs::read(file).is_ok());
    let mut times = STEPS.map(|_| Vec::new());
    let mut sizes = [0; 3];
    for _ in 0..ROUNDS {
        let start = Instant::now();
        let bytes: Vec<Vec<u8>> = files.iter().filter_map(|file| read(file).ok()).collect();
        let after_read = Instant::now();
        let texts: Vec<Text> = bytes.into_iter().filter_map(|bytes| Text::new(bytes).ok()).collect();
        let after_text = Instant::now();
        let tokens: Vec<Tokens> = texts.iter().map(|text| lex::lex(text, Edition::E2021)).collect();
        let after_tokens = Instant::now();
        let items: Vec<Items> = texts.iter().zip(&tokens).map(|(text, tokens)| item::items(text, tokens)).collect();
        let after_items = Instant::now();
        let round = [
            after_read - start,
            after_text - after_read,
            after_tokens - after_text,
            after_items - after_tokens,
            after_items - start,
        ];
        times.iter_mut().zip(round).for_each(|(times, time)| times.push(time));
        sizes = [
            texts.iter().map(Text::len).sum(),
            tokens.iter().map(|tokens| tokens.list.len()).sum(),
            items.iter().map(|items| items.list.len()).sum(),
        ];
        black_box(&items);
    }
    let [bytes, tokens, items] = sizes;
    println!("{} files, {bytes} bytes, {tokens} tokens, {items} items", files.len());
    for (step, times) in STEPS.into_iter().zip(&mut times) {
        let first = times[0];
        times.sort();
        let speed = |time: Duration| bytes as f64 / 1e6 / time.as_secs_f64();
        let (best, median) = (times[0], times[ROUNDS / 2]);
        println!(
            "{step:6} first {:8.3} ms, median {:8.3} ms, best {:8.3} ms = {:6.0} MB/s, {:5.2} ns per token",
            first.as_secs_f64() * 1e3,
            median.as_secs_f64() * 1e3,
            best.as_secs_f64() * 1e3,
            speed(best),
            best.as_nanos() as f64 / tokens as f64
        );
    }
}
