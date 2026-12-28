//! How fast one core reads files as far as their items. `cargo bench -p frc-scalpel` takes the sources of this repository,
//! and with `FRC_SOURCES` those in another folder, or those in a list with one file per line. Lines with `#` do not count.
//! The numbers depend on the machine and on what else runs there; they support no comparison by themselves.

use std::hint::black_box;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

use frc_scalpel::item::{self, Items};
use frc_scalpel::lex::{self, Edition};
use frc_scalpel::text::{PADDING, Text};
use frc_scalpel::token::Tokens;

const ROUNDS: usize = 41;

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
    let bytes: Vec<Vec<u8>> = files.iter().filter_map(|file| std::fs::read(file).ok()).collect();
    let mut times = [(); 3].map(|()| Vec::new());
    let mut sizes = [0; 3];
    for _ in 0..ROUNDS {
        let copy = |file: &Vec<u8>| {
            let mut copy = Vec::with_capacity(file.len() + PADDING);
            copy.extend_from_slice(file);
            copy
        };
        let copies: Vec<Vec<u8>> = bytes.iter().map(copy).collect();
        let start = Instant::now();
        let texts: Vec<Text> = copies.into_iter().filter_map(|bytes| Text::new(bytes).ok()).collect();
        let after_text = Instant::now();
        let tokens: Vec<Tokens> = texts.iter().map(|text| lex::lex(text, Edition::E2021)).collect();
        let after_tokens = Instant::now();
        let items: Vec<Items> = texts.iter().zip(&tokens).map(|(text, tokens)| item::items(text, tokens)).collect();
        let after_items = Instant::now();
        let round = [after_text - start, after_tokens - after_text, after_items - after_tokens];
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
    for (step, times) in ["text", "tokens", "items"].into_iter().zip(&mut times) {
        times.sort();
        let speed = |time: Duration| bytes as f64 / 1e6 / time.as_secs_f64();
        let (best, median) = (times[0], times[ROUNDS / 2]);
        println!(
            "{step:6} best {:8.3} ms, median {:8.3} ms, {:6.0} MB/s, {:5.2} ns per token",
            best.as_secs_f64() * 1e3,
            median.as_secs_f64() * 1e3,
            speed(best),
            best.as_nanos() as f64 / tokens as f64
        );
    }
}
