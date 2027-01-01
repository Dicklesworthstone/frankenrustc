//! Words as numbers.

use std::sync::Arc;

use super::{FIXED, Name};

/// Gives each word its number. Clones can have the words in common that there were at [`Words::share`].
#[derive(Clone)]
pub struct Words {
    shared: Arc<List>,
    own: List,
    /// The number of the first word in `own`.
    first: u32,
}

#[derive(Clone, Default)]
struct List {
    /// All words, one behind the other, and where each one ends.
    text: String,
    ends: Vec<u32>,
    /// The hash of a word and its place plus one, where the hash says or behind it. At most half of it is used, and 0 is
    /// free.
    index: Vec<(u32, u32)>,
}

/// Nobody gains anything from words that collide, because it is their own build that gets slower.
fn hash(word: &str) -> u32 {
    const MANY: u64 = 0x9e37_79b9_7f4a_7c15;
    let mix = |sum: u64, part: u64| (sum.rotate_left(23) ^ part).wrapping_mul(MANY);
    let (parts, rest) = word.as_bytes().as_chunks::<8>();
    let sum = parts.iter().fold(word.len() as u64, |sum, part| mix(sum, u64::from_le_bytes(*part)));
    let last = rest.iter().rev().fold(0, |last, &byte| last << 8 | u64::from(byte));
    let sum = mix(sum, last);
    (sum ^ sum >> 32) as u32
}

impl List {
    fn text(&self, at: u32) -> &str {
        let start = at.checked_sub(1).map_or(0, |before| self.ends[before as usize]);
        &self.text[start as usize..self.ends[at as usize] as usize]
    }

    /// The place of a word, or the free place in the index where it belongs.
    fn find(&self, word: &str, hash: u32) -> Result<u32, usize> {
        let Some(mask) = self.index.len().checked_sub(1) else { return Err(0) };
        let mut at = hash as usize & mask;
        loop {
            match self.index[at] {
                (_, 0) => return Err(at),
                (other, place) if other == hash && self.text(place - 1) == word => return Ok(place - 1),
                _ => at = (at + 1) & mask,
            }
        }
    }

    fn add(&mut self, word: &str, hash: u32) -> u32 {
        let mut free = match self.find(word, hash) {
            Ok(known) => return known,
            Err(free) => free,
        };
        if self.index.len() <= 2 * self.ends.len() {
            self.grow();
            free = self.find(word, hash).expect_err("it was not there before");
        }
        self.text.push_str(word);
        self.ends.push(u32::try_from(self.text.len()).expect("less than 4 GiB of different words"));
        self.index[free] = (hash, self.ends.len() as u32);
        self.ends.len() as u32 - 1
    }

    fn grow(&mut self) {
        let size = (self.index.len() * 2).max(256);
        let old = std::mem::replace(&mut self.index, vec![(0, 0); size]);
        for entry in old.into_iter().filter(|entry| entry.1 != 0) {
            let mut at = entry.0 as usize & (size - 1);
            while self.index[at].1 != 0 {
                at = (at + 1) & (size - 1);
            }
            self.index[at] = entry;
        }
    }
}

impl Default for Words {
    fn default() -> Words {
        let mut words = Words { shared: Arc::default(), own: List::default(), first: 0 };
        for text in FIXED {
            words.add(text);
        }
        words
    }
}

impl Words {
    pub fn add(&mut self, text: &str) -> Name {
        let hash = hash(text);
        Name(match self.shared.find(text, hash) {
            Ok(known) => known,
            Err(_) => self.first + self.own.add(text, hash),
        })
    }

    pub fn text(&self, name: Name) -> &str {
        match name.0.checked_sub(self.first) {
            Some(own) => self.own.text(own),
            None => self.shared.text(name.0),
        }
    }

    /// Lets later clones have all words of now in common, so that a clone is cheap. No number changes.
    pub fn share(&mut self) {
        if self.own.ends.is_empty() {
            return;
        }
        let own = std::mem::take(&mut self.own);
        if self.first == 0 {
            self.shared = Arc::new(own);
        } else {
            let all = Arc::make_mut(&mut self.shared);
            for at in 0..own.ends.len() as u32 {
                let word = own.text(at);
                all.add(word, hash(word));
            }
        }
        self.first = self.shared.ends.len() as u32;
    }

    /// Whether there are words that were not there at the last [`Words::share`].
    pub(crate) fn has_own(&self) -> bool {
        !self.own.ends.is_empty()
    }

    /// Whether the word was there at the last [`Words::share`].
    pub(crate) fn is_shared(&self, name: Name) -> bool {
        name.0 < self.first
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_word_keeps_its_number() {
        let mut words = Words::default();
        assert_eq!(words.add("Self"), Name::SELF_TYPE);
        let text = |n: u32| if n.is_multiple_of(3) { format!("{n}") } else { format!("a_longer_word_{n}") };
        let names: Vec<_> = (0..5000).map(|n| words.add(&text(n))).collect();
        assert_eq!(names[4999].0 as usize, FIXED.len() + 4999);
        let check = |words: &mut Words| {
            for (n, &name) in (0..).zip(&names) {
                assert_eq!(words.add(&text(n)), name);
                assert_eq!(words.text(name), text(n));
            }
        };
        check(&mut words.clone());
        words.share();
        assert!(words.is_shared(names[4999]));
        let (mut one, mut other) = (words.clone(), words.clone());
        // Each has its own words behind those.
        let new = [one.add("one"), other.add("other"), one.add("other"), other.add("")];
        assert_eq!(new.map(|name| name.0 - names[4999].0), [1, 1, 2, 2]);
        let texts = [one.text(new[0]), other.text(new[1]), one.text(new[2]), other.text(new[3])];
        assert_eq!(texts, ["one", "other", "other", ""]);
        one.share();
        assert!(one.is_shared(new[2]));
        assert_eq!([one.add("one"), one.add("other"), one.add("third")], [new[0], new[2], Name(new[2].0 + 1)]);
        for words in [&mut words, &mut one, &mut other] {
            check(words);
        }
    }

    #[test]
    fn words_that_differ_only_in_length_differ() {
        let mut words = Words::default();
        let all = ["", "\0", "\0\0", "\0\0\0\0\0\0\0\0", "\0\0\0\0\0\0\0\0\0", "abcdefgh", "abcdefgh\0", "hgfedcba"];
        let names = all.map(|word| words.add(word));
        assert_eq!(names.map(|name| words.text(name).to_owned()), all);
    }
}
