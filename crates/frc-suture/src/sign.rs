//! The signature that macOS demands of every program: a hash of each page, and no name of a signer ("ad hoc").
//!
//! The formats are those of `cs_blobs.h` in Apple's XNU sources. All numbers are big-endian.

use sha2::{Digest, Sha256};

/// The size of the pages that are hashed. The page size of the processor does not matter here.
pub const PAGE: usize = 4096;

/// Ad hoc, and made by a linker, which tells `codesign` that it may replace the signature.
const FLAGS: u32 = 0x2 | 0x2_0000;

/// The headers of the signature as a whole, and of its only part.
const HEADERS: usize = 20 + DIRECTORY;
const DIRECTORY: usize = 88;

/// What a signature says besides the hashes.
#[derive(Clone, Copy, Debug)]
pub struct Signature<'a> {
    /// The name of the program for the system, by custom the name of its file.
    pub identity: &'a str,
    /// Where the signature is in the file. Everything before is hashed. A multiple of 16.
    pub at: u64,
    /// How much of the file is the `__TEXT` segment.
    pub text: u64,
}

impl Signature<'_> {
    /// How many bytes the signature has in the file, a multiple of 16.
    pub fn size(&self) -> u64 {
        (self.exact_size() as u64).next_multiple_of(16)
    }

    fn exact_size(&self) -> usize {
        self.hashes() + self.pages() * 32
    }

    /// Where the hashes start in the signature.
    fn hashes(&self) -> usize {
        HEADERS + self.identity.len() + 1
    }

    fn pages(&self) -> usize {
        self.at.div_ceil(PAGE as u64) as usize
    }

    /// Where the hash of the page that contains this byte is in the file.
    pub(crate) fn hash_of(&self, byte: u64) -> u64 {
        self.at + self.hashes() as u64 + byte / PAGE as u64 * 32
    }

    /// The signature for pages with these hashes.
    pub fn bytes<'h>(&self, hashes: impl IntoIterator<Item = &'h [u8; 32]>) -> Vec<u8> {
        let directory = (self.exact_size() - 20) as u32;
        let words: [&[u32]; 4] = [
            // `CS_SuperBlob`: what it is, its length, how many parts, and the kind and place of the only part.
            &[0xfade_0cc0, directory + 20, 1, 0, 20],
            // `CS_CodeDirectory`: what it is, its length, version, flags, and where hashes and name start.
            &[0xfade_0c02, directory, 0x2_0400, FLAGS, (self.hashes() - 20) as u32, DIRECTORY as u32],
            // No special hashes, and how many pages and bytes are hashed. Beyond 4 GiB, a later field has the length.
            &[0, self.pages() as u32, u32::try_from(self.at).unwrap_or(0)],
            // A hash has 32 bytes, is SHA-256, for no special platform, of pages of 2^12 bytes. Then unused fields.
            &[u32::from_be_bytes([32, 2, 0, PAGE.ilog2() as u8]), 0, 0, 0, 0],
        ];
        let mut out = Vec::with_capacity(self.size() as usize);
        out.extend(words.concat().into_iter().flat_map(u32::to_be_bytes));
        // The length if it needs 64 bits. Then where `__TEXT` starts, its length, and that it has the main program.
        let long = if self.at > u32::MAX.into() { self.at } else { 0 };
        out.extend([long, 0, self.text, 1].into_iter().flat_map(u64::to_be_bytes));
        out.extend(self.identity.as_bytes());
        out.push(0);
        hashes.into_iter().for_each(|hash| out.extend(hash));
        assert_eq!(out.len(), self.exact_size(), "one hash for each page");
        out.resize(self.size() as usize, 0);
        out
    }
}

/// The hash of each page. `bytes` start at the start of a page.
pub fn page_hashes(bytes: &[u8]) -> Vec<[u8; 32]> {
    bytes.chunks(PAGE).map(|page| Sha256::digest(page).into()).collect()
}

/// The hash of many hashes.
pub(crate) fn digest<'h>(hashes: impl Iterator<Item = &'h [u8; 32]>) -> [u8; 32] {
    let mut all = Sha256::new();
    hashes.for_each(|hash| all.update(hash));
    all.finalize().into()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_hash_is_the_published_one() {
        // The example "abc" of FIPS 180-4, and a second page, which is shorter.
        let mut bytes = vec![0; PAGE];
        bytes.extend(b"abc");
        let hashes = page_hashes(&bytes);
        assert_eq!(hashes.len(), 2);
        assert_eq!(hashes[1][..8], [0xba, 0x78, 0x16, 0xbf, 0x8f, 0x01, 0xcf, 0xea]);
    }

    #[test]
    fn the_fields_are_where_the_system_looks() {
        let signature = Signature { identity: "tool", at: 2 * PAGE as u64 + 16, text: 4 * PAGE as u64 };
        let bytes = signature.bytes(&[[1; 32], [2; 32], [3; 32]]);
        let word = |at: usize| u32::from_be_bytes(bytes[at..at + 4].try_into().unwrap()) as usize;
        assert_eq!((word(0), word(8), word(12), word(16)), (0xfade_0cc0, 1, 0, 20));
        let directory = &bytes[word(16)..word(4)];
        assert_eq!(word(24), directory.len());
        let (hashes, identity) = (word(20 + 16), word(20 + 20));
        assert_eq!(directory[identity..identity + 5], *b"tool\0");
        assert_eq!((word(20 + 28), word(20 + 32)), (3, 2 * PAGE + 16));
        assert_eq!(directory[36..40], [32, 2, 0, 12]);
        assert_eq!(directory[hashes..], [[1; 32], [2; 32], [3; 32]].concat());
        assert_eq!(directory[64..88], [[0; 8], (4 * PAGE as u64).to_be_bytes(), 1_u64.to_be_bytes()].concat());
        assert_eq!(signature.hash_of(PAGE as u64 + 5) - signature.at, (20 + hashes + 32) as u64);
        assert_eq!(bytes.len() as u64, signature.size());
        assert_eq!(bytes.len() % 16, 0);
    }
}
