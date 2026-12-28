//! What an executable contains, and how any part of it is made without the rest.

use crate::{Error, Layout};

/// A function, or another run of bytes that stays together.
#[derive(Clone, Copy, Debug)]
pub struct Piece<'a> {
    /// The contents, before relocation.
    pub bytes: &'a [u8],
    /// Its address must be a multiple of this, which is a power of two.
    pub align: u32,
    /// What depends on addresses.
    pub relocations: &'a [Relocation],
}

/// A field that depends on where two pieces are.
#[derive(Clone, Copy, Debug)]
pub struct Relocation {
    /// The place of the field in its piece.
    pub at: u32,
    /// What to write there.
    pub kind: RelocationKind,
    /// The number of the piece it refers to.
    pub to: u32,
    /// Is added to the address of that piece.
    pub addend: i32,
}

/// The kinds that the generated code uses so far.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RelocationKind {
    /// x86-64: the distance from the end of a four-byte field, as in `call` and `jmp`.
    X64Relative,
    /// AArch64: the distance in instructions, in the low 26 bits of a `b` or `bl`.
    A64Jump,
}

/// The contents of an executable up to its signature. Address and place in the file differ by [`base`](Self::base).
#[derive(Clone, Copy, Debug)]
pub struct Image<'a> {
    /// The headers, at the start of the file.
    pub head: &'a [u8],
    /// The code, behind the headers.
    pub pieces: &'a [Piece<'a>],
    /// Where the pieces are.
    pub layout: &'a Layout,
    /// What comes after the pieces, and where in the file.
    pub tail: (u64, &'a [u8]),
    /// The address of the first byte of the file.
    pub base: u64,
    /// The byte between pieces.
    pub padding: u8,
    /// How long the file is without its signature.
    pub len: u64,
}

/// The contents of a file, of which any part can be made without the rest.
pub trait Contents: Sync {
    /// How long the file is, without a signature.
    fn size(&self) -> u64;

    /// Fills `out` with what the file contains from `offset` on.
    fn fill(&self, offset: u64, out: &mut [u8]) -> Result<(), Error>;
}

impl Contents for Image<'_> {
    fn size(&self) -> u64 {
        self.len
    }

    fn fill(&self, offset: u64, out: &mut [u8]) -> Result<(), Error> {
        out.fill(self.padding);
        overlay(0, self.head, offset, out);
        overlay(self.tail.0, self.tail.1, offset, out);
        let from = self.base + offset;
        let to = from + out.len() as u64;
        // Pieces do not overlap, so only the last one that starts before `from` can reach in.
        let first = self.layout.addresses.partition_point(|address| *address < from).saturating_sub(1);
        for (piece, &address) in (first..).zip(&self.layout.addresses[first..]) {
            if address >= to {
                break;
            }
            self.copy(piece, address, from, out)?;
        }
        Ok(())
    }
}

impl Image<'_> {
    /// Writes the part of one piece that lies in `out`. The piece starts at `address`, and `out` at the address `from`.
    ///
    /// A piece can be much longer than `out`, such as a file that a program includes. So no more than the part is copied.
    fn copy(&self, piece: usize, address: u64, from: u64, out: &mut [u8]) -> Result<(), Error> {
        let Piece { bytes, relocations, .. } = self.pieces[piece];
        overlay(address, bytes, from, out);
        for relocation in relocations {
            let fail = |why| Error::Relocation { piece, at: relocation.at, why };
            let to = self.layout.addresses.get(relocation.to as usize).ok_or_else(|| fail("no such piece"))?;
            let to = to.wrapping_add_signed(relocation.addend.into());
            let field = bytes.get(relocation.at as usize..).and_then(|rest| rest.first_chunk());
            let mut field = *field.ok_or_else(|| fail("not inside of the piece"))?;
            let at = address + u64::from(relocation.at);
            relocate(relocation.kind, &mut field, at, to).ok_or_else(|| fail("too far"))?;
            // Before `out` the subtraction wraps around, which is no place in `out` either.
            match out.get_mut(at.wrapping_sub(from) as usize..).and_then(|rest| rest.first_chunk_mut()) {
                Some(place) => *place = field,
                // The field lies across the border, or outside.
                None => overlay(at, &field, from, out),
            }
        }
        Ok(())
    }
}

/// Changes the field at address `at` so that it refers to `to`. `None` if the distance does not fit.
fn relocate(kind: RelocationKind, field: &mut [u8; 4], at: u64, to: u64) -> Option<()> {
    let distance = to.wrapping_sub(at) as i64;
    match kind {
        RelocationKind::X64Relative => *field = i32::try_from(distance - 4).ok()?.to_le_bytes(),
        RelocationKind::A64Jump => {
            let instructions = distance / 4;
            if distance % 4 != 0 || !(-(1 << 25)..1 << 25).contains(&instructions) {
                return None;
            }
            let bits = 0x03ff_ffff;
            let instruction = u32::from_le_bytes(*field) & !bits | instructions as u32 & bits;
            *field = instruction.to_le_bytes();
        }
    }
    Some(())
}

/// Copies the part of `bytes`, which start at `at`, that lies in `out`, which starts at `offset`. Both are places in the
/// file, or both are addresses.
pub(crate) fn overlay(at: u64, bytes: &[u8], offset: u64, out: &mut [u8]) {
    let from = at.max(offset);
    let to = (at + bytes.len() as u64).min(offset + out.len() as u64);
    if from < to {
        out[(from - offset) as usize..(to - offset) as usize]
            .copy_from_slice(&bytes[(from - at) as usize..(to - at) as usize]);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn relocations_have_the_bits_of_the_manuals() {
        use RelocationKind::{A64Jump, X64Relative};
        let one = |kind, field: u32, at, to| {
            let mut field = field.to_le_bytes();
            relocate(kind, &mut field, at, to).map(|()| u32::from_le_bytes(field))
        };
        // `jmp` to the next instruction, and to itself: the field starts one byte after the instruction.
        assert_eq!(one(X64Relative, 0, 0x1001, 0x1005), Some(0));
        assert_eq!(one(X64Relative, 0, 0x1001, 0x1000), Some(-5_i32 as u32));
        assert_eq!(one(X64Relative, 0, 0x1000, 0x1000 + (1 << 31) + 3), Some(i32::MAX as u32));
        assert_eq!(one(X64Relative, 0, 0x1000, 0x1000 + (1 << 31) + 4), None);
        // `b .`, `bl .+8`, `b .-4`, and the farthest ones.
        assert_eq!(one(A64Jump, 0x1400_0000, 0x4000, 0x4000), Some(0x1400_0000));
        assert_eq!(one(A64Jump, 0x9400_0000, 0x4000, 0x4008), Some(0x9400_0002));
        assert_eq!(one(A64Jump, 0x1400_0000, 0x4000, 0x3ffc), Some(0x17ff_ffff));
        let start = 1 << 32;
        assert_eq!(one(A64Jump, 0x1400_0000, start, start + (1 << 27) - 4), Some(0x15ff_ffff));
        assert_eq!(one(A64Jump, 0x1400_0000, start, start - (1 << 27)), Some(0x1600_0000));
        assert_eq!(one(A64Jump, 0x1400_0000, start, start + (1 << 27)), None);
        assert_eq!(one(A64Jump, 0x1400_0000, start, start - (1 << 27) - 4), None);
        assert_eq!(one(A64Jump, 0x1400_0000, start, start + 2), None);
    }

    #[test]
    fn every_window_shows_the_same_file() {
        let code: Vec<Vec<u8>> = [7, 0, 40, 1, 16, 90].map(|len| (0..len).map(|n| n + len).collect()).into();
        let to = |at, to| [Relocation { at, kind: RelocationKind::X64Relative, to, addend: 0 }];
        let relocations = [&to(1, 5)[..], &[], &to(36, 0), &[], &to(0, 2), &to(50, 4)];
        let pieces: Vec<_> =
            code.iter().zip(relocations).map(|(bytes, relocations)| Piece { bytes, align: 1, relocations }).collect();
        let layout = Layout { addresses: vec![1010, 1020, 1020, 1060, 1061, 1080], end: 1170 };
        let image = Image {
            head: &[1; 9],
            pieces: &pieces,
            layout: &layout,
            tail: (180, &[2; 5]),
            base: 1000,
            padding: 0xcc,
            len: 190,
        };
        let mut whole = [0; 190];
        image.fill(0, &mut whole).unwrap();
        assert_eq!((whole[8], whole[9], whole[179], whole[184], whole[189]), (1, 0xcc, 0xcc, 2, 0xcc));
        assert_eq!(whole[10..17], [7, 65, 0, 0, 0, 12, 13]);
        for start in 0..190 {
            for end in start..=190 {
                let mut part = vec![0; end - start];
                image.fill(start as u64, &mut part).unwrap();
                assert_eq!(part, whole[start..end], "bytes {start} to {end}");
            }
        }
    }

    #[test]
    fn impossible_relocations_are_errors() {
        let why = |at, to, addend| {
            let relocations = [Relocation { at, kind: RelocationKind::A64Jump, to, addend }];
            let pieces = [Piece { bytes: &[0; 8], align: 4, relocations: &relocations }];
            let layout = Layout { addresses: vec![0], end: 8 };
            let image =
                Image { head: &[], pieces: &pieces, layout: &layout, tail: (8, &[]), base: 0, padding: 0, len: 8 };
            match image.fill(0, &mut [0; 8]) {
                Err(Error::Relocation { piece: 0, why, .. }) => why,
                other => panic!("{other:?}"),
            }
        };
        assert_eq!(why(0, 1, 0), "no such piece");
        assert_eq!(why(5, 0, 0), "not inside of the piece");
        assert_eq!(why(9, 0, 0), "not inside of the piece");
        assert_eq!(why(0, 0, i32::MAX), "too far");
    }
}
