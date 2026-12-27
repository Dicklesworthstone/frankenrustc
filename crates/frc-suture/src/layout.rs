//! Addresses for all pieces.

use crate::image::Piece;
use frc_spark::{Worker, par_map};

/// How many pieces are laid out together. The addresses depend on this number, and not on the number of workers.
const GROUP: usize = 512;

/// Where everything is.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Layout {
    /// The address of each piece, ascending.
    pub addresses: Vec<u64>,
    /// The address after the last piece.
    pub end: u64,
}

/// Places the pieces one after another from `start` on, each at a multiple of its alignment.
///
/// How much space an alignment costs depends on what comes before, so addresses are no plain sum. But a group of pieces
/// that starts at a multiple of its largest alignment has the same shape everywhere. Workers find the shapes, and then
/// one addition for each group places it.
pub fn lay_out(w: &Worker, start: u64, pieces: &[Piece<'_>]) -> Layout {
    struct Group {
        offsets: Vec<u64>,
        size: u64,
        align: u64,
    }
    let groups: Vec<&[Piece<'_>]> = pieces.chunks(GROUP).collect();
    let groups = par_map(
        w,
        &groups,
        |group| group.len() as u32 * 4,
        |_, group| {
            let (mut size, mut align) = (0_u64, 1);
            let offsets = group
                .iter()
                .map(|piece| {
                    align = align.max(piece.align.into());
                    let offset = size.next_multiple_of(piece.align.into());
                    size = offset + piece.bytes.len() as u64;
                    offset
                })
                .collect();
            Group { offsets, size, align }
        },
    );
    let mut addresses = Vec::with_capacity(pieces.len());
    let mut end = start;
    for group in groups {
        let start = end.next_multiple_of(group.align);
        addresses.extend(group.offsets.iter().map(|offset| start + offset));
        end = start + group.size;
    }
    Layout { addresses, end }
}
