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
    place(w, start, pieces, |piece| (piece.bytes.len() as u64, piece.align.into()))
}

/// The same for anything that has a size and an alignment, which is a power of two.
pub(crate) fn place<T: Sync>(w: &Worker, start: u64, items: &[T], shape: impl Fn(&T) -> (u64, u64) + Sync) -> Layout {
    struct Group {
        offsets: Vec<u64>,
        size: u64,
        align: u64,
    }
    let groups: Vec<&[T]> = items.chunks(GROUP).collect();
    let groups = par_map(
        w,
        &groups,
        |group| group.len() as u32 * 4,
        |_, group| {
            let (mut size, mut most) = (0_u64, 1);
            let offsets = group
                .iter()
                .map(|item| {
                    let (len, align) = shape(item);
                    most = most.max(align);
                    let offset = size.next_multiple_of(align);
                    size = offset + len;
                    offset
                })
                .collect();
            Group { offsets, size, align: most }
        },
    );
    let mut addresses = Vec::with_capacity(items.len());
    let mut end = start;
    for group in groups {
        let start = end.next_multiple_of(group.align);
        addresses.extend(group.offsets.iter().map(|offset| start + offset));
        end = start + group.size;
    }
    Layout { addresses, end }
}
