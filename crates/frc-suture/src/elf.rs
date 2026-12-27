//! The headers of a small executable for Linux: one segment with everything, at a fixed address, without a loader.

/// The processors that we write programs for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Processor {
    /// x86-64.
    X64,
    /// AArch64.
    A64,
}

/// The address of the first byte of the file.
pub const BASE: u64 = 0x40_0000;

/// The length of the headers.
pub const HEAD: u64 = 64 + 2 * 56;

/// The headers of a program that starts at the address `entry`, in a file of `len` bytes.
pub fn head(processor: Processor, entry: u64, len: u64) -> Vec<u8> {
    let mut out = Vec::with_capacity(HEAD as usize);
    let machine = match processor {
        Processor::X64 => 62,
        Processor::A64 => 183,
    };
    // 64 bits, little-endian, version 1, for no special system.
    out.extend(b"\x7fELF\x02\x01\x01\0\0\0\0\0\0\0\0\0");
    // An executable with a fixed address, for this processor, version 1.
    out.extend([2, machine, 1, 0].map(u16::to_le_bytes).concat());
    // The program headers follow. There is no table of sections.
    out.extend([entry, 64, 0].map(u64::to_le_bytes).concat());
    // No flags. The sizes of this header and of a program header, how many of those, and nothing about sections.
    out.extend([0, 0, 64, 56, 2, 0, 0, 0].map(u16::to_le_bytes).concat());
    // `PT_LOAD`, to read and execute: the whole file, aligned for the largest page of AArch64.
    segment(&mut out, 1, 5, [0, BASE, BASE, len, len, 1 << 16]);
    // `PT_GNU_STACK`, to read and write: the stack needs no permission to execute.
    segment(&mut out, 0x6474_e551, 6, [0, 0, 0, 0, 0, 16]);
    out
}

fn segment(out: &mut Vec<u8>, kind: u32, flags: u32, rest: [u64; 6]) {
    out.extend([kind, flags].map(u32::to_le_bytes).concat());
    out.extend(rest.map(u64::to_le_bytes).concat());
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_headers_have_the_length_they_promise() {
        let head = head(Processor::A64, BASE + HEAD, 1000);
        assert_eq!(head.len() as u64, HEAD);
        assert_eq!(head[16..24], [2, 0, 183, 0, 1, 0, 0, 0]);
        assert_eq!(head[24..32], (BASE + HEAD).to_le_bytes());
        assert_eq!(head[52..58], [64, 0, 56, 0, 2, 0]);
    }
}
