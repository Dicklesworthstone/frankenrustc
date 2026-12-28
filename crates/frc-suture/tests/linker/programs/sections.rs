//! Finds a section by its name, looks for one that does not exist, and has a note for the loader.

#![feature(linkage)]

use std::hint::black_box;

// Nothing refers to these but the names of the section's ends.
#[used]
#[unsafe(link_section = "numbers")]
static FIRST: u64 = 40;
#[used]
#[unsafe(link_section = "numbers")]
static SECOND: u64 = 2;

unsafe extern "C" {
    static __start_numbers: u64;
    static __stop_numbers: u64;
    #[cfg(not(strong))]
    #[linkage = "extern_weak"]
    static __start_nothing: *const u8;
    #[cfg(strong)]
    static __start_nothing: u8;
}

/// Padded to 8 bytes. The one with the digest of the program is padded to 4.
#[repr(C, align(8))]
struct Note {
    /// The lengths of name and contents, and a type.
    head: [u32; 3],
    name: [u8; 4],
    contents: [u32; 2],
}

#[used]
#[unsafe(link_section = ".note.wide")]
static NOTE: Note = Note { head: [4, 4, 1], name: *b"frc\0", contents: [7, 0] };

fn main() {
    let (from, to) = (black_box(&raw const __start_numbers), black_box(&raw const __stop_numbers));
    // SAFETY: the linker puts all parts of the section between the two, and all are `u64`.
    let numbers = unsafe { std::slice::from_raw_parts(from, to.offset_from_unsigned(from)) };
    println!("{} numbers, {}", numbers.len(), numbers.iter().sum::<u64>());
    #[cfg(not(strong))]
    // SAFETY: a weak name that nobody defines is null.
    println!("nothing: {}", unsafe { __start_nothing }.is_null());
    #[cfg(strong)]
    println!("nothing: {:p}", &raw const __start_nothing);
}
