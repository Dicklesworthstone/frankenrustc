//! The sections of a program: their names, their order, and where they are in memory and in the file.

use crate::object::section_type;
use crate::parts::{flags, section_in};

/// The smallest page of the processor.
const PAGE: u64 = 0x1000;

/// Which part of memory something is in. The parts follow each other in this order.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Segment {
    Read,
    Execute,
    /// The loader writes to it, and nobody after that.
    WriteOnce,
    Write,
    /// It is not loaded.
    None,
}

/// A section of the program.
#[derive(Clone, Debug)]
pub(crate) struct Output<'a> {
    pub name: &'a [u8],
    pub kind: u32,
    pub flags: u64,
    pub align: u64,
    pub entry: u64,
    pub size: u64,
    pub address: u64,
    pub offset: u64,
    /// The sections of the files, or nothing if the linker makes the contents.
    pub chunks: Vec<(u32, u32)>,
    /// Where they start in here.
    pub places: Vec<u64>,
}

impl<'a> Output<'a> {
    pub fn new(name: &'a [u8], kind: u32, flags: u64, align: u64, entry: u64, size: u64) -> Self {
        Output { name, kind, flags, align, entry, size, address: 0, offset: 0, chunks: vec![], places: vec![] }
    }

    /// Makes room for a section that goes in here too.
    pub fn join(&mut self, kind: u32, flags: u64, align: u64, entry: u64) {
        if self.kind != kind {
            // Only if all are empty in the file, the whole is.
            self.kind = section_type::BITS;
        }
        self.flags |= flags;
        self.align = self.align.max(align);
        if self.entry != entry {
            self.entry = 0;
        }
    }

    pub fn segment(&self) -> Segment {
        self.rank().0
    }

    /// The order of the sections in the file.
    pub fn rank(&self) -> (Segment, u32) {
        let Output { name, kind, flags, align, .. } = self;
        let place = |names: &[&[u8]]| names.iter().position(|one| one == name).map(|n| n as u32);
        if flags & flags::ALLOC == 0 {
            return (Segment::None, 0);
        }
        if flags & flags::EXECUTE != 0 {
            return (Segment::Execute, place(&[b".init", b".fini", b".plt"]).map_or(0, |n| n + 1));
        }
        if flags & flags::WRITE == 0 {
            let first = place(&[
                b".interp",
                b".dynsym",
                b".gnu.version",
                b".gnu.version_r",
                b".gnu.hash",
                b".dynstr",
                b".rela.dyn",
            ]);
            let last = place(&[b".eh_frame_hdr", b".eh_frame"]);
            // The notes come second, so that those with the same padding are together.
            let middle = if *kind != section_type::NOTE { 20 } else { 1 + u32::from(*align > 4) };
            let first = first.map(|n| if n == 0 { 0 } else { n + 2 });
            return (Segment::Read, first.or(last.map(|n| n + 21)).unwrap_or(middle));
        }
        // Thread-local variables first: what they start with, and then the zeros.
        let is_empty = self.is_empty_in_file();
        if flags & flags::THREAD_LOCAL != 0 {
            return (Segment::WriteOnce, u32::from(is_empty));
        }
        let once = place(&[
            b".preinit_array",
            b".init_array",
            b".fini_array",
            b".data.rel.ro",
            b".dynamic",
            b".got",
            b".bss.rel.ro",
        ]);
        match once {
            Some(n) => (Segment::WriteOnce, n + 2),
            None => (Segment::Write, u32::from(is_empty)),
        }
    }

    /// Whether it takes space in memory but not in the file.
    pub fn is_empty_in_file(&self) -> bool {
        self.kind == section_type::NO_BITS
    }

    fn is_thread_local(&self) -> bool {
        self.flags & flags::THREAD_LOCAL != 0
    }

    /// Whether it has notes for the loader that are padded to 8 bytes (`is_wide`) or to 4. The loader expects the same
    /// padding everywhere in a segment.
    fn has_notes(&self, is_wide: bool) -> bool {
        self.kind == section_type::NOTE && self.segment() != Segment::None && (self.align > 4) == is_wide
    }

    pub fn end(&self) -> u64 {
        self.address + self.size
    }
}

pub(crate) fn find<'o, 'a>(outputs: &'o [Output<'a>], name: &[u8]) -> Option<&'o Output<'a>> {
    outputs.iter().find(|output| output.name == name)
}

/// The section of the program that a section of a file goes into: `.text.main` into `.text`.
pub(crate) fn output_name(name: &[u8]) -> &[u8] {
    const JOINED: [&[u8]; 12] = [
        b".text",
        b".rodata",
        b".data.rel.ro",
        b".data",
        b".bss.rel.ro",
        b".bss",
        b".tdata",
        b".tbss",
        b".init_array",
        b".fini_array",
        b".preinit_array",
        b".gcc_except_table",
    ];
    let is_part = |of: &&&[u8]| name.strip_prefix(**of).is_some_and(|rest| rest.is_empty() || rest[0] == b'.');
    JOINED.iter().find(is_part).copied().unwrap_or(name)
}

/// Gives all sections, which are in their order, their addresses and places in the file. The first `head` bytes are for
/// the headers. Returns where the file goes on.
pub(crate) fn place_outputs(outputs: &mut [Output<'_>], head: u64) -> u64 {
    let (mut address, mut offset) = (head, head);
    let mut segment = Segment::Read;
    // The block of a thread starts at a multiple of what any part of it needs.
    let align = outputs.iter().filter(|output| output.is_thread_local()).map(|output| output.align).max();
    if let (Some(first), Some(align)) = (outputs.iter_mut().find(|output| output.is_thread_local()), align) {
        first.align = align;
    }
    for output in outputs.iter_mut() {
        if output.segment() == Segment::None {
            offset = offset.next_multiple_of(output.align);
            output.offset = offset;
            offset += output.size;
            continue;
        }
        if output.segment() != segment {
            segment = output.segment();
            // A new page of memory, with the same place in the page as in the file. So the file has no gap.
            address = address.next_multiple_of(PAGE) + offset % PAGE;
        }
        let next = address.next_multiple_of(output.align);
        offset += next - address;
        address = next;
        (output.address, output.offset) = (address, offset);
        if output.is_empty_in_file() {
            // The zeros of thread-local variables are in the blocks of the threads, and nowhere else.
            address += if output.is_thread_local() { 0 } else { output.size };
        } else {
            address += output.size;
            offset += output.size;
        }
    }
    offset
}

/// Where the block of thread-local variables starts, and where it ends for the thread pointer.
pub(crate) fn threads(outputs: &[Output<'_>]) -> (u64, u64) {
    let all = || outputs.iter().filter(|output| output.is_thread_local());
    let align = all().map(|output| output.align).max().unwrap_or(1);
    let start = all().map(|output| output.address).min().unwrap_or(0);
    let end = all().map(Output::end).max().unwrap_or(0);
    (start, start + (end - start).next_multiple_of(align))
}

/// The program headers: type, flags, and the sections from the first to the last.
fn segments(outputs: &[Output<'_>], head: u64) -> Vec<[u64; 8]> {
    let part = |kind: u64, access: u64, align: u64, of: &dyn Fn(&&Output<'_>) -> bool| {
        let mut parts = outputs.iter().filter(|output| output.segment() != Segment::None).filter(of).peekable();
        let first = parts.peek()?;
        let (offset, address) = (first.offset, first.address);
        let (mut in_file, mut in_memory, mut most) = (0, 0, align);
        for output in parts {
            if !output.is_empty_in_file() {
                in_file = output.offset + output.size - offset;
            }
            if !(output.is_empty_in_file() && output.is_thread_local()) || kind == 7 {
                in_memory = output.end() - address;
            }
            most = most.max(output.align);
        }
        let align = if kind == 1 { PAGE } else { most };
        Some([kind, access, offset, address, address, in_file, in_memory, align])
    };
    let named = |name: &'static [u8]| move |output: &&Output<'_>| output.name == name;
    let headers = 56 * segment_count(outputs);
    let mut all = vec![[6, 4, 64, 64, 64, headers, headers, 8]];
    all.extend(part(3, 4, 1, &named(b".interp")));
    for (segment, access) in [(Segment::Read, 4), (Segment::Execute, 5), (Segment::WriteOnce, 6), (Segment::Write, 6)] {
        let Some(mut load) = part(1, access, PAGE, &|output| output.segment() == segment) else { continue };
        if segment == Segment::Read {
            // It starts with the headers of the file.
            let before = load[2];
            debug_assert!(before >= head);
            load = [1, access, 0, 0, 0, load[5] + before, load[6] + before, PAGE];
        }
        if segment == Segment::WriteOnce {
            // The loader protects whole pages, so this one ends with its page.
            load[6] = (load[3] + load[6]).next_multiple_of(PAGE) - load[3];
        }
        all.push(load);
    }
    // `PT_TLS`, `PT_DYNAMIC`, `PT_GNU_RELRO`, `PT_GNU_EH_FRAME`, `PT_NOTE`.
    all.extend(part(7, 4, 1, &|output| output.is_thread_local()));
    all.extend(part(2, 6, 8, &named(b".dynamic")));
    if let Some(mut once) = part(0x6474_e552, 4, 1, &|output| output.segment() == Segment::WriteOnce) {
        once[6] = (once[3] + once[6]).next_multiple_of(PAGE) - once[3];
        once[7] = 1;
        all.push(once);
    }
    all.extend(part(0x6474_e550, 4, 4, &named(b".eh_frame_hdr")));
    all.extend(part(4, 4, 4, &|output| output.has_notes(false)));
    all.extend(part(4, 4, 8, &|output| output.has_notes(true)));
    // `PT_GNU_STACK`: nothing on the stack is run.
    all.push([0x6474_e551, 6, 0, 0, 0, 0, 0, 16]);
    all
}

/// How many program headers there are. This does not depend on addresses.
pub(crate) fn segment_count(outputs: &[Output<'_>]) -> u64 {
    let has = |of: &dyn Fn(&&Output<'_>) -> bool| u64::from(outputs.iter().any(|output| of(&output)));
    let has_part = |segment| has(&|output| output.segment() == segment);
    let named = |name: &[u8]| u64::from(find(outputs, name).is_some());
    let loads = [Segment::Read, Segment::Execute, Segment::WriteOnce, Segment::Write].map(has_part);
    // The headers themselves, the stack, and `PT_GNU_RELRO` for what is written once.
    2 + loads.iter().sum::<u64>()
        + loads[2]
        + [&b".interp"[..], b".dynamic", b".eh_frame_hdr"].map(named).iter().sum::<u64>()
        + has(&|output| output.is_thread_local())
        + has(&|output| output.has_notes(false))
        + has(&|output| output.has_notes(true))
}

/// The header of the file and the program headers. The table of sections comes later in the file.
pub(crate) fn head(outputs: &[Output<'_>], entry: u64, section_table: u64, names: u32) -> Vec<u8> {
    let segments = segments(outputs, 64 + 56 * segment_count(outputs));
    assert_eq!(segments.len() as u64, segment_count(outputs));
    let mut out = Vec::with_capacity(64 + 56 * segments.len());
    out.extend(b"\x7fELF\x02\x01\x01\0\0\0\0\0\0\0\0\0");
    // `ET_DYN`, for x86-64, version 1.
    out.extend([3, 62, 1, 0].map(u16::to_le_bytes).concat());
    out.extend([entry, 64, section_table].map(u64::to_le_bytes).concat());
    let sections = outputs.len() as u16 + 1;
    out.extend([0, 0, 64, 56, segments.len() as u16, 64, sections, names as u16].map(u16::to_le_bytes).concat());
    for [kind, access, rest @ ..] in segments {
        out.extend([kind as u32, access as u32].map(u32::to_le_bytes).concat());
        out.extend(rest.map(u64::to_le_bytes).concat());
    }
    out
}

/// A name that the linker defines if somebody needs it and nobody else has it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Provided {
    /// The start or the end of the section with this name.
    Start(Vec<u8>),
    End(Vec<u8>),
    /// The first byte of the program.
    Head,
    /// Where the block of thread-local variables starts. Code asks for it once if it uses several of them.
    Threads,
    EndOfCode,
    EndOfData,
    /// After the zeros.
    EndOfAll,
}

impl Provided {
    pub fn by_name(name: &[u8]) -> Option<Provided> {
        if let Some(section) = section_in(name) {
            let is_start = name.starts_with(b"__start_");
            return Some(if is_start { Provided::Start(section.into()) } else { Provided::End(section.into()) });
        }
        Some(match name {
            b"__ehdr_start" | b"__executable_start" => Provided::Head,
            b"_TLS_MODULE_BASE_" => Provided::Threads,
            b"_DYNAMIC" => Provided::Start(b".dynamic".into()),
            b"_GLOBAL_OFFSET_TABLE_" => Provided::Start(b".got".into()),
            b"__GNU_EH_FRAME_HDR" => Provided::Start(b".eh_frame_hdr".into()),
            b"__preinit_array_start" => Provided::Start(b".preinit_array".into()),
            b"__preinit_array_end" => Provided::End(b".preinit_array".into()),
            b"__init_array_start" => Provided::Start(b".init_array".into()),
            b"__init_array_end" => Provided::End(b".init_array".into()),
            b"__fini_array_start" => Provided::Start(b".fini_array".into()),
            b"__fini_array_end" => Provided::End(b".fini_array".into()),
            b"__bss_start" => Provided::Start(b".bss".into()),
            b"_etext" | b"etext" | b"__etext" => Provided::EndOfCode,
            b"_edata" | b"edata" => Provided::EndOfData,
            b"_end" | b"end" => Provided::EndOfAll,
            _ => return None,
        })
    }

    /// Where it is. A section that does not exist starts and ends at the start of the program, as with `ld.lld`.
    pub fn address(&self, outputs: &[Output<'_>]) -> u64 {
        let end = |of: &dyn Fn(&Output<'_>) -> bool| {
            let loaded = outputs.iter().filter(|output| output.segment() != Segment::None && of(output));
            loaded.map(Output::end).max().unwrap_or(0)
        };
        match self {
            Provided::Start(name) => find(outputs, name).map_or(0, |output| output.address),
            Provided::End(name) => find(outputs, name).map_or(0, Output::end),
            Provided::Head => 0,
            Provided::Threads => threads(outputs).0,
            Provided::EndOfCode => end(&|output| output.segment() == Segment::Execute),
            Provided::EndOfData => end(&|output| !output.is_empty_in_file()),
            Provided::EndOfAll => end(&|output| !(output.is_empty_in_file() && output.is_thread_local())),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sections_go_where_their_names_say() {
        for (name, wanted) in [
            (&b".text"[..], &b".text"[..]),
            (b".text.unlikely.main", b".text"),
            (b".textual", b".textual"),
            (b".data.rel.ro..L1", b".data.rel.ro"),
            (b".data.rel.local", b".data"),
            (b".rodata.cst16", b".rodata"),
            (b".init_array.00100", b".init_array"),
            (b"linkme_X", b"linkme_X"),
        ] {
            assert_eq!(output_name(name), wanted);
        }
    }

    #[test]
    fn memory_and_file_agree_within_pages() {
        let (read, write, run) = (flags::ALLOC, flags::ALLOC | flags::WRITE, flags::ALLOC | flags::EXECUTE);
        let thread = write | flags::THREAD_LOCAL;
        let mut outputs = [
            Output::new(b".interp", 1, read, 1, 0, 28),
            Output::new(b".rodata", 1, read, 64, 0, 5000),
            Output::new(b".text", 1, run, 16, 0, 12345),
            Output::new(b".tdata", 1, thread, 32, 0, 40),
            Output::new(b".tbss", section_type::NO_BITS, thread, 64, 0, 100),
            Output::new(b".got", 1, write, 8, 8, 16),
            Output::new(b".data", 1, write, 8, 0, 100),
            Output::new(b".bss", section_type::NO_BITS, write, 4096, 0, 100_000),
            Output::new(b".comment", 1, 0, 1, 0, 9),
        ];
        assert!(outputs.is_sorted_by_key(Output::rank));
        let head_len = 64 + 56 * segment_count(&outputs);
        let end = place_outputs(&mut outputs, head_len);
        for output in &outputs {
            assert_eq!(output.address % output.align, 0);
            if output.segment() != Segment::None && !output.is_empty_in_file() {
                assert_eq!(output.address % PAGE, output.offset % PAGE);
            }
        }
        assert_eq!(end, find(&outputs, b".comment").map(|output| output.offset + 9).unwrap());
        let segments = segments(&outputs, head_len);
        let loads: Vec<_> = segments.iter().filter(|segment| segment[0] == 1).collect();
        assert_eq!(loads.len(), 4);
        for pair in loads.windows(2) {
            let end = pair[0][3] + pair[0][6];
            assert!(end.next_multiple_of(PAGE) <= pair[1][3] / PAGE * PAGE, "{pair:x?}");
        }
        for load in loads {
            assert_eq!(load[2] % PAGE, load[3] % PAGE);
            assert!(load[5] <= load[6]);
        }
        let (start, thread_end) = threads(&outputs);
        assert_eq!((start % 64, thread_end % 64), (0, 0));
    }
}
