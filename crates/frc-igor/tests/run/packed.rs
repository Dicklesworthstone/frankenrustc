//! Structs that end in a trait object. `repr(packed)` limits the alignment of the value behind the object, and a packed
//! struct can lie at an odd address.

use std::alloc::{GlobalAlloc, Layout, System};
use std::fmt::Debug;
use std::mem::{ManuallyDrop, align_of_val, size_of_val};

/// Ends the program if memory is given back as something else than it was asked for.
struct Exact;

const ROOM: usize = 4096;

fn whole(layout: Layout) -> Layout {
    Layout::from_size_align(layout.size() + ROOM, ROOM).unwrap()
}

// SAFETY: this is the system's allocator, with a note of the layout in front of each block.
unsafe impl GlobalAlloc for Exact {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        // SAFETY: the size is not zero, and the note fits in front of the block.
        unsafe {
            let start = System.alloc(whole(layout));
            start.cast::<[usize; 2]>().write([layout.size(), layout.align()]);
            start.add(ROOM)
        }
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        // SAFETY: `alloc` has made this block and written the note.
        unsafe {
            let start = block.sub(ROOM);
            if start.cast::<[usize; 2]>().read() != [layout.size(), layout.align()] {
                std::process::abort();
            }
            System.dealloc(start, whole(layout));
        }
    }
}

#[global_allocator]
static EXACT: Exact = Exact;

type Kept<T> = ManuallyDrop<T>;

#[repr(C, packed)]
struct One<T: ?Sized>(u8, Kept<T>);

#[repr(C, packed(2))]
struct Two<T: ?Sized>(u8, Kept<T>);

#[repr(C, packed(8))]
struct Eight<T: ?Sized>(u16, Kept<T>);

#[repr(C)]
struct Usual<T: ?Sized>(u8, T);

#[repr(C, align(4))]
struct Four<T: ?Sized>(u8, T);

#[repr(align(32))]
#[derive(Clone, Copy)]
struct Wide(u8);

impl Debug for Wide {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "wide {}", self.0)
    }
}

fn inside<T: ?Sized>(kept: *const Kept<T>) -> *const T {
    kept as *const T
}

fn distance<A: ?Sized, B: ?Sized>(from: *const A, to: *const B) -> usize {
    to.cast::<u8>().addr() - from.cast::<u8>().addr()
}

/// Size, alignment, and the place of a field: once by the vtable, and once by the layout of the type behind it.
macro_rules! show {
    ($name:expr, $value:expr, $unsized:ty, |$at:ident| $field:expr) => {{
        let value = Box::new($value);
        let $at = &raw const *value;
        // SAFETY: only addresses are computed, inside of the value.
        let known = (size_of_val(&*value), align_of_val(&*value), distance($at, unsafe { $field }));
        let value: Box<$unsized> = value;
        let $at = &raw const *value;
        // SAFETY: as above.
        let found = (size_of_val(&*value), align_of_val(&*value), distance($at, unsafe { $field }));
        println!("{}: {found:?}, should be {known:?}", $name);
    }};
}

/// Values of several alignments, so that each limit is above some of them and below others.
macro_rules! all {
    ($($value:expr),+) => {$({
        let value = $value;
        println!("-- {value:?}");
        show!("one", One(1, Kept::new(value)), One<dyn Debug>, |at| &raw const (*at).1);
        show!("two", Two(1, Kept::new(value)), Two<dyn Debug>, |at| &raw const (*at).1);
        show!("eight", Eight(1, Kept::new(value)), Eight<dyn Debug>, |at| &raw const (*at).1);
        show!("usual", Usual(1, value), Usual<dyn Debug>, |at| &raw const (*at).1);
        show!("four", Four(1, value), Four<dyn Debug>, |at| &raw const (*at).1);
        show!("two in usual", Usual(1, Two(2, Kept::new(value))), Usual<Two<dyn Debug>>, |at| &raw const (*at).1.1);
        show!("eight in four", Four(1, Eight(2, Kept::new(value))), Four<Eight<dyn Debug>>, |at| &raw const (*at).1.1);
        show!("four in two in usual", Usual(1, Two(2, Kept::new(Four(3, value)))), Usual<Two<Four<dyn Debug>>>, |at| {
            &raw const (*at).1.1
        });
        // The inner struct lies at an odd address. Its own field still begins where it always does.
        show!("usual in one", One(1, Kept::new(Usual(2, value))), One<Usual<dyn Debug>>, |at| {
            &raw const (*inside(&raw const (*at).1)).1
        });
        show!("four in one", One(1, Kept::new(Four(2, value))), One<Four<dyn Debug>>, |at| {
            &raw const (*inside(&raw const (*at).1)).1
        });
    })+};
}

fn main() {
    all!(7_u8, 7_u16, 7_u32, 7_u64, Wide(7));

    // The values themselves, from places that are aligned for them.
    let shown: Box<Usual<dyn Debug>> = Box::new(Usual(1, 8_u64));
    println!("{:?}", &shown.1);
    let shown: Box<Eight<dyn Debug>> = Box::new(Eight(1, Kept::new(9_u32)));
    // SAFETY: the address is a multiple of four.
    println!("{:?}", unsafe { &*inside(&raw const shown.1) });
}
