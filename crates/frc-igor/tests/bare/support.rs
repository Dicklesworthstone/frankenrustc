//! What the programs in this folder have instead of `std`: they write through libc, and a panic ends them.

use core::fmt::{Error, Result, Write};
use core::panic::PanicInfo;

#[link(name = "c")]
unsafe extern "C" {
    fn write(file: i32, bytes: *const u8, count: usize) -> isize;
    fn exit(code: i32) -> !;
}

/// A file of the system.
pub struct Out(pub i32);

impl Write for Out {
    fn write_str(&mut self, text: &str) -> Result {
        let mut rest = text.as_bytes();
        while !rest.is_empty() {
            // SAFETY: These are the pointer and the length of a slice.
            let count = unsafe { write(self.0, rest.as_ptr(), rest.len()) };
            let count = usize::try_from(count).ok().filter(|count| *count > 0);
            rest = count.and_then(|count| rest.get(count..)).ok_or(Error)?;
        }
        Ok(())
    }
}

#[allow(unused_macros, reason = "some programs write in another way")]
macro_rules! say {
    ($($what:tt)*) => {{
        use core::fmt::Write;
        let _ = writeln!(crate::support::Out(1), $($what)*);
    }};
}
#[allow(unused_imports, reason = "some programs write in another way")]
pub(crate) use say;

#[panic_handler]
fn panic(info: &PanicInfo<'_>) -> ! {
    let _ = writeln!(Out(2), "{info}");
    // SAFETY: This can be called at any time.
    unsafe { exit(101) }
}
