//! System calls that the standard library does not offer. So far: where a thread runs, and how often memory was missing.
//!
//! asupersync has thread pinning in its source, but not in a published version (0.7.0). When it is published, the Linux
//! half of this file goes.

use std::io;

/// Asks Linux to run the calling thread on one CPU only.
///
/// Success means that the kernel took the request. What it granted is in `/proc/thread-self/status`.
#[cfg(target_os = "linux")]
pub fn pin_current_thread(cpu: u32) -> io::Result<()> {
    const WORD: usize = usize::BITS as usize;
    unsafe extern "C" {
        fn sched_setaffinity(pid: i32, bytes: usize, mask: *const usize) -> i32;
    }
    // The kernel accepts masks longer than its own and refuses CPUs that do not exist.
    let mut mask = [0_usize; 8192 / WORD];
    let cpu = cpu as usize;
    let word = mask.get_mut(cpu / WORD).ok_or(io::ErrorKind::InvalidInput)?;
    *word = 1 << (cpu % WORD);
    // SAFETY: the pointer and the length describe `mask`, which the call only reads. Zero is the calling thread.
    let result = unsafe { sched_setaffinity(0, size_of_val(&mask), mask.as_ptr()) };
    if result == 0 { Ok(()) } else { Err(io::Error::last_os_error()) }
}

/// The classes in which macOS schedules threads that somebody waits for.
#[cfg(target_os = "macos")]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u32)]
pub enum QualityOfService {
    /// `QOS_CLASS_USER_INTERACTIVE`, the highest.
    UserInteractive = 0x21,
    /// `QOS_CLASS_USER_INITIATED`, the second.
    UserInitiated = 0x19,
}

/// Puts the calling thread into a class, and returns the number of the class that it has afterwards.
#[cfg(target_os = "macos")]
pub fn set_quality_of_service(class: QualityOfService) -> io::Result<u32> {
    unsafe extern "C" {
        fn pthread_set_qos_class_self_np(class: u32, relative_priority: i32) -> i32;
        fn qos_class_self() -> u32;
    }
    // SAFETY: the call takes two numbers and changes the calling thread only.
    let error = unsafe { pthread_set_qos_class_self_np(class as u32, 0) };
    if error != 0 {
        return Err(io::Error::from_raw_os_error(error));
    }
    // SAFETY: the call takes nothing and returns a number.
    Ok(unsafe { qos_class_self() })
}

/// How many cores belong to the fastest kind, if the system tells.
#[cfg(target_os = "macos")]
pub fn fastest_cores() -> Option<usize> {
    use std::ffi::{c_char, c_void};
    unsafe extern "C" {
        fn sysctlbyname(
            name: *const c_char,
            old: *mut c_void,
            old_len: *mut usize,
            new: *mut c_void,
            new_len: usize,
        ) -> i32;
    }
    let mut count = 0_i32;
    let mut len = size_of_val(&count);
    // SAFETY: the name ends with a zero byte. `count` and `len` are valid for the write, `len` is the size of `count`,
    // and nothing is set.
    let result = unsafe {
        sysctlbyname(
            c"hw.perflevel0.physicalcpu".as_ptr(),
            (&raw mut count).cast(),
            &raw mut len,
            std::ptr::null_mut(),
            0,
        )
    };
    if result == 0 && len == size_of_val(&count) {
        usize::try_from(count).ok().filter(|&count| count > 0)
    } else {
        None
    }
}

/// How many page faults this process has had, with and without a read from disk.
#[cfg(all(target_pointer_width = "64", any(target_os = "linux", target_os = "macos")))]
pub fn page_faults() -> io::Result<u64> {
    /// `struct rusage`, the same on 64-bit Linux and macOS: two times of 16 bytes, then 14 numbers.
    #[repr(C)]
    struct Usage {
        _times: [i64; 4],
        counts: [i64; 14],
    }
    unsafe extern "C" {
        fn getrusage(who: i32, usage: *mut Usage) -> i32;
    }
    let mut usage = Usage { _times: [0; 4], counts: [0; 14] };
    // SAFETY: `usage` has the layout that the call fills. Zero is `RUSAGE_SELF` on both systems.
    if unsafe { getrusage(0, &raw mut usage) } != 0 {
        return Err(io::Error::last_os_error());
    }
    // `ru_minflt` and `ru_majflt`.
    Ok((usage.counts[4] + usage.counts[5]) as u64)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[cfg(any(target_os = "linux", target_os = "macos"))]
    #[test]
    fn touching_new_memory_costs_page_faults() {
        // Huge pages of 2 MiB, the largest that a system uses by itself, still give 32 faults.
        let before = page_faults().unwrap();
        let memory = std::hint::black_box(vec![1_u8; 64 << 20]);
        let faults = page_faults().unwrap() - before;
        assert!((16..100_000).contains(&faults), "{faults} faults for {} bytes", memory.len());
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn a_cpu_that_does_not_exist_is_refused() {
        // Both beyond the mask and inside it.
        assert_eq!(pin_current_thread(1 << 20).unwrap_err().kind(), io::ErrorKind::InvalidInput);
        assert_eq!(pin_current_thread(8191).unwrap_err().kind(), io::ErrorKind::InvalidInput);
    }

    #[cfg(target_os = "macos")]
    #[test]
    fn the_class_is_what_was_asked_for() {
        for class in [QualityOfService::UserInitiated, QualityOfService::UserInteractive] {
            let granted = std::thread::spawn(move || set_quality_of_service(class)).join().unwrap();
            assert_eq!(granted.unwrap(), class as u32);
        }
    }

    #[cfg(target_os = "macos")]
    #[test]
    fn the_fastest_cores_are_some_of_all() {
        if let Some(cores) = fastest_cores() {
            assert!(cores <= std::thread::available_parallelism().unwrap().get());
        }
    }
}
