//! System calls that the standard library does not offer. So far: where a thread runs, how often memory was missing, two
//! files that change their names, and a file that stays open in other programs.
//!
//! asupersync has thread pinning in its source, but not in a published version (0.7.0). When it is published, ours for Linux
//! goes.

use std::io;
use std::path::Path;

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

/// Gives each of two files the name of the other, in one step. Both have to exist, in the same file system.
///
/// Not every file system can do it. Nothing has happened if it fails.
#[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "aarch64")))]
pub fn exchange(one: &Path, other: &Path) -> io::Result<()> {
    use std::ffi::{CString, c_char, c_long};
    use std::os::unix::ffi::OsStrExt;
    unsafe extern "C" {
        fn syscall(number: c_long, ...) -> c_long;
    }
    // `renameat2`, which not every C library has. Paths start at the current folder, `AT_FDCWD`.
    const NUMBER: c_long = if cfg!(target_arch = "x86_64") { 316 } else { 276 };
    const HERE: c_long = -100;
    const EXCHANGE: c_long = 2;
    let one = CString::new(one.as_os_str().as_bytes())?;
    let other = CString::new(other.as_os_str().as_bytes())?;
    let (from, to): (*const c_char, *const c_char) = (one.as_ptr(), other.as_ptr());
    // SAFETY: the kernel reads five words for this call. Two of them are pointers to texts that end with a zero byte and
    // live until it returns.
    let result = unsafe { syscall(NUMBER, HERE, from, HERE, to, EXCHANGE) };
    if result == 0 { Ok(()) } else { Err(io::Error::last_os_error()) }
}

/// Not here yet: it always fails.
#[cfg(not(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "aarch64"))))]
pub fn exchange(_: &Path, _: &Path) -> io::Result<()> {
    Err(io::ErrorKind::Unsupported.into())
}

/// Leaves a file open in all programs that this process starts from now on, and in those that they start.
///
/// So a lock on the file lasts until the last of them is gone, or until somebody who has it gives it back with
/// `File::unlock`, which counts for all.
#[cfg(any(target_os = "linux", target_os = "macos"))]
pub fn leave_open(file: &std::fs::File) -> io::Result<()> {
    use std::ffi::c_int;
    use std::os::fd::AsRawFd;
    unsafe extern "C" {
        fn fcntl(file: c_int, command: c_int, ...) -> c_int;
    }
    // `F_SETFD`, the same on both systems. The only flag that exists, `FD_CLOEXEC`, is not among the new ones.
    const SET_FLAGS: c_int = 2;
    const NONE: c_int = 0;
    // SAFETY: the number is that of an open file, because `file` lives until the call returns. The command takes one `int`
    // and touches no memory of ours.
    if unsafe { fcntl(file.as_raw_fd(), SET_FLAGS, NONE) } == -1 { Err(io::Error::last_os_error()) } else { Ok(()) }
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

    #[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "aarch64")))]
    #[test]
    fn two_files_change_their_names() {
        let folder = std::env::temp_dir().join(format!("frc-exchange-{}", std::process::id()));
        std::fs::create_dir_all(&folder).unwrap();
        let [one, other, missing] = ["one", "other", "missing"].map(|name| folder.join(name));
        std::fs::write(&one, "1").unwrap();
        std::fs::write(&other, "2").unwrap();
        let contents = || [&one, &other].map(|file| std::fs::read_to_string(file).unwrap());
        exchange(&one, &other).unwrap();
        assert_eq!(contents(), ["2", "1"]);
        for (from, to) in [(&one, &missing), (&missing, &one)] {
            assert_eq!(exchange(from, to).unwrap_err().kind(), io::ErrorKind::NotFound);
        }
        assert_eq!(contents(), ["2", "1"]);
        assert!(!missing.exists());
        std::fs::remove_dir_all(&folder).unwrap();
    }

    #[cfg(any(target_os = "linux", target_os = "macos"))]
    #[test]
    fn a_lock_lasts_as_long_as_a_program_that_was_started() {
        use std::fs::File;
        use std::io::Write as _;
        use std::process::{Command, Stdio};
        let path = std::env::temp_dir().join(format!("frc-lock-{}", std::process::id()));
        let other = File::create(&path).unwrap();
        for is_left_open in [false, true] {
            let file = File::open(&path).unwrap();
            file.lock().unwrap();
            if is_left_open {
                leave_open(&file).unwrap();
            }
            // It says something when it runs, and ends when it has read something.
            let program = "echo; read line";
            let mut child = Command::new("/bin/sh");
            let child = child.args(["-c", program]).stdin(Stdio::piped()).stdout(Stdio::piped());
            let mut child = child.spawn().unwrap();
            io::Read::read_exact(child.stdout.as_mut().unwrap(), &mut [0]).unwrap();
            drop(file);
            assert_eq!(other.try_lock().is_err(), is_left_open);
            child.stdin.take().unwrap().write_all(b"\n").unwrap();
            child.wait().unwrap();
            other.lock().unwrap();
            other.unlock().unwrap();
        }
        std::fs::remove_file(&path).unwrap();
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
