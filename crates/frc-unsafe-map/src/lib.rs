//! Files as memory. So far: a new file that several threads fill at once.
//!
//! Without a mapping, `FileExt::write_all_at` does the same work, and needs no unsafe code.
#![cfg(all(target_pointer_width = "64", any(target_os = "linux", target_os = "macos")))]

use std::ffi::{c_int, c_void};
use std::fs::{File, OpenOptions};
use std::io;
use std::os::fd::AsRawFd;
use std::os::unix::fs::OpenOptionsExt;
use std::path::Path;
use std::ptr::NonNull;

const PROT_READ: c_int = 1;
const PROT_WRITE: c_int = 2;
const MAP_SHARED: c_int = 1;

unsafe extern "C" {
    fn mmap(at: *mut c_void, len: usize, protection: c_int, flags: c_int, file: c_int, offset: i64) -> *mut c_void;
    fn munmap(at: *mut c_void, len: usize) -> c_int;
}

/// A new file, mapped for writing.
///
/// Other programs are trusted not to open a file with a temporary name of ours and write to it or shorten it meanwhile.
#[derive(Debug)]
pub struct NewFile {
    start: NonNull<u8>,
    len: usize,
    file: File,
}

// SAFETY: the mapping has one owner, and nothing about it depends on the thread.
unsafe impl Send for NewFile {}
// SAFETY: `&NewFile` gives no access to the bytes.
unsafe impl Sync for NewFile {}

impl NewFile {
    /// Creates a file of `len` bytes, all zero. Fails if there is one with this name.
    ///
    /// The space on the disk is reserved first. Otherwise a full disk would show as a signal at some later write to the
    /// mapping, which ends the process.
    pub fn create(path: &Path, len: u64, mode: u32) -> io::Result<NewFile> {
        let size = usize::try_from(len).ok().filter(|&size| size > 0).ok_or(io::ErrorKind::InvalidInput)?;
        let file = OpenOptions::new().read(true).write(true).create_new(true).mode(mode).open(path)?;
        reserve(&file, len)?;
        // SAFETY: the system chooses an address where nothing else is.
        let start =
            unsafe { mmap(std::ptr::null_mut(), size, PROT_READ | PROT_WRITE, MAP_SHARED, file.as_raw_fd(), 0) };
        // Failure is -1, which is no address of a page.
        match NonNull::new(start.cast::<u8>()) {
            Some(start) if start.addr().get() != usize::MAX => Ok(NewFile { start, len: size, file }),
            _ => Err(io::Error::last_os_error()),
        }
    }

    /// The bytes of the file.
    pub fn bytes(&mut self) -> &mut [u8] {
        // SAFETY: the mapping has `len` bytes, may be read and written, and lives as long as `self`. Every value of the
        // bytes is valid. `&mut self` excludes other references in this process, and no other process has the file.
        unsafe { std::slice::from_raw_parts_mut(self.start.as_ptr(), self.len) }
    }

    /// The file itself, for its metadata.
    pub fn file(&self) -> &File {
        &self.file
    }
}

impl Drop for NewFile {
    fn drop(&mut self) {
        // SAFETY: this is the mapping from `create`, and no reference to it is left. The bytes stay in the file.
        let result = unsafe { munmap(self.start.as_ptr().cast(), self.len) };
        debug_assert_eq!(result, 0, "{}", io::Error::last_os_error());
    }
}

/// Gives the file its length, with space on the disk for all of it.
#[cfg(target_os = "linux")]
fn reserve(file: &File, len: u64) -> io::Result<()> {
    unsafe extern "C" {
        fn posix_fallocate(file: c_int, offset: i64, len: i64) -> c_int;
    }
    let len = i64::try_from(len).map_err(|_| io::ErrorKind::InvalidInput)?;
    loop {
        // SAFETY: the call takes three numbers, and the descriptor is open.
        match unsafe { posix_fallocate(file.as_raw_fd(), 0, len) } {
            0 => return Ok(()),
            error if io::Error::from_raw_os_error(error).kind() == io::ErrorKind::Interrupted => {}
            error => return Err(io::Error::from_raw_os_error(error)),
        }
    }
}

/// Gives the file its length, with space on the disk for all of it.
#[cfg(target_os = "macos")]
fn reserve(file: &File, len: u64) -> io::Result<()> {
    /// `struct fstore`.
    #[repr(C)]
    struct Store {
        flags: u32,
        from: c_int,
        offset: i64,
        length: i64,
        allocated: i64,
    }
    const F_PREALLOCATE: c_int = 42;
    const F_ALLOCATEALL: u32 = 4;
    const F_PEOFPOSMODE: c_int = 3;
    unsafe extern "C" {
        fn fcntl(file: c_int, command: c_int, ...) -> c_int;
    }
    let length = i64::try_from(len).map_err(|_| io::ErrorKind::InvalidInput)?;
    let mut store = Store { flags: F_ALLOCATEALL, from: F_PEOFPOSMODE, offset: 0, length, allocated: 0 };
    // SAFETY: this command takes a pointer to a `struct fstore`, which the call reads and writes.
    if unsafe { fcntl(file.as_raw_fd(), F_PREALLOCATE, &raw mut store) } == -1 {
        return Err(io::Error::last_os_error());
    }
    file.set_len(len)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn threads_fill_a_file_together() {
        let path = std::env::temp_dir().join(format!("frc-map-{}", std::process::id()));
        let len = 3 * 65_536 + 17;
        let mut map = NewFile::create(&path, len, 0o600).unwrap();
        assert_eq!(map.file().metadata().unwrap().len(), len);
        assert!(map.bytes().iter().all(|byte| *byte == 0));
        assert_eq!(NewFile::create(&path, len, 0o600).unwrap_err().kind(), io::ErrorKind::AlreadyExists);
        std::thread::scope(|s| {
            for (part, n) in map.bytes().chunks_mut(65_536).zip(1..) {
                s.spawn(move || part.fill(n));
            }
        });
        drop(map);
        let bytes = std::fs::read(&path).unwrap();
        std::fs::remove_file(&path).unwrap();
        assert_eq!(bytes.len() as u64, len);
        assert!(bytes.iter().enumerate().all(|(at, byte)| usize::from(*byte) == at / 65_536 + 1));
    }

    #[test]
    fn an_empty_file_is_refused() {
        let path = std::env::temp_dir().join(format!("frc-map-empty-{}", std::process::id()));
        assert_eq!(NewFile::create(&path, 0, 0o600).unwrap_err().kind(), io::ErrorKind::InvalidInput);
        assert!(!path.exists());
    }
}
