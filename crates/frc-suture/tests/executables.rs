//! Executables that we write, sign and patch, run by the system.

mod chain;

use chain::{Built, Program, Random, Running, System, run, with_workers};
use frc_suture::{Costs, Edit, Error, Layout, Piece, Relocation, RelocationKind, Way, lay_out, patch};
use std::fs;
use std::io::ErrorKind;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::{Mutex, MutexGuard, PoisonError};
use std::thread;
use std::time::{Duration, Instant};

/// Linux does not start a program while any process has it open for writing. Between `fork` and `exec`, a child of
/// another test has all files of this process open. So only one test at a time writes and starts programs.
fn alone() -> MutexGuard<'static, ()> {
    static ALONE: Mutex<()> = Mutex::new(());
    ALONE.lock().unwrap_or_else(PoisonError::into_inner)
}

/// An empty folder for one test.
fn folder(name: &str) -> PathBuf {
    let path = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("{name}-{}", std::process::id()));
    fs::create_dir_all(&path).unwrap();
    path
}

fn names_in(folder: &Path) -> Vec<String> {
    let mut names: Vec<_> =
        fs::read_dir(folder).unwrap().map(|entry| entry.unwrap().file_name().into_string().unwrap()).collect();
    names.sort();
    names
}

fn system() -> System {
    System::here().expect("Suture writes programs for Linux on x86-64 and AArch64, and for macOS on AArch64")
}

fn write_program(program: &Program, path: &Path, way: Way, workers: usize) -> Result<Costs, Error> {
    with_workers(Some(workers), |w| {
        let pieces = program.pieces();
        Built::new(w, program.system, &pieces).write(w, path, &pieces, way)
    })
}

#[test]
fn the_layout_does_not_depend_on_the_workers() {
    static ZEROS: [u8; 5000] = [0; 5000];
    for seed in 0..20 {
        let mut random = Random(seed);
        let count = [0, 1, 511, 512, 513, 20_000][random.below(6)];
        let pieces: Vec<Piece<'_>> = (0..count)
            .map(|_| {
                let limit = if random.below(9) == 0 { 5000 } else { 90 };
                let bytes = &ZEROS[..random.below(limit)];
                Piece { bytes, align: 1 << random.below(8), relocations: &[] }
            })
            .collect();
        let start = random.below(1 << 20) as u64;

        // One piece after another. A group starts at a multiple of the largest alignment in it.
        let mut serial = Layout { addresses: vec![], end: start };
        for group in pieces.chunks(512) {
            serial.end = serial.end.next_multiple_of(group.iter().map(|piece| piece.align).max().unwrap().into());
            for piece in group {
                let at = serial.end.next_multiple_of(piece.align.into());
                serial.addresses.push(at);
                serial.end = at + piece.bytes.len() as u64;
            }
        }
        for workers in [1, 2, 7] {
            let layout = with_workers(Some(workers), |w| lay_out(w, start, &pieces));
            assert!(layout == serial, "seed {seed}, {workers} workers");
        }
        for (piece, address) in pieces.iter().zip(&serial.addresses) {
            assert!(address % u64::from(piece.align) == 0, "seed {seed}");
        }
    }
}

#[test]
fn a_program_runs_through_all_its_functions() {
    let _alone = alone();
    let folder = folder("runs");
    // More than two units.
    let program = Program::new(system(), 4_000, 700, 1);
    let mut first = None;
    for (way, workers) in [(Way::Write, 1), (Way::Write, 6), (Way::Map, 1), (Way::Map, 6)] {
        let path = folder.join(format!("{way:?}-{workers}"));
        write_program(&program, &path, way, workers).unwrap();
        assert_eq!(run(&path).code(), Some(program.exit_code()), "{way:?} with {workers} workers");
        verify(&path);
        let bytes = fs::read(&path).unwrap();
        assert!(bytes.len() > 2 * frc_suture::UNIT);
        assert!(*first.get_or_insert_with(|| bytes.clone()) == bytes, "{way:?} with {workers} workers differs");
    }
    assert_eq!(names_in(&folder).len(), 4, "a temporary file is left");
}

/// Asks Apple's own tool about the signature.
fn verify(path: &Path) {
    if cfg!(target_os = "macos") {
        let output = Command::new("codesign").args(["--verify", "--strict", "--verbose=4"]).arg(path).output().unwrap();
        assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
    }
}

/// The check of the test program itself: with one wrong relocation it ends with another code.
#[test]
fn a_wrong_relocation_shows() {
    let _alone = alone();
    let path = folder("wrong").join("chain");
    let mut program = Program::new(system(), 100, 300, 2);
    // Piece 0 goes to the second function in the chain and leaves out the first.
    let first = program.relocations[0][0].to as usize;
    program.numbers[first] = 77;
    let add = program.system.add(77);
    program.code[first][..add.len()].copy_from_slice(&add);
    let right = program.exit_code();
    program.relocations[0][0].to = program.relocations[first][0].to;
    write_program(&program, &path, Way::Write, 2).unwrap();
    assert_eq!(run(&path).code(), Some((right - 77).rem_euclid(256)));
}

#[test]
fn a_program_runs_after_each_of_1000_patches() {
    let _alone = alone();
    let folder = folder("patched");
    let path = folder.join("chain");
    let mut program = Program::new(system(), 300, 500, 3);
    let built = with_workers(Some(2), |w| {
        let pieces = program.pieces();
        let built = Built::new(w, program.system, &pieces);
        built.write(w, &path, &pieces, Way::Write).unwrap();
        built
    });
    let mut random = Random(4);
    let mut times = [Duration::ZERO; 2];
    for round in 0..1000 {
        let piece = 1 + random.below(300);
        let number = random.below(4096) as u32;
        program.numbers[piece] = number;
        let start = Instant::now();
        let edit = Edit { at: built.place(piece), bytes: &program.system.add(number) };
        patch(&path, &path, &[edit], built.signature.as_ref()).unwrap();
        times[0] += start.elapsed();
        let start = Instant::now();
        let status = run(&path);
        times[1] += start.elapsed();
        assert_eq!(status.code(), Some(program.exit_code()), "round {round}, piece {piece}: {status}");
    }
    verify(&path);
    assert_eq!(names_in(&folder), ["chain"]);
    println!("mean of 1000 rounds: {:?} to patch, {:?} to run", times[0] / 1000, times[1] / 1000);
}

/// A program that never ends, and the bytes that make it end: the first jump goes to itself, or to the exit.
fn endless() -> (Program, usize) {
    let mut program = Program::new(system(), 50, 300, 5);
    let exit = program.code.len() - 1;
    let jump = &mut program.relocations[0][0];
    jump.to = 0;
    // Where the instruction starts. On x86-64 the field is its second byte.
    jump.addend = jump.at as i32 - i32::from(jump.kind == RelocationKind::X64Relative);
    (program, exit)
}

#[test]
fn a_running_program_does_not_notice_a_patch() {
    let _alone = alone();
    let folder = folder("running");
    let path = folder.join("chain");
    let (program, exit) = endless();
    let built = with_workers(Some(2), |w| {
        let pieces = program.pieces();
        let built = Built::new(w, program.system, &pieces);
        built.write(w, &path, &pieces, Way::Map).unwrap();
        built
    });
    let mut running = Running::start(&path);
    thread::sleep(Duration::from_millis(50));

    // The jump in piece 0 now leads to the exit, with a sum of zero.
    let field = program.relocations[0][0].at;
    let from = built.layout.addresses[0] + u64::from(field);
    let distance = built.layout.addresses[exit].wrapping_sub(from) as i64;
    let bytes = match program.relocations[0][0].kind {
        RelocationKind::X64Relative => (distance as i32 - 4).to_le_bytes(),
        RelocationKind::A64Jump => (0x1400_0000 | (distance / 4) as u32 & 0x03ff_ffff).to_le_bytes(),
    };
    let edit = Edit { at: built.place(0) + u64::from(field), bytes: &bytes };
    patch(&path, &path, &[edit], built.signature.as_ref()).unwrap();
    let patched = run(&path);
    thread::sleep(Duration::from_millis(50));
    assert_eq!(patched.code(), Some(0));
    assert_eq!(running.ended(), None, "the running copy ended when the file was patched");
}

/// Why [`patch`] makes a clone: the same edit in the file itself is refused, or kills the program.
#[test]
fn a_patch_in_place_does_not_work() {
    let _alone = alone();
    let path = folder("in-place").join("chain");
    let (program, _) = endless();
    write_program(&program, &path, Way::Write, 2).unwrap();
    let _running = Running::start(&path);
    thread::sleep(Duration::from_millis(50));
    let mut options = fs::OpenOptions::new();
    let opened = options.write(true).open(&path);
    let refused = opened.as_ref().err().map(std::io::Error::kind);
    let status = opened.ok().map(|file| {
        // Even the same bytes again are enough on macOS.
        let bytes = fs::read(&path).unwrap();
        std::os::unix::fs::FileExt::write_all_at(&file, &bytes, 0).unwrap();
        drop(file);
        let mut second = Running::start(&path);
        thread::sleep(Duration::from_millis(200));
        second.ended()
    });
    println!("a write to a running program: refused {refused:?}, a second start ended {status:?}");
    if cfg!(target_os = "linux") {
        assert_eq!(refused, Some(ErrorKind::ExecutableFileBusy));
    } else {
        assert!(status.flatten().is_some_and(|status| !status.success()), "macOS accepted the changed file");
    }
}

#[test]
fn a_failure_leaves_the_old_program() {
    let _alone = alone();
    let folder = folder("failure");
    let path = folder.join("chain");
    let mut program = Program::new(system(), 100, 300, 6);
    write_program(&program, &path, Way::Write, 2).unwrap();
    let old = fs::read(&path).unwrap();
    program.relocations[50].push(Relocation { at: 0, kind: RelocationKind::A64Jump, to: 9999, addend: 0 });
    for way in [Way::Write, Way::Map] {
        let error = write_program(&program, &path, way, 2).unwrap_err();
        assert!(matches!(error, Error::Relocation { piece: 50, at: 0, .. }), "{error}");
        assert_eq!(names_in(&folder), ["chain"]);
        assert!(fs::read(&path).unwrap() == old);
    }
    let nowhere = write_program(&program, &folder.join("missing/chain"), Way::Write, 1).unwrap_err();
    assert!(matches!(&nowhere, Error::Io { error, .. } if error.kind() == ErrorKind::NotFound), "{nowhere}");
}

/// Who has the old file open, or another name for it, keeps the old contents.
#[test]
fn a_new_program_takes_the_place_of_an_old_one() {
    let _alone = alone();
    let folder = folder("replace");
    let (path, kept) = (folder.join("chain"), folder.join("kept"));
    let [old, new] = [6, 7].map(|seed| Program::new(system(), 100, 300, seed));
    assert_ne!(old.exit_code(), new.exit_code());
    let codes = |programs: [&Program; 2]| programs.map(|program| Some(program.exit_code()));
    for way in [Way::Write, Way::Map] {
        write_program(&old, &path, way, 2).unwrap();
        fs::hard_link(&path, &kept).unwrap();
        write_program(&new, &path, way, 2).unwrap();
        assert_eq!(names_in(&folder), ["chain", "kept"]);
        assert_eq!([&path, &kept].map(|program| run(program).code()), codes([&new, &old]), "{way:?}");

        // A link gives its place away. What it leads to stays as it is.
        fs::remove_file(&path).unwrap();
        std::os::unix::fs::symlink(&kept, &path).unwrap();
        write_program(&new, &path, way, 2).unwrap();
        assert!(fs::symlink_metadata(&path).unwrap().is_file());
        assert_eq!(names_in(&folder), ["chain", "kept"]);
        assert_eq!([&path, &kept].map(|program| run(program).code()), codes([&new, &old]), "{way:?}");
        fs::remove_file(&kept).unwrap();

        // A folder keeps its name, and that is an error.
        fs::create_dir(&kept).unwrap();
        write_program(&new, &kept, way, 2).unwrap_err();
        assert_eq!(names_in(&folder), ["chain", "kept"]);
        assert!(kept.is_dir());
        fs::remove_dir(&kept).unwrap();
    }
}

const SMALL_DISK: &str = "FRC_SMALL_DISK";

/// Writes a program that does not fit on the disk where a smaller one is.
fn fill_the_disk(folder: &Path) {
    let path = folder.join("chain");
    let small = Program::new(system(), 100, 1000, 7);
    let large = Program::new(system(), 100, 200_000, 8);
    for way in [Way::Write, Way::Map] {
        write_program(&small, &path, way, 2).unwrap();
        let error = write_program(&large, &path, way, 4).unwrap_err();
        assert!(
            matches!(&error, Error::Io { error, .. } if error.kind() == ErrorKind::StorageFull),
            "{way:?}: {error}"
        );
        assert_eq!(run(&path).code(), Some(small.exit_code()), "{way:?}");
        assert!(!names_in(folder).iter().any(|name| name.contains(".frc-")), "{way:?} left a temporary file");
    }
}

/// On Linux this test starts itself again where it may mount a small file system. On macOS it makes a disk image.
#[test]
fn a_full_disk_leaves_the_old_program() {
    if let Some(folder) = std::env::var_os(SMALL_DISK) {
        fill_the_disk(Path::new(&folder));
        println!("the disk was full");
        return;
    }
    let _alone = alone();
    let folder = folder("full");
    if cfg!(target_os = "linux") {
        let script = r#"mount -t tmpfs -o size=4m none "$1" || exit 99; exec "$2" --exact "$3" --nocapture"#;
        let output = Command::new("unshare")
            .args(["--user", "--map-root-user", "--mount", "sh", "-c", script, "sh"])
            .arg(&folder)
            .arg(std::env::current_exe().unwrap())
            .arg("a_full_disk_leaves_the_old_program")
            .env(SMALL_DISK, &folder)
            .output();
        match output {
            Ok(output) if String::from_utf8_lossy(&output.stdout).contains("the disk was full") => {
                assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
            }
            Ok(output) if String::from_utf8_lossy(&output.stdout).contains("running 1 test") => {
                panic!("{}{}", String::from_utf8_lossy(&output.stdout), String::from_utf8_lossy(&output.stderr));
            }
            other => println!("this test did not run, because no small file system can be mounted here: {other:?}"),
        }
    } else {
        let (image, disk) = (folder.join("disk.dmg"), folder.join("disk"));
        let hdiutil = |args: &[&str], path: &Path| {
            let output = Command::new("hdiutil").args(args).arg(path).output().unwrap();
            assert!(output.status.success(), "hdiutil {args:?}: {}", String::from_utf8_lossy(&output.stderr));
        };
        hdiutil(&["create", "-size", "4m", "-fs", "HFS+", "-volname", "frc", "-ov"], &image);
        hdiutil(&["attach", "-nobrowse", "-mountpoint", disk.to_str().unwrap()], &image);
        let result = std::panic::catch_unwind(|| fill_the_disk(&disk));
        hdiutil(&["detach", "-force"], &disk);
        if let Err(payload) = result {
            std::panic::resume_unwind(payload);
        }
    }
}
