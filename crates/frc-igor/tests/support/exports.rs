//! Exports of small programs, for the tests of everybody who reads exports.

use std::path::Path;
use std::process::Command;

/// Compiles a program with Igor and returns the export.
pub fn export(program: &str, run: &str, flags: &[&str]) -> Vec<u8> {
    let out = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("import-{run}"));
    std::fs::create_dir_all(&out).unwrap();
    // What an earlier run has left here must not count if Igor writes nothing now.
    let file = out.join(Path::new(program).file_name().unwrap()).with_extension("frcx");
    std::fs::write(&file, "").unwrap();
    let mut igor = Command::new(env!("CARGO_BIN_EXE_frc-igor"));
    igor.current_dir(env!("CARGO_MANIFEST_DIR")).env("RUSTC_ICE", "0").env("FRC_IGOR_PHASES", "runtime");
    igor.arg(format!("tests/{program}.rs")).arg("--emit=obj").args(flags);
    let done = igor.arg("--out-dir").arg(&out).output().unwrap();
    assert!(done.status.success(), "{program}: {}", String::from_utf8_lossy(&done.stderr));
    std::fs::read(file).unwrap()
}

/// Programs that use every construct, compiled in the ways that change what rustc hands on, with a name for each export.
pub fn exports(of: &str) -> Vec<(&'static str, Vec<u8>)> {
    const LIBRARY: &[&str] = &["--edition=2024", "--crate-type=rlib", "-Cdebug-assertions=on"];
    const OPTIMIZED: &[&str] = &["--edition=2024", "--crate-type=rlib", "-Copt-level=3"];
    const ABORTS: &[&str] = &["--edition=2024", "--crate-type=rlib", "-Cpanic=abort"];
    const COUNTED: &[&str] =
        &["--edition=2024", "--crate-type=rlib", "-Cpanic=abort", "-Cinstrument-coverage", "-Zno-profiler-runtime"];
    const PROGRAM: &[&str] = &["--edition=2024"];
    let all = [
        ("programs/constructs", "library", LIBRARY),
        ("programs/constructs", "optimized", OPTIMIZED),
        ("programs/shapes", "aborts", ABORTS),
        ("programs/shapes", "counted", COUNTED),
        ("run/data", "data", PROGRAM),
        ("run/ends", "ends", PROGRAM),
        ("run/floats", "floats", PROGRAM),
        ("run/ints", "ints", PROGRAM),
        ("run/lines", "lines", PROGRAM),
        ("run/maps", "maps", PROGRAM),
        ("run/packed", "packed", PROGRAM),
        ("run/panics", "panics", PROGRAM),
        ("run/shared", "shared", PROGRAM),
    ];
    // Tests run at the same time and must not write to the same folder.
    all.iter().map(|(program, run, flags)| (*run, export(program, &format!("{of}-{run}"), flags))).collect()
}
