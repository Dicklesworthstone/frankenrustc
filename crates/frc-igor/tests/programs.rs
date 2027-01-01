//! Whole programs, with the standard library, have to do the same in Sinew's interpreter as when they run by themselves.
//!
//! `cargo` builds them through Igor, so the program that runs and the bodies that are carried out come from one
//! compilation. The library has to be built as well, because its export is the only place with the bodies of functions
//! that are not generic. That needs a toolchain with the sources of the library, and Linux on x86-64.
//!
//! The programs of `rustc`'s own tests are compared in the same way if `FRC_UI` names the folder `tests/ui` of its
//! sources, and each unit test of a project if `FRC_CORPUS` names its folder:
//! `FRC_CORPUS=... cargo test --release --test programs units_of_a_project -- --ignored --nocapture`.
#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet};
use std::os::unix::process::ExitStatusExt;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{LazyLock, Mutex};
use std::time::SystemTime;

use frc_export as x;
use frc_sinew::import::Program;
use frc_sinew::interpret::Limits;
use frc_sinew::run::{Ended, run};

#[path = "programs/workbench.rs"]
mod workbench;

const IGOR: &str = env!("CARGO_BIN_EXE_frc-igor");
const TARGET: &str = "x86_64-unknown-linux-gnu";
const LIMITS: Limits = Limits { memory: 1 << 30, steps: 1 << 32, depth: 4000 };

struct Built {
    /// Where the finished programs are.
    folder: PathBuf,
    /// The standard library and what it needs: the files, without their endings, and the exports.
    files: BTreeSet<PathBuf>,
    library: Vec<Program<'static>>,
    /// The exports of everything that was built, also of what no program needs.
    everything: BTreeSet<PathBuf>,
}

fn open(path: &Path) -> Program<'static> {
    // These live as long as the tests.
    let file = Vec::leak(std::fs::read(path).unwrap_or_else(|error| panic!("{}: {error}", path.display())));
    Program::checked(x::Export::open(file).expect("Igor writes this version"))
        .unwrap_or_else(|flaw| panic!("{}: {flaw}", path.display()))
}

fn age(path: &Path) -> SystemTime {
    path.metadata().unwrap().modified().unwrap()
}

/// The programs of `tests/run` and the one of `tests/derived`, built once for all tests. `lines` is missing: it asks for the
/// lines that debuggers see, and bodies know nothing of them.
static BUILT: LazyLock<Built> = LazyLock::new(|| {
    let tests = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests");
    let [derived, macros, build] = ["program", "macros", "build"].map(|name| tests.join(format!("derived/{name}.rs")));
    let package = |name: &str| format!("[package]\nname = \"{name}\"\nedition = \"2024\"\n");
    let mut manifest = package("programs");
    manifest += &format!("build = {build:?}\n\n[workspace]\n\n[dependencies]\nmacros = {{ path = \"macros\" }}\n");
    manifest += &format!("\n[[bin]]\nname = \"derived\"\npath = {derived:?}\n");
    let names = [
        "assembly",
        "atomics",
        "data",
        "ends",
        "floats",
        "ints",
        "maps",
        "packed",
        "panics",
        "places",
        "processor",
        "shared",
        "threads",
    ];
    for name in names {
        let path = tests.join("run").join(name).with_extension("rs");
        manifest += &format!("\n[[bin]]\nname = \"{name}\"\npath = {path:?}\n");
    }
    let home = home("programs", &manifest);
    std::fs::create_dir_all(home.join("macros")).unwrap();
    let manifest = package("macros") + &format!("\n[lib]\nproc-macro = true\npath = {macros:?}\n");
    std::fs::write(home.join("macros/Cargo.toml"), manifest).unwrap();
    let target = home.join("target");
    let messages = cargo(&home, &["build", "-Zbuild-std=std,panic_unwind"], &target);
    let files = files(&messages, &target);
    let library = files.iter().map(|file| open(&export(file))).collect();
    let folder = target.join(TARGET).join("debug");
    // Each crate has a folder of its own, except that finished programs get a second name in another one.
    let made = messages.split('"').map(Path::new).filter(|file| file.starts_with(&target) && file.is_file());
    let folders: BTreeSet<_> = made.filter_map(Path::parent).filter(|folder| folder.ends_with("out")).collect();
    let written = folders.into_iter().flat_map(|folder| folder.read_dir().unwrap()).map(|file| file.unwrap().path());
    let written = written.filter(|file| file.extension().is_some_and(|ending| ending == "frcx"));
    let everything = written.chain(names.map(|name| export_of(&folder, "programs", name))).collect();
    Built { folder, files, library, everything }
});

/// A folder with a package for `cargo`.
fn home(name: &str, manifest: &str) -> PathBuf {
    let home = Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
    std::fs::create_dir_all(home.join(".rch")).unwrap();
    // Igor exists only on this machine.
    std::fs::write(home.join(".rch/config.toml"), "[general]\nforce_local = true\n").unwrap();
    std::fs::write(home.join("Cargo.toml"), manifest).unwrap();
    home
}

/// Lets `cargo` build something through Igor. Returns what it says about the files that it made.
fn cargo(home: &Path, args: &[&str], target: &Path) -> String {
    let mut cargo = Command::new(std::env::var_os("CARGO").unwrap_or("cargo".into())); // ubs:ignore - Cargo's own
    cargo.current_dir(home).args(args).args(["--target", TARGET, "--message-format=json-render-diagnostics"]);
    cargo.env("RUSTC", IGOR).env("FRC_IGOR_PHASES", "runtime").env("RUSTC_ICE", "0").env("CARGO_INCREMENTAL", "0");
    // To cargo every Igor is the same compiler. Only another flag makes it use a new one, and this one does nothing.
    let stamp = age(Path::new(IGOR)).duration_since(SystemTime::UNIX_EPOCH).unwrap().as_nanos();
    cargo.env("RUSTFLAGS", format!("--cap-lints=warn --remap-path-prefix=/igor/{stamp}=/igor"));
    let done = cargo.env("CARGO_TARGET_DIR", target).output().unwrap();
    assert!(done.status.success(), "{}", String::from_utf8_lossy(&done.stderr));
    String::from_utf8(done.stdout).unwrap()
}

/// All libraries of a build, without the endings of their files. Those of earlier builds may still be there, so cargo has
/// to say which belong to this one. What only build scripts and macros need is not for programs.
fn files(messages: &str, target: &Path) -> BTreeSet<PathBuf> {
    let files = messages.split('"').filter_map(|text| text.strip_suffix(".rlib")).map(PathBuf::from);
    let files: BTreeSet<_> = files.filter(|file| file.starts_with(target.join(TARGET))).collect();
    assert!(!files.is_empty(), "the library is missing: {messages}");
    files
}

/// The export of a library, which stands beside it.
fn export(file: &Path) -> PathBuf {
    let name = file.file_name().unwrap().to_str().unwrap().strip_prefix("lib").unwrap();
    file.with_file_name(format!("{name}.frcx"))
}

/// The export of one of the programs in a package.
fn export_of(folder: &Path, package: &str, name: &str) -> PathBuf {
    let folders = std::fs::read_dir(folder.join("build").join(package)).unwrap();
    let files = folders.map(|folder| folder.unwrap().path().join("out").join(name).with_extension("frcx"));
    // Another compiler or another package would leave a second one here.
    files.filter(|file| file.exists()).max_by_key(|file| age(file)).expect("Igor writes one for each program")
}

fn program(name: &str) -> Program<'static> {
    open(&export_of(&BUILT.folder, "programs", name))
}

/// Leaves out what can never be the same: the number of the thread that panics, how long tests took, and the frames in a
/// backtrace, which are addresses of machine code. Only panics that must not unwind print one here.
fn comparable(text: &[u8]) -> String {
    let mut out = String::new();
    for line in String::from_utf8_lossy(text).split_inclusive('\n') {
        if let Some((line, _)) = line.split_once("; finished in ") {
            out += line;
            out.push('\n');
            continue;
        }
        let frame = line.strip_prefix("  ").map(str::trim_start);
        if frame.is_some_and(|line| line.starts_with("at ") || line.starts_with(|first: char| first.is_ascii_digit())) {
            continue;
        }
        out += &without_threads(line);
    }
    out
}

/// Some programs print what another process has written, so the number of a thread can be anywhere in a line.
fn without_threads(mut line: &str) -> String {
    let mut out = String::new();
    while let Some((before, rest)) = line.split_once("thread '") {
        let number = rest.split_once("' (").and_then(|(name, rest)| Some((name, rest.split_once(')')?)));
        let number = number.filter(|(_, (number, _))| number.bytes().all(|byte| byte.is_ascii_digit()));
        let (name, rest) = number.map_or(("", rest), |(name, (_, rest))| (&rest[..=name.len()], rest));
        out.extend([before, "thread '", name]);
        line = rest;
    }
    out + line
}

/// What the comparison of the two ways to run a program says.
#[derive(Debug)]
enum Verdict {
    /// They do the same. This is all that the program writes.
    Same(String),
    /// The interpreter says that it cannot do this.
    Unknown(String),
    Different(String),
}

/// Stands between the output of a program and its errors.
const BETWEEN: &str = "\n--- errors\n";

/// Whether every correct run of a program writes its lines in the same order.
#[derive(Clone, Copy)]
enum Order {
    Fixed,
    /// Several threads write at the same time.
    Open,
}

/// Runs a program in both ways, in a folder where it may leave files. The exports are those of the library and of the
/// other crates that belong to it.
fn compare(
    path: &Path,
    [library, own]: [&[Program<'_>]; 2],
    args: &[&str],
    folder: &Path,
    limits: Limits,
    order: Order,
) -> Verdict {
    // The system says where a program is without links.
    let folder = &folder.canonicalize().unwrap();
    // No program here takes long by itself.
    let mut native = Command::new("timeout"); // ubs:ignore - runs what was built above
    native.args(["-s", "KILL", "20"]).arg(path).args(args).env_clear().current_dir(folder);
    let native = native.output().unwrap();
    let programs: Vec<_> = library.iter().chain(own).collect();
    let mut all = vec![path.to_str().unwrap()];
    all.extend(args);
    // A crash of the interpreter must not take other programs along.
    let ran = match catch_unwind(AssertUnwindSafe(|| run(&programs, &all, folder.to_str().unwrap(), limits))) {
        Ok(Ok(ran)) => ran,
        Ok(Err(fault)) => return Verdict::Different(format!("an export is wrong: {fault}")),
        Err(_) => return Verdict::Different("the interpreter crashes".into()),
    };
    println!("{} {args:?}: {} functions, {} instructions, {:?}", path.display(), ran.functions, ran.steps, ran.ended);
    let calls = ran.calls.join("\n  ");
    let expected = match (native.status.code(), native.status.signal()) {
        (Some(137), _) => return Verdict::Unknown("the program itself takes too long".into()),
        (Some(code), _) => Ended::Exited(code),
        (None, Some(6)) => Ended::Aborted,
        (None, signal) => return Verdict::Unknown(format!("the program itself ends with signal {signal:?}")),
    };
    match &ran.ended {
        // A limit, or something that nobody here knows.
        Ended::Stopped(stop) if !stop.is_undefined() => {
            println!("stopped in\n  {calls}");
            return Verdict::Unknown(stop.to_string());
        }
        Ended::Stopped(stop) => {
            return Verdict::Different(format!("{stop} in\n  {calls}\n{}", String::from_utf8_lossy(&ran.err)));
        }
        Ended::Exited(_) | Ended::Aborted => {}
    }
    let ours = written(&ran.out, &ran.err, order);
    if let Some(difference) = difference(&ours, &written(&native.stdout, &native.stderr, order)) {
        return Verdict::Different(difference);
    }
    if ran.ended != expected {
        return Verdict::Different(format!("{:?} instead of {expected:?} in\n  {calls}", ran.ended));
    }
    Verdict::Same(ours)
}

/// What a program has written, as far as it can be compared.
fn written(out: &[u8], errors: &[u8], order: Order) -> String {
    let text = |of: &[u8]| {
        let text = comparable(of);
        let mut lines: Vec<_> = text.split_inclusive('\n').collect();
        if let Order::Open = order {
            lines.sort_unstable();
        }
        lines.concat()
    };
    text(out) + BETWEEN + &text(errors)
}

fn difference(ours: &str, theirs: &str) -> Option<String> {
    let mut lines = ours.lines().zip(theirs.lines()).enumerate();
    if let Some((n, (ours, theirs))) = lines.find(|(_, (ours, theirs))| ours != theirs) {
        return Some(format!("line {} is\n{ours}\nand should be\n{theirs}", n + 1));
    }
    if ours == theirs {
        return None;
    }
    let ours_is_longer = ours.len() > theirs.len();
    let (more, less) = if ours_is_longer { (ours, theirs) } else { (theirs, ours) };
    let rest: Vec<_> = more.lines().skip(less.lines().count()).collect();
    let what = if ours_is_longer { "too much" } else { "missing" };
    Some(format!("{what} at the end:\n{}", rest.join("\n")))
}

fn same(name: &str, args: &[&str]) {
    let exports: [&[_]; 2] = [&BUILT.library, &[program(name)]];
    match compare(&BUILT.folder.join(name), exports, args, &BUILT.folder, LIMITS, Order::Fixed) {
        Verdict::Same(text) => assert_ne!(text, BETWEEN, "{name} {args:?} writes nothing, so this says little"),
        other => panic!("{name} {args:?}: {other:?}"),
    }
}

#[test]
fn structs_enums_and_closures() {
    same("data", &[]);
}

#[test]
fn floats() {
    same("floats", &[]);
}

/// By far the longest of these programs, so all types at the same time.
#[test]
fn integers() {
    let types = ["u8", "i8", "u16", "i16", "u32", "i32", "u64", "i64", "usize", "isize", "u128", "i128"];
    std::thread::scope(|scope| {
        for part in types.into_iter().chain(["others"]) {
            scope.spawn(move || same("ints", &[part]));
        }
    });
}

#[test]
fn maps() {
    same("maps", &[]);
}

#[test]
fn packed() {
    same("packed", &[]);
}

#[test]
fn places() {
    same("places", &[]);
    same("places", &["a panic in a function that must not unwind"]);
}

/// All but the one that runs out of stack.
#[test]
fn every_end_of_a_program() {
    for which in (0..=29).filter(|which| *which != 19) {
        same("ends", &[&which.to_string()]);
    }
}

/// A panic at every call in turn has to drop the same things in the same order.
#[test]
fn panics_drop_the_same() {
    same("panics", &["0"]);
}

#[test]
fn panics_that_nobody_catches() {
    for which in ["1", "2", "3", "5", "6", "7", "8", "9"] {
        same("panics", &[which]);
    }
}

/// Every way to wait, thread-local variables that end with their thread, and threads that end the whole program.
#[test]
fn threads() {
    for args in [&[][..], &["exit"], &["abort"], &["destructor"]] {
        same("threads", args);
    }
}

/// Every atomic operation on every size, by several threads.
#[test]
fn atomics() {
    same("atomics", &["20"]);
}

/// Run by themselves these may do anything, or never end, so there is nothing to compare with.
#[test]
fn mistakes_with_threads() {
    let own = program("threads");
    let programs: Vec<_> = BUILT.library.iter().chain([&own]).collect();
    for (which, is_undefined, what) in [
        ("gone", true, ", which is gone"),
        ("twice", true, "or that was joined or detached before"),
        ("stuck", false, "every thread waits for another one"),
    ] {
        let ran = run(&programs, &["threads", which], "/", LIMITS).unwrap();
        let Ended::Stopped(stop) = &ran.ended else { panic!("{which}: {:?}", ran.ended) };
        assert!(stop.to_string().ends_with(what), "{which}: {stop}");
        assert_eq!(stop.is_undefined(), is_undefined, "{which}: {stop}");
    }
}

/// The interpreter knows only the functions of the system that it has been taught. It has to say so, and not do something
/// else.
#[test]
fn what_is_missing_is_refused() {
    let missing = [
        ("shared", &[][..], "the function shared_seven"),
        ("places", &["file"], "a file"),
        ("assembly", &[], "the assembly `add {0}, {1}`"),
    ];
    for (name, args, what) in missing {
        let exports: [&[_]; 2] = [&BUILT.library, &[program(name)]];
        let verdict = compare(&BUILT.folder.join(name), exports, args, &BUILT.folder, LIMITS, Order::Fixed);
        let Verdict::Unknown(why) = &verdict else { panic!("{name}: {verdict:?}") };
        assert!(why.ends_with(what), "{name}: {why}");
    }
}

// ------------------------------------------------------------------------------------------- the programs of rustc

/// Programs that depend on something that Rust leaves open. Two correct runs of them can differ.
const OPEN: [(&str, &str); 9] = [
    ("allocator/xcrate-use2.rs", "it counts allocations, and an optimizer may leave out those that nobody needs"),
    ("binop/binops.rs", "it prints an address"),
    ("cast/cast-region-to-uint.rs", "it prints an address"),
    ("codegen/equal-pointers-unequal/", "it asks whether two variables that are gone have had the same address"),
    ("collections/hashmap/hashmap-debug-format.rs", "it prints a map, whose order is random"),
    ("lto/thin-lto-inlines.rs", "it reads the machine code of functions"),
    // The backtrace of a panic that ends the program always has them.
    ("runtime/running-with-no-runtime.rs", "it prints an address"),
    ("simd/target-feature-mixup.rs", "it asks whether code for another processor crashes, and that may do without"),
    // `std` calls it as a function of C, so this is undefined behaviour, and the interpreter says so.
    ("std/linux-getrandom-fallback.rs", "it defines `getrandom` as a function of Rust"),
];

/// Programs with threads that do not wait for each other before they write.
const AT_ONCE: [&str; 10] = [
    "collections/hashmap/hashmap-memory.rs",
    "std/park-timeout-wakeup-59020.rs",
    "threads-sendsync/comm.rs",
    "threads-sendsync/spawn-fn.rs",
    "threads-sendsync/task-comm-0.rs",
    "threads-sendsync/task-comm-14.rs",
    "threads-sendsync/task-comm-3.rs",
    "threads-sendsync/unwind-resource.rs",
    "threads-sendsync/yield.rs",
    "threads-sendsync/yield1.rs",
];

/// All files with programs below a folder.
fn sources(folder: &Path, files: &mut Vec<PathBuf>) {
    for file in std::fs::read_dir(folder).unwrap() {
        let path = file.unwrap().path();
        if path.is_dir() {
            if path.file_name().is_some_and(|name| name != "auxiliary") {
                sources(&path, files);
            }
        } else if path.extension().is_some_and(|ending| ending == "rs") {
            files.push(path);
        }
    }
}

/// How to compile a program.
struct Wished {
    flags: Vec<String>,
    /// The files of other crates that it needs, perhaps with a name and `=` in front.
    others: Vec<String>,
}

/// The lines of a file that say what it wants. `[one, two] wish` is for these two revisions only.
fn wishes<'s>(source: &'s str, revision: &str) -> Vec<&'s str> {
    let lines = source.lines().filter_map(|line| line.strip_prefix("//@"));
    let wishes = lines.filter_map(|line| match line.strip_prefix('[').and_then(|line| line.split_once(']')) {
        None => Some(line.trim()),
        Some((names, wish)) => names.split(',').any(|name| name.trim() == revision).then(|| wish.trim()),
    });
    wishes.collect()
}

/// What these lines ask for, or something among it that we do not have.
fn wished(wishes: &[&str], revision: &str) -> Result<Wished, String> {
    let mut wished = Wished { flags: vec!["--edition=2015".into()], others: Vec::new() };
    if !revision.is_empty() {
        wished.flags.push(format!("--cfg={}", revision.replace('-', "_")));
    }
    for wish in wishes {
        let (name, value) = wish.split_once(':').map_or((*wish, ""), |(name, value)| (name, value.trim()));
        let name = name.split(' ').next().unwrap();
        match name {
            "edition" => wished.flags[0] = format!("--edition={}", value.split("..").next().unwrap()),
            // The braces stand for folders of the program that runs these tests elsewhere.
            "compile-flags" if value.contains("{{") => return Err("it wants a folder".into()),
            "compile-flags" => wished.flags.extend(value.split_whitespace().map(str::to_owned)),
            "aux-build" | "aux-crate" => wished.others.push(value.to_owned()),
            "aux-bin"
            | "aux-codegen-backend"
            | "proc-macro"
            | "rustc-env"
            | "exec-env"
            | "run-flags"
            | "needs-asm-support"
            | "needs-sanitizer-support" => return Err(format!("it wants `{name}`")),
            "only-linux"
            | "only-unix"
            | "only-x86_64"
            | "only-64bit"
            | "only-gnu"
            | "only-x86_64-unknown-linux-gnu" => {}
            _ if name.starts_with("only-") => return Err("it is for another system".into()),
            "ignore-linux" | "ignore-unix" | "ignore-x86_64" | "ignore-64bit" | "ignore-test" | "ignore-auxiliary" => {
                return Err("it is for another system".into());
            }
            _ => {}
        }
    }
    Ok(wished)
}

/// Compiles a file into a folder and returns its export, or why there is none.
fn compiled(file: &Path, flags: &[String], output: &[String], folder: &Path) -> Result<Vec<u8>, String> {
    let mut igor = Command::new(IGOR);
    igor.env("FRC_IGOR_PHASES", "runtime");
    for file in &BUILT.files {
        let name = file.file_name().unwrap().to_str().unwrap().strip_prefix("lib").unwrap().split('-').next().unwrap();
        igor.arg("-L").arg(format!("dependency={}", file.parent().unwrap().display()));
        if ["alloc", "compiler_builtins", "core", "libc", "panic_unwind", "std"].contains(&name) {
            // Cargo keeps the metadata apart from the machine code.
            for ending in ["rlib", "rmeta"] {
                igor.arg("--extern").arg(format!("noprelude,nounused:{name}={}.{ending}", file.display()));
            }
        }
    }
    // An export is named after its crate, which can name itself, so only its age tells which one is new. A program that
    // does not compile leaves one as well.
    let new = || {
        let files = std::fs::read_dir(folder).unwrap().map(|file| file.unwrap().path());
        let exports = files.filter(|path| path.extension().is_some_and(|ending| ending == "frcx"));
        exports.filter(|path| age(path) != SystemTime::UNIX_EPOCH).collect::<Vec<_>>()
    };
    for path in new() {
        std::fs::File::options().write(true).open(&path).unwrap().set_modified(SystemTime::UNIX_EPOCH).unwrap();
    }
    compile(igor, file, flags, output, folder)?;
    let exports = new();
    let [path] = &exports[..] else { panic!("Igor writes one export for a crate, and not {exports:?}") };
    Ok(std::fs::read(path).unwrap())
}

/// Lets a compiler make something of a file, and returns its messages, or the first error among them.
fn compile(
    mut compiler: Command,
    file: &Path,
    flags: &[String],
    output: &[String],
    folder: &Path,
) -> Result<String, String> {
    compiler.env("RUSTC_ICE", "0").arg(file).args(flags).args(output).arg("-L").arg(folder);
    compiler.args(["-Zunstable-options", "-Awarnings", "-Ccodegen-units=1", "--error-format=short"]);
    let done = compiler.args(["--target", TARGET]).output().unwrap();
    let messages = String::from_utf8_lossy(&done.stderr).into_owned();
    if !done.status.success() {
        let error = messages.lines().find(|line| line.contains("error")).unwrap_or("").rsplit("error").next().unwrap();
        return Err(format!("it does not compile here: {}", error.chars().take(80).collect::<String>()));
    }
    Ok(messages)
}

/// Where [`whole`] leaves a program.
const PROGRAM: &str = "program";

/// Lets `compile` make all crates that a program needs, and then the program, and returns what it says about each. An
/// error says why the program is left out.
fn whole<T>(
    file: &Path,
    revision: &str,
    more: &[String],
    folder: &Path,
    compile: impl Fn(&Path, &[String], &[String]) -> Result<T, String>,
) -> Result<Vec<T>, String> {
    let ask =
        |file: &Path| wished(&wishes(&String::from_utf8_lossy(&std::fs::read(file).unwrap()), revision), revision);
    let mut program = ask(file)?;
    // As Cargo does it. Libraries that are optimized together with the program later come from LLVM.
    let has_lto = program.flags.iter().any(|flag| flag.contains("lto"));
    let more = &[more, &[format!("-Cembed-bitcode={}", if has_lto { "yes" } else { "no" })]].concat()[..];
    let mut all = Vec::new();
    for other in &program.others {
        let (name, other) = other.split_once('=').map_or((None, &other[..]), |(name, other)| (Some(name), other));
        let path = file.with_file_name("auxiliary").join(other);
        if !path.exists() {
            return Err("it wants a crate from another folder".into());
        }
        let own = ask(&path)?;
        if !own.others.is_empty() {
            return Err("it wants a crate that wants others".into());
        }
        let output = ["--crate-type=lib".into(), format!("--out-dir={}", folder.display())];
        all.push(compile(&path, &[&own.flags, more].concat(), &output)?);
        if let Some(name) = name {
            let library = path.file_stem().unwrap().to_str().unwrap().replace('-', "_");
            program.flags.push(format!("--extern={name}={}", folder.join(format!("lib{library}.rlib")).display()));
        }
    }
    let output = [format!("-o{}", folder.join(PROGRAM).display())];
    all.push(compile(file, &[&program.flags, more].concat(), &output)?);
    Ok(all)
}

fn order(file: &Path) -> Order {
    if AT_ONCE.iter().any(|name| file.ends_with(name)) { Order::Open } else { Order::Fixed }
}

/// Compares a program with what the interpreter makes of it. An error says why it is left out.
fn check(file: &Path, revision: &str, more: &[String], folder: &Path) -> Result<Verdict, String> {
    let exports = whole(file, revision, more, folder, |file, flags, output| compiled(file, flags, output, folder))?;
    let mut programs = Vec::new();
    for export in &exports {
        match x::Export::open(export).map_err(x::Flaw::from).and_then(Program::checked) {
            Ok(export) => {
                // A crate that is the same to `rustc` has replaced the file of the one before.
                programs.retain(|other: &Program<'_>| other.export.crate_id != export.export.crate_id);
                programs.push(export);
            }
            Err(flaw) => return Ok(Verdict::Different(format!("an export is wrong: {flaw}"))),
        }
    }
    Ok(compare(&folder.join(PROGRAM), [&BUILT.library, &programs], &[], folder, MANY, order(file)))
}

/// Compares a program that `rustc` makes with the one that has code from Reflex. An error says why it is left out.
fn check_code(file: &Path, revision: &str, more: &[String], folder: &Path) -> Result<Verdict, String> {
    // Both have the same name, because some programs print it.
    let binary = folder.join(PROGRAM);
    let has_tests = Cell::new(false);
    let ran = || {
        // The system would spend a second on each core file.
        let mut program = Command::new("prlimit"); // ubs:ignore - runs what was built above
        program.args(["--core=1", "timeout", "-s", "KILL", "20"]).arg(&binary).env_clear().current_dir(folder);
        // At the same time they would finish in any order.
        program.args(has_tests.get().then_some("--test-threads=1"));
        let done = program.output().unwrap();
        ([done.status.code(), done.status.signal()], written(&done.stdout, &done.stderr, order(file)))
    };
    let rustc = std::env::var_os("RUSTC").unwrap_or("rustc".into()); // ubs:ignore - Cargo's own variable
    whole(file, revision, more, folder, |file, flags, output| {
        // The program is the last one.
        has_tests.set(flags.iter().any(|flag| flag == "--test"));
        compile(Command::new(&rustc), file, flags, output, folder)
    })?;
    let theirs = ran();
    if theirs.0 == [Some(137), None] {
        return Err("the program itself takes too long".into());
    }
    // If there is no new program, the old one must not take its place.
    std::fs::rename(&binary, folder.join("program-of-rustc")).unwrap();

    let messages = whole(file, revision, more, folder, |file, flags, output| {
        let mut igor = Command::new(IGOR);
        igor.env("FRC_IGOR_TIME", "1")
            .env("FRC_IGOR_CODEGEN", std::env::var("FRC_GENERATOR").unwrap_or("sinew".into()));
        compile(igor, file, flags, output, folder)
    });
    let messages = match messages {
        Ok(messages) => messages.concat(),
        Err(why) => return Ok(Verdict::Different(why)),
    };
    let says = messages.lines().filter_map(|line| line.strip_prefix("igor: "));
    if let Some((_, why)) = says.clone().find_map(|line| line.split_once(" llvm because of ")) {
        return Err(format!("LLVM makes the code because of {why}"));
    }
    let count = |before: &str| -> u32 {
        says.clone().filter_map(|line| line.split_once(before)?.1.split([' ', ',']).next()?.parse::<u32>().ok()).sum()
    };
    let (all, left) = (count(" reflex "), count(" us, llvm "));
    println!("{} {revision}: {all} functions, and {left} from LLVM", file.display());
    if all == 0 {
        return Ok(Verdict::Different("no function has code from Reflex".into()));
    }

    let ours = ran();
    if let Some(difference) = difference(&ours.1, &theirs.1) {
        return Ok(Verdict::Different(difference));
    }
    if ours.0 != theirs.0 {
        return Ok(Verdict::Different(format!("exit code and signal {:?} instead of {:?}", ours.0, theirs.0)));
    }
    Ok(Verdict::Same(ours.1))
}

/// All programs that have to run. `FRC_ONLY` is a part of the path of those that are wanted, and `FRC_FLAGS` has more
/// flags for the compiler, such as `-Copt-level=3`.
#[test]
#[ignore = "needs the folder tests/ui of rustc's sources in FRC_UI"]
fn programs_of_rustc() {
    all_of_rustc("rustc", check);
}

/// The same programs, with machine code from Reflex. `FRC_GENERATOR` says which of its generators comes first, as
/// `FRC_IGOR_CODEGEN` does for Igor.
#[test]
#[ignore = "needs the folder tests/ui of rustc's sources in FRC_UI"]
fn reflex_makes_the_same_of_them() {
    all_of_rustc("code", check_code);
}

fn all_of_rustc(name: &str, check: impl Fn(&Path, &str, &[String], &Path) -> Result<Verdict, String> + Sync) {
    let ui = PathBuf::from(std::env::var_os("FRC_UI").expect("FRC_UI names the folder tests/ui"));
    let only = std::env::var("FRC_ONLY").unwrap_or_default();
    let more = std::env::var("FRC_FLAGS").unwrap_or_default();
    let more: Vec<_> = more.split_whitespace().map(str::to_owned).collect();
    let mut files = Vec::new();
    sources(&ui, &mut files);
    files.retain(|file| file.to_str().is_some_and(|name| name.contains(&only)));
    files.sort();
    compare_all(name, &files, |file, folder| {
        let source = String::from_utf8_lossy(&std::fs::read(file).unwrap()).into_owned();
        let name = file.strip_prefix(&ui).unwrap().to_str().unwrap();
        let open = OPEN.iter().find(|(start, _)| name.starts_with(start));
        let revisions = source.lines().find_map(|line| line.strip_prefix("//@")?.trim().strip_prefix("revisions:"));
        let mut revisions = revisions.map_or(vec![""], |names| names.split_whitespace().collect());
        revisions.retain(|revision| wishes(&source, revision).contains(&"run-pass"));
        let compare = |revision| {
            let verdict = match open {
                Some((_, why)) => Err((*why).to_owned()),
                None => check(file, revision, &more, folder),
            };
            (format!("{name} {revision}"), verdict.unwrap_or_else(Verdict::Unknown))
        };
        revisions.into_iter().map(compare).collect()
    });
}

// ------------------------------------------------------------------------------------------- the tests of a project

/// Runs each unit test of a project by itself. Many need files or other things that the interpreter does not know, and
/// are left out. `FRC_ONLY` is a part of the name of those that are wanted, and `FRC_FLAGS` has more flags for cargo,
/// such as `--no-default-features` for a project that would bring an allocator written in C.
#[test]
#[ignore = "builds the project in FRC_CORPUS with its unit tests"]
fn units_of_a_project() {
    let project = PathBuf::from(std::env::var_os("FRC_CORPUS").expect("FRC_CORPUS names the folder of a project"));
    let only = std::env::var("FRC_ONLY").unwrap_or_default();
    let more = std::env::var("FRC_FLAGS").unwrap_or_default();
    let target = Path::new(env!("CARGO_TARGET_TMPDIR")).join("units").join(project.file_name().unwrap());
    let mut build = vec!["test", "--no-run", "--locked", "--workspace", "--bins", "-Zbuild-std=std,panic_unwind,test"];
    build.extend(more.split_whitespace());
    // Cargo refuses to look for a library where there is none.
    let mut parts = Command::new(std::env::var_os("CARGO").unwrap_or("cargo".into())); // ubs:ignore - Cargo's own
    parts.current_dir(&project).args(["metadata", "--no-deps", "--locked", "--format-version=1"]);
    let parts = parts.output().unwrap();
    assert!(parts.status.success(), "{}", String::from_utf8_lossy(&parts.stderr));
    if String::from_utf8(parts.stdout).unwrap().contains("\"kind\":[\"lib\"]") {
        build.push("--lib");
    }
    let messages = cargo(&project, &build, &target);
    let library: Vec<_> = files(&messages, &target).iter().map(|file| open(&export(file))).collect();
    let programs = messages.lines().filter_map(|line| line.split_once("\"executable\":\"")?.1.split('"').next());
    let programs: BTreeSet<_> = programs.map(PathBuf::from).collect();
    let programs: Vec<_> = programs.iter().map(|path| (path, open(&path.with_extension("frcx")))).collect();
    let mut tests = Vec::new();
    for program in &programs {
        let list = Command::new(program.0).args(["--list", "--format=terse"]).env_clear().output().unwrap(); // ubs:ignore
        assert!(list.status.success(), "{}: {}", program.0.display(), String::from_utf8_lossy(&list.stderr));
        let list = String::from_utf8(list.stdout).unwrap();
        tests.extend(list.lines().filter_map(|line| Some((program, line.strip_suffix(": test")?.to_owned()))));
    }
    tests.retain(|(_, test)| test.contains(&only));
    compare_all("units", &tests, |((path, export), test), folder| {
        let exports: [&[_]; 2] = [&library, std::slice::from_ref(export)];
        let args = [test, "--exact", "--test-threads=1"];
        // Some of them search through large texts.
        let limits = Limits { steps: 1 << 31, ..MANY };
        let verdict = match compare(path, exports, &args, folder, limits, Order::Fixed) {
            Verdict::Same(text) if text.contains("; 1 ignored; ") => Verdict::Unknown("it is ignored".into()),
            Verdict::Same(text) if !text.contains("\nrunning 1 test\n") => {
                Verdict::Different(format!("no test: {text}"))
            }
            other => other,
        };
        vec![(format!("{} {test}", path.file_name().unwrap().display()), verdict)]
    });
}

/// Limits for one of many programs that run at the same time.
const MANY: Limits = Limits { memory: 1 << 28, steps: 1 << 28, ..LIMITS };

/// Does this with each of them, on many threads that each have a folder of their own, and says what came out.
fn compare_all<T: Sync>(name: &str, all: &[T], compare: impl Fn(&T, &Path) -> Vec<(String, Verdict)> + Sync) {
    let (next, results) = (AtomicUsize::new(0), Mutex::new(BTreeMap::new()));
    let work = |folder: PathBuf| {
        std::fs::create_dir_all(&folder).unwrap();
        while let Some(one) = all.get(next.fetch_add(1, Ordering::Relaxed)) {
            let verdicts = compare(one, &folder);
            results.lock().unwrap().extend(verdicts);
        }
    };
    let threads = std::thread::available_parallelism().unwrap().get() / 2;
    std::thread::scope(|scope| {
        for n in 0..threads.min(32) {
            let (work, folder) = (&work, Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("{name}-{n}")));
            scope.spawn(move || work(folder));
        }
    });
    let results = results.into_inner().unwrap();
    let mut left_out: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    let (mut same, mut different) = (0, 0);
    for (name, verdict) in &results {
        match verdict {
            Verdict::Same(_) => same += 1,
            Verdict::Unknown(why) => left_out.entry(why).or_default().push(name),
            Verdict::Different(what) => {
                different += 1;
                println!("DIFFERENT {name}: {}", what.lines().take(8).collect::<Vec<_>>().join("\n    "));
            }
        }
    }
    let mut left_out: Vec<_> = left_out.into_iter().collect();
    left_out.sort_by_key(|(_, files)| std::cmp::Reverse(files.len()));
    for (why, files) in &left_out {
        println!("LEFT OUT {:>5} {why}: {}", files.len(), files[0]);
    }
    let left_out: usize = left_out.iter().map(|(_, files)| files.len()).sum();
    println!("{} programs: {same} do the same, {different} do not, {left_out} left out", results.len());
    assert!(same > 0 && different == 0);
}
