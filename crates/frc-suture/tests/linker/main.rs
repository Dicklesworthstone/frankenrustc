//! `frc-ld` against `ld.lld` of the pinned toolchain, and programs that it linked for `rustc`.

#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

#[allow(dead_code)]
#[path = "../chain/mod.rs"]
mod chain;
#[path = "../tools/mod.rs"]
mod tools;

use chain::Random;
use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsStr;
use std::fmt::Write as _;
use std::fs;
use std::ops::Range;
use std::os::unix::fs::PermissionsExt;
use std::os::unix::process::ExitStatusExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use tools::{folder, run, rustc, tool};

const OURS: &str = env!("CARGO_BIN_EXE_frc-ld");

/// How many names the generated files share, and how many of these files there are.
const NAMES: usize = 10;
const FILES: usize = 30;

const TARGET: &str = "target triple = \"x86_64-unknown-linux-gnu\"\n";

/// A file that defines some of the names, and needs others. The length of each definition tells which file it is in.
fn generate(random: &mut Random, file: usize) -> String {
    let mut ir = String::from(TARGET);
    let mut needed = Vec::new();
    for name in 0..NAMES {
        let len = 1 + file * 100 + name;
        let line = match random.below(100) {
            0..8 => format!("@s{name} = global [{len} x i8] zeroinitializer"),
            8..16 => format!("@s{name} = weak global [{len} x i8] zeroinitializer"),
            16..20 => format!("$s{name} = comdat any\n@s{name} = weak_odr global [{len} x i8] zeroinitializer, comdat"),
            20..22 => format!("@s{name} = hidden global [{len} x i8] zeroinitializer"),
            22..24 => format!("@s{name} = protected global [{len} x i8] zeroinitializer"),
            kind @ 24..42 => {
                needed.push(name);
                match kind {
                    24..34 => format!("@s{name} = external global i8"),
                    34..40 => format!("@s{name} = extern_weak global i8"),
                    40 => format!("@s{name} = external hidden global i8"),
                    _ => format!("@s{name} = extern_weak hidden global i8"),
                }
            }
            _ => continue,
        };
        writeln!(ir, "{line}").unwrap();
    }
    let list: Vec<String> = needed.iter().map(|name| format!("ptr @s{name}")).collect();
    writeln!(ir, "@refs{file} = global [{} x ptr] [{}]", list.len(), list.join(", ")).unwrap();
    ir
}

fn compile(folder: &Path, name: &str, ir: &str) -> PathBuf {
    compile_with(&[], folder, name, ir)
}

fn compile_with(more: &[&str], folder: &Path, name: &str, ir: &str) -> PathBuf {
    let (from, to) = (folder.join(format!("{name}.ll")), folder.join(format!("{name}.o")));
    fs::write(&from, ir).unwrap();
    let options = ["-filetype=obj", "-relocation-model=pic", "-data-sections", "-function-sections", "-o"];
    let mut args: Vec<&OsStr> = more.iter().chain(&options).map(OsStr::new).collect();
    args.extend([to.as_os_str(), from.as_os_str()]);
    run(&tool("llc"), &args);
    to
}

/// The names in a program: those that it defines, with their kinds and lengths, those for the loader, with their
/// versions, and the libraries that it needs.
type Names = (BTreeMap<String, String>, BTreeSet<String>, String);

fn names(program: &Path) -> Names {
    let nm = tool("llvm-nm");
    let all = run(&nm, &["-f".as_ref(), "posix".as_ref(), program.as_ref()]);
    let mut defined = BTreeMap::new();
    for line in all.lines() {
        let words: Vec<&str> = line.split(' ').collect();
        if let [name, kind, _, len, ..] = words[..]
            && name.starts_with('s')
            && !matches!(kind, "U" | "w" | "v")
        {
            let old = defined.insert(name.to_owned(), format!("{kind} {len}"));
            assert_eq!(old, None, "{name} is there twice");
        }
    }
    let of_loader = run(&nm, &["-D".as_ref(), "-f".as_ref(), "posix".as_ref(), program.as_ref()]);
    let of_loader = of_loader.lines().map(|line| line.split(' ').take(2).collect::<Vec<_>>().join(" ")).collect();
    let needed = run(&tool("llvm-readobj"), &["--needed-libs".as_ref(), program.as_ref()]);
    let needed = needed.split_once("NeededLibraries").unwrap().1.to_owned();
    (defined, of_loader, needed)
}

/// The problems that `ld.lld` reports: what kind it is, the name, and the lines about it.
fn problems(errors: &str) -> Vec<(&'static str, String, String)> {
    let parts = errors.split("error: ").skip(1);
    let kinds = [
        ("twice", "duplicate symbol: "),
        ("undefined", "undefined symbol: "),
        ("undefined", "undefined hidden symbol: "),
        ("undefined", "undefined protected symbol: "),
        // What a library needs.
        ("undefined", "undefined reference: "),
        ("hidden", "non-exported symbol '"),
    ];
    let problem = |part: &str| {
        let (kind, rest) = kinds.iter().find_map(|(kind, start)| Some((*kind, part.strip_prefix(start)?)))?;
        Some((kind, rest.split(['\n', '\'']).next()?.to_owned(), rest.to_owned()))
    };
    parts.filter_map(problem).collect()
}

/// Which result both linkers came to: a program, or an error. Nothing if they differ.
fn agree(theirs: &Result<Names, String>, ours: &Result<Names, String>) -> Option<&'static str> {
    let (errors, error) = match (theirs, ours) {
        (Ok(theirs), Ok(ours)) => return (theirs == ours).then_some("linked"),
        (Err(errors), Err(error)) => (errors, error),
        _ => return None,
    };
    // We stop at the first problem, which must be one of theirs.
    let kinds = [("is defined twice", "twice"), ("is hidden", "hidden"), ("nobody defines", "undefined")];
    let (_, kind) = *kinds.iter().find(|(text, _)| error.contains(text))?;
    let name = error.split('`').nth(1)?;
    // Both files, if there are two. What we call `a.a(b.o)` is `b.o:(section) in archive a.a` there.
    let files = if kind == "twice" { error.split_once(" in ")?.1.trim() } else { "" };
    let names_all = |lines: &str| {
        files.split(" and in ").filter_map(|file| Path::new(file).file_name()?.to_str()).all(|file| {
            match file.strip_suffix(')').and_then(|file| file.split_once('(')) {
                Some((archive, member)) => {
                    let (archive, member) = (format!("/{archive}"), format!(" {member}:("));
                    lines.lines().any(|line| line.contains(&member) && line.ends_with(&archive))
                }
                None => lines.contains(&format!("/{file}:(")),
            }
        })
    };
    // Of a name that three files define, they report two pairs.
    let is_theirs = |(one, its, lines): &(&str, String, String)| *one == kind && its == name && names_all(lines);
    // With `--gc-sections`, a hidden definition that no object needs is gone by the time that they ask what the libraries
    // need. Then all that they say is that this library needs something that is not there.
    let library = error.split_once(", and ").and_then(|(_, rest)| rest.trim_end().strip_suffix(" needs it"));
    let is_gone = |(one, its, lines): &(&str, String, String)| {
        let by = |library: &str| lines.contains(&format!(">>> referenced by {library} (disallowed by"));
        (kind, *one) == ("hidden", "undefined") && its == name && library.is_some_and(by)
    };
    problems(errors).iter().any(|one| is_theirs(one) || is_gone(one)).then_some(kind)
}

/// A name that a file hides and a library needs. `ld.lld` has two ways to say so.
#[test]
fn a_hidden_name_that_a_library_needs() {
    let hidden =
        Err("rust-lld: error: non-exported symbol 's1' in '/t/f9.o' is referenced by DSO '/t/lib4.so'\n".into());
    let gone = Err("rust-lld: error: undefined reference: s1\n>>> referenced by /t/lib4.so (disallowed by \
                    --no-allow-shlib-undefined)\n"
        .into());
    let ours =
        |name, library| Err(format!("frc-ld: error: `{name}` is hidden in /t/f9.o, and /t/{library} needs it\n"));
    for theirs in [&hidden, &gone] {
        assert_eq!(agree(theirs, &ours("s1", "lib4.so")), Some("hidden"));
        assert_eq!(agree(theirs, &ours("s2", "lib4.so")), None);
    }
    assert_eq!(agree(&gone, &ours("s1", "lib5.so")), None);
    let undefined = Err("frc-ld: error: nobody defines `s1`, which /t/lib4.so needs\n".into());
    assert_eq!(agree(&hidden, &undefined), None);
}

/// Both files of a problem have to be those of one that `ld.lld` reports, but not of its first one with that name.
#[test]
fn a_name_that_three_files_define() {
    let pair = |one: &str, other: &str| {
        format!(
            "rust-lld: error: duplicate symbol: s9\n>>> defined at x\n>>>  {one}\n>>> defined at y\n>>>  {other}\n\n"
        )
    };
    let (first, second, third) =
        ("f11.o:(s9) in archive /t/a10.a", "/t/f24.o:(.bss.s9+0x0)", "f13.o:(s9) in archive /t/a10.a");
    let theirs = Err(pair(first, second) + &pair(first, third));
    let ours = |one, other| Err(format!("frc-ld: error: `s9` is defined twice: in /t/{one} and in /t/{other}\n"));
    for (one, other, expected) in [
        ("a10.a(f11.o)", "f24.o", Some("twice")),
        ("a10.a(f11.o)", "a10.a(f13.o)", Some("twice")),
        ("f24.o", "a10.a(f13.o)", None),
        ("a10.a(f11.o)", "a11.a(f13.o)", None),
        ("a10.a(f11.o)", "f25.o", None),
    ] {
        assert_eq!(agree(&theirs, &ours(one, other)), expected, "{one} {other}");
    }
}

/// Compiles the files, and makes archives of those with the given numbers.
fn prepare(folder: &Path, texts: &[String], members: &[Range<usize>]) -> (Vec<PathBuf>, Vec<PathBuf>) {
    let objects: Vec<PathBuf> =
        texts.iter().enumerate().map(|(n, text)| compile(folder, &format!("f{n}"), text)).collect();
    let archive = |(n, members): (usize, &Range<usize>)| {
        let archive = folder.join(format!("a{n}.a"));
        // Replaces what an earlier run left.
        fs::write(&archive, "!<arch>\n").unwrap();
        let mut args: Vec<&OsStr> = vec!["rcs".as_ref(), archive.as_ref()];
        args.extend(objects[members.clone()].iter().map(|member| member.as_os_str()));
        run(&tool("llvm-ar"), &args);
        archive
    };
    let archives = members.iter().enumerate().map(archive).collect();
    (objects, archives)
}

/// The oracle for the choice of definitions: 200 links of generated files, in random orders. It has to notice mistakes
/// that a linker could make, so each link is repeated with inputs that lead ours to one of them.
#[test]
fn the_same_definitions_as_lld() {
    let place = folder("linker/orders");
    let seed = std::env::var("FRC_SEED").map_or(0x5eed, |seed| seed.parse().unwrap());
    let count = std::env::var("FRC_ROUNDS").map_or(200, |rounds| rounds.parse().unwrap());
    let mut random = Random(seed);
    let lld = tool("rust-lld");
    let start = compile(&place, "start", &format!("{TARGET}define void @_start() {{\n ret void\n}}\n"));
    let texts: Vec<String> = (0..FILES).map(|n| generate(&mut random, n)).collect();
    // Archives with one to four of them, and libraries of one each.
    let members: Vec<Range<usize>> = (0..12)
        .map(|_| {
            let first = random.below(FILES - 4);
            first..first + 1 + random.below(4)
        })
        .collect();
    let (objects, archives) = prepare(&place, &texts, &members);
    let strong = folder("linker/orders/strong");
    let without_weak: Vec<String> = texts.iter().map(|text| text.replace(" = weak global", " = global")).collect();
    prepare(&strong, &without_weak, &members);
    // A library cannot need a hidden name that it does not have.
    let complete: Vec<&PathBuf> = objects
        .iter()
        .zip(&texts)
        .filter(|(_, text)| !text.contains("external hidden"))
        .map(|(file, _)| file)
        .collect();
    let libraries: Vec<PathBuf> = (0..8)
        .map(|n| {
            let (library, script) = (place.join(format!("lib{n}.so")), place.join(format!("lib{n}.map")));
            fs::write(&script, format!("V{n} {{ global: s*; local: *; }};")).unwrap();
            let name = format!("lib{n}.so");
            let mut args: Vec<&OsStr> =
                ["-flavor", "gnu", "-shared", "-soname", &name, "--version-script"].map(AsRef::as_ref).to_vec();
            let object = complete[random.below(complete.len())];
            args.extend([script.as_os_str(), "-o".as_ref(), library.as_ref(), object.as_ref()]);
            run(&lld, &args);
            library
        })
        .collect();

    type Change<'a> = &'a dyn Fn(&[PathBuf]) -> Vec<PathBuf>;
    let without = |option: &'static str| {
        move |args: &[PathBuf]| args.iter().filter(|arg| !arg.to_string_lossy().starts_with(option)).cloned().collect()
    };
    let mistakes: [(&str, Change<'_>); 6] = [
        ("reads files in another order", &|args| args.iter().rev().cloned().collect()),
        ("takes weak definitions for strong ones", &|args| {
            let other = |arg: &PathBuf| Some(strong.join(arg.file_name()?)).filter(|other| other.exists());
            args.iter().map(|arg| other(arg).unwrap_or_else(|| arg.clone())).collect()
        }),
        ("keeps what nobody needs", &without("--gc-sections")),
        ("needs every library", &without("--as-needed")),
        ("forgets the names to keep", &without("--undefined=")),
        ("does not look at libraries", &|args| [args, &["--allow-shlib-undefined".into()]].concat()),
    ];
    let mut noticed = [0; 6];

    let (theirs, ours) = (place.join("theirs"), place.join("ours"));
    let mut outcomes: BTreeMap<&str, u32> = BTreeMap::new();
    for round in 0..count {
        let mut args: Vec<PathBuf> = Vec::new();
        for _ in 0..2 + random.below(7) {
            match random.below(10) {
                0..3 => args.push(objects[random.below(FILES)].clone()),
                3..7 => args.push(archives[random.below(archives.len())].clone()),
                7 => args.push("--as-needed".into()),
                _ => args.push(libraries[random.below(libraries.len())].clone()),
            }
        }
        // The same object twice is an error that says little.
        let mut seen = BTreeSet::new();
        args.retain(|arg| arg.starts_with("--as-needed") || seen.insert(arg.clone()));
        args.insert(random.below(args.len() + 1), start.clone());
        if random.below(2) == 0 {
            args.push("--allow-shlib-undefined".into());
        }
        if random.below(3) == 0 {
            // Hardly anything needs anything here, so what stays is what the linker has to keep.
            args.push("--gc-sections".into());
        }
        if random.below(3) == 0 {
            args.push(format!("--undefined=s{}", random.below(NAMES)).into());
        }
        let link = |program: &Path, first: &[&str], output: &Path, args: &[PathBuf]| {
            let mut command = Command::new(program); // ubs:ignore - only names from this file get here
            command.args(first).args(["-pie", "-dynamic-linker", "/lib64/ld-linux-x86-64.so.2"]);
            command.arg("-o").arg(output).args(args).env("FRC_LD_OTHER", "");
            let Output { status, stderr, .. } = command.output().unwrap();
            if status.success() { Ok(names(output)) } else { Err(String::from_utf8_lossy(&stderr).into_owned()) }
        };
        let wanted = link(&lld, &["-flavor", "gnu", "--error-limit=0"], &theirs, &args);
        let found = link(Path::new(OURS), &[], &ours, &args);
        let outcome = agree(&wanted, &found).unwrap_or_else(|| {
            let line = args.iter().map(|arg| arg.file_name().unwrap().to_string_lossy()).collect::<Vec<_>>().join(" ");
            panic!("round {round} of seed {seed}: {line}\nlld: {wanted:#?}\nfrc-ld: {found:#?}");
        });
        *outcomes.entry(outcome).or_default() += 1;
        for ((_, change), noticed) in mistakes.iter().zip(&mut noticed) {
            let changed = link(Path::new(OURS), &[], &ours, &change(&args));
            *noticed += u32::from(agree(&wanted, &changed).is_none());
        }
    }
    println!("{outcomes:?}");
    for ((mistake, _), noticed) in mistakes.iter().zip(noticed) {
        println!("a linker that {mistake} is noticed in {noticed} of {count} links");
        assert!(count < 200 || noticed > 0, "{mistake}");
    }
    // If nearly all were errors, little would have been compared.
    let has_all = ["linked", "twice", "undefined"].iter().all(|outcome| outcomes.contains_key(outcome));
    assert!(count < 200 || has_all && outcomes["linked"] >= count / 4, "{outcomes:?}");
}

/// The option for the C compiler that makes it find our linker in this folder, under the name `ld`.
fn place_linker(folder: &Path) -> String {
    let linker = folder.join("ld");
    match std::os::unix::fs::symlink(OURS, &linker) {
        Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => {
            assert_eq!(fs::read_link(&linker).unwrap(), Path::new(OURS), "a link from another build");
        }
        result => result.unwrap(),
    }
    let place = format!("-B{}", folder.display());
    let used = run(Path::new("cc"), &[place.as_ref(), "-print-prog-name=ld".as_ref()]);
    assert_eq!(used.trim(), linker.to_str().unwrap(), "the C compiler takes another linker");
    place
}

/// `rustc` for one of the programs, with a C compiler that uses our linker. No other linker does what ours cannot do.
fn compiler(folder: &Path, name: &str) -> Command {
    let place = place_linker(folder);
    let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/linker/programs").join(format!("{name}.rs"));
    let mut command = Command::new(rustc());
    command.args(["--edition=2024", "-Clinker-features=-lld"]).arg(format!("-Clink-arg={place}")).arg(source);
    command.env("FRC_LD_OTHER", "").env_remove("FRC_LD_LOG");
    command
}

/// Compiles and links one of the programs.
fn build(name: &str, variant: &str, options: &[&str]) -> Result<PathBuf, String> {
    let folder = folder(&format!("linker/{name}-{variant}"));
    let program = folder.join(name);
    let out = compiler(&folder, name).args(options).arg("-o").arg(&program).output().unwrap();
    if !out.status.success() {
        return Err(String::from_utf8_lossy(&out.stderr).into_owned());
    }
    // LLVM reads all of it, and has nothing to complain about.
    let out = Command::new(tool("llvm-readobj")).args(["--all", "--unwind"]).arg(&program).output().unwrap();
    assert!(out.status.success() && out.stderr.is_empty(), "{}", String::from_utf8_lossy(&out.stderr));
    Ok(program)
}

const VARIANTS: [(&str, &[&str]); 3] = [
    ("debug", &["-Cdebuginfo=2"]),
    ("release", &["-Copt-level=3", "-Cstrip=debuginfo"]),
    ("stripped", &["-Copt-level=3", "-Cstrip=symbols", "-Ccodegen-units=1"]),
];

#[test]
fn programs_run() {
    for (variant, options) in VARIANTS {
        let program = build("hello", variant, options).unwrap();
        let out = Command::new(&program).env("RUST_BACKTRACE", "1").output().unwrap(); // ubs:ignore[rust.security.command-executable]
        let (printed, errors) = (String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        assert_eq!(out.status.code(), Some(42), "{variant}: {errors}");
        assert_eq!(printed, "hello 6\ndropped a thread's local\ndropped while unwinding\n", "{variant}");
        assert!(errors.contains("on purpose"), "{variant}: {errors}");
        // The trace has names from the table of symbols, and lines from the debug information.
        assert_eq!(errors.contains("hello::main"), variant != "stripped", "{variant}: {errors}");
        assert_eq!(errors.contains("hello.rs:28:9\n"), variant == "debug", "{variant}: {errors}");
    }
}

#[test]
fn constructors_and_destructors_run_in_order() {
    for (variant, options) in VARIANTS {
        let program = build("order", variant, options).unwrap();
        let out = Command::new(&program).output().unwrap(); // ubs:ignore[rust.security.command-executable]
        assert!(out.status.success(), "{variant}: {:?}", out.status);
        assert_eq!(String::from_utf8_lossy(&out.stdout), "early\nbefore\nmain\nlocal\nafter\n", "{variant}");
        // The addresses in constants cannot be written once the loader is done.
        let out = Command::new(&program).arg("write").output().unwrap(); // ubs:ignore[rust.security.command-executable]
        assert_eq!(out.status.signal(), Some(11), "{variant}");
    }
}

#[test]
fn sections_are_found_by_their_names() {
    for (variant, options) in VARIANTS {
        let program = build("sections", variant, options).unwrap();
        let out = Command::new(&program).output().unwrap(); // ubs:ignore[rust.security.command-executable]
        assert_eq!(String::from_utf8_lossy(&out.stdout), "2 numbers, 42\nnothing: true\n", "{variant}");
        // Both notes are read, although their paddings differ.
        let notes = run(&tool("llvm-readobj"), &["--notes".as_ref(), program.as_ref()]);
        assert!(notes.contains("Owner: frc") && notes.contains("Build ID: "), "{variant}: {notes}");
    }
    let error = build("sections", "strong", &["--cfg=strong"]).unwrap_err();
    assert!(error.contains("nobody defines `__start_nothing`"), "{error}");
}

/// The bytes depend on the input alone. And a function that nobody needs is not there.
#[test]
fn a_link_can_be_repeated() {
    let program = build("hello", "again", &["-Copt-level=3", "-Clink-arg=-Wl,--threads=1"]).unwrap();
    let first = fs::read(&program).unwrap();
    for threads in ["--threads=2", "--threads=7", "--build-id"] {
        let again = build("hello", "again", &["-Copt-level=3", &format!("-Clink-arg=-Wl,{threads}")]).unwrap();
        assert_eq!(first, fs::read(again).unwrap(), "{threads}");
    }
    let notes = run(&tool("llvm-readobj"), &["--notes".as_ref(), program.as_ref()]);
    let identifier = notes.lines().find_map(|line| line.trim().strip_prefix("Build ID: ")).expect("a build identifier");
    assert_eq!(identifier.len(), 40);
    assert!(identifier.bytes().any(|digit| digit != b'0'));

    let whole = ["-Copt-level=3", "-Clink-dead-code"];
    let whole = build("hello", "whole", &whole).unwrap();
    let symbols = |program: &Path| run(&tool("llvm-nm"), &[program.as_ref()]);
    assert!(symbols(&whole).contains("TcpListener"));
    assert!(!symbols(&program).contains("TcpListener"));
}

/// Who linked and why is in the log. The programs and the macro work.
#[test]
fn another_linker_does_what_ours_cannot() {
    let folder = folder("linker/other");
    let (log, script) = (folder.join("log"), folder.join("more.ld"));
    fs::write(&script, "SECTIONS { .more : { BYTE(7) } } INSERT AFTER .data;").unwrap();
    // Ours is the first `ld` in `PATH`, and must not take itself for another one.
    let old = std::env::var_os("PATH").unwrap();
    let paths = std::env::join_paths(std::iter::once(folder.clone()).chain(std::env::split_paths(&old))).unwrap();
    let link = |name: &str, output: &str, options: &[String]| {
        fs::write(&log, "").unwrap();
        let mut command = compiler(&folder, name);
        command.env_remove("FRC_LD_OTHER").env("PATH", &paths).env("FRC_LD_LOG", &log);
        let out = command.args(options).arg("-o").arg(folder.join(output)).output().unwrap();
        let log = fs::read_to_string(&log).unwrap();
        println!("{name} {options:?}: {log}");
        let [who, time, program, why] = log.strip_suffix('\n').unwrap().split('\t').collect::<Vec<_>>()[..] else {
            panic!("not one line with four parts: {log}");
        };
        assert!(time.parse::<f64>().unwrap() > 0.0 && Path::new(program).starts_with(&folder), "{log}");
        assert_eq!(who == "frc-ld", why == "\"\"", "{log}");
        (out.status.success(), who.to_owned(), why.to_owned())
    };
    let exit_code = |program: &str| Command::new(folder.join(program)).output().unwrap().status.code(); // ubs:ignore[rust.security.command-executable]

    let (is_linked, who, _) = link("hello", "plain", &[]);
    assert!(is_linked && who == "frc-ld", "{who}");
    for (output, option, part) in [
        ("option", "--wrap=nothing".to_owned(), "`--wrap=nothing`"),
        ("script", format!("-T,{}", script.display()), "`-T`"),
    ] {
        let (is_linked, who, why) = link("hello", output, &[format!("-Clink-arg=-Wl,{option}")]);
        assert!(is_linked && Path::new(&who).ends_with("ld") && why.contains(part), "{who}: {why}");
        assert_eq!(exit_code(output), Some(42), "{output}");
        let mode = |program: &str| fs::metadata(folder.join(program)).unwrap().permissions().mode();
        assert_eq!(mode("plain"), mode(output), "others may do the same with the programs of both linkers");
    }
    let sections = run(&tool("llvm-readobj"), &["--sections".as_ref(), folder.join("script").as_ref()]);
    assert!(sections.contains("Name: .more "), "the script had no effect: {sections}");

    // `rustc` opens the macro while it runs, and reads what it says about itself from a section.
    let (is_linked, who, why) = link("answers", "libanswers.so", &["--crate-type=proc-macro".to_owned()]);
    assert!(is_linked && who == "frc-ld", "{who}: {why}");
    let library = format!("--extern=answers={}", folder.join("libanswers.so").display());
    let (is_linked, who, _) = link("question", "question", &[library]);
    assert!(is_linked && who == "frc-ld", "{who}");
    assert_eq!(exit_code("question"), Some(42));

    // What is wrong stays wrong.
    let (is_linked, who, why) = link("missing", "missing", &[]);
    assert!(!is_linked && who != "frc-ld" && why.contains("nobody defines `nowhere`"), "{who}: {why}");
}

/// A library with a name of each kind. Every number has a digit of its own in the sum.
const LIBRARY: &str = "
@shown = global i32 1
@replaced = global i32 2
@guarded = protected global i32 3
@unlisted = global i32 4
@pointers = internal global [3 x ptr] [ptr @replaced, ptr @unlisted, ptr @twice]
@counter = thread_local global i32 5
@fixed = internal thread_local(initialexec) global i32 6
@near = internal thread_local(localdynamic) global i32 7
@next = internal thread_local(localdynamic) global i32 8
@absent = extern_weak global i32
@from_program = external global i32

define i32 @twice(i32 %x) noinline {
  %y = mul i32 %x, 2
  ret i32 %y
}
define i32 @unlisted_function(i32 %x) noinline {
  %y = add i32 %x, 0
  ret i32 %y
}
define i32 @kept_away() { ret i32 0 }

define i64 @sum() {
  %a = load volatile i32, ptr @shown
  %b = load volatile i32, ptr @replaced
  %c = load volatile i32, ptr @guarded
  %d = load volatile i32, ptr @unlisted
  %counter = call ptr @llvm.threadlocal.address.p0(ptr @counter)
  %e = load volatile i32, ptr %counter
  %fixed = call ptr @llvm.threadlocal.address.p0(ptr @fixed)
  %f = load volatile i32, ptr %fixed
  %near = call ptr @llvm.threadlocal.address.p0(ptr @near)
  %g = load volatile i32, ptr %near
  %next = call ptr @llvm.threadlocal.address.p0(ptr @next)
  %h = load volatile i32, ptr %next
  %i = load volatile i32, ptr @from_program
  %j = call i32 @twice(i32 1)
  %k = call i32 @unlisted_function(i32 3)
  %there = icmp ne ptr @absent, null
  %l = zext i1 %there to i32
  %place = load volatile ptr, ptr @pointers
  %m = load volatile i32, ptr %place
  %s0 = call i64 @digit(i64 0, i32 %a)
  %s1 = call i64 @digit(i64 %s0, i32 %b)
  %s2 = call i64 @digit(i64 %s1, i32 %c)
  %s3 = call i64 @digit(i64 %s2, i32 %d)
  %s4 = call i64 @digit(i64 %s3, i32 %e)
  %s5 = call i64 @digit(i64 %s4, i32 %f)
  %s6 = call i64 @digit(i64 %s5, i32 %g)
  %s7 = call i64 @digit(i64 %s6, i32 %h)
  %s8 = call i64 @digit(i64 %s7, i32 %i)
  %s9 = call i64 @digit(i64 %s8, i32 %j)
  %s10 = call i64 @digit(i64 %s9, i32 %k)
  %s11 = call i64 @digit(i64 %s10, i32 %l)
  %s12 = call i64 @digit(i64 %s11, i32 %m)
  ret i64 %s12
}
define internal i64 @digit(i64 %sum, i32 %x) noinline {
  %ten = mul i64 %sum, 10
  %wide = zext i32 %x to i64
  %new = add i64 %ten, %wide
  ret i64 %new
}
declare ptr @llvm.threadlocal.address.p0(ptr)
";

/// Prints the sum twice, and changes variables of the library in between. It has two of its names itself.
const USER: &str = "
@format = private constant [8 x i8] c\"%013ld\\0A\\00\"
@from_program = global i32 9
@replaced = global i32 6
@shown = external global i32
@guarded = external global i32
@counter = external thread_local global i32
define i32 @twice(i32 %x) { ret i32 4 }
declare i64 @sum()
declare i32 @printf(ptr, ...)
declare ptr @llvm.threadlocal.address.p0(ptr)

define i32 @main() {
  %first = call i64 @sum()
  call i32 (ptr, ...) @printf(ptr @format, i64 %first)
  store i32 7, ptr @shown
  store i32 8, ptr @guarded
  %counter = call ptr @llvm.threadlocal.address.p0(ptr @counter)
  store i32 9, ptr %counter
  %second = call i64 @sum()
  call i32 (ptr, ...) @printf(ptr @format, i64 %second)
  ret i32 0
}
";

const LISTED: [&str; 7] = ["shown", "replaced", "guarded", "counter", "twice", "sum", "from_nobody"];

/// The same library from both linkers, under a program that has some of its names too. And from `ld.lld` with an option
/// that makes a library take its own names first, which has to be noticed.
#[test]
fn libraries_are_like_those_of_lld() {
    let place = folder("linker/library");
    let library = compile(&place, "library", &format!("{TARGET}{LIBRARY}"));
    let user = compile(&place, "user", &format!("{TARGET}{USER}"));
    let list = |names: &[&str]| {
        let names: String = names.iter().map(|name| format!("    {name};\n")).collect();
        format!("{{\n  global:\n{names}\n  local:\n    *;\n}};\n")
    };
    let (script, wrong) = (place.join("list"), place.join("wrong"));
    fs::write(&script, list(&LISTED[..6])).unwrap();
    fs::write(&wrong, list(&LISTED)).unwrap();

    let lld = tool("rust-lld");
    let link = |program: &Path, first: &[&str], folder_name: &str, options: &[&str]| {
        let output = folder(&format!("linker/library/{folder_name}")).join("libshown.so");
        let mut command = Command::new(program); // ubs:ignore - only names from this file get here
        command.args(first).args(["-shared", "-z", "now", "--hash-style=gnu", "--gc-sections"]).args(options);
        command.arg("-o").arg(&output).arg(&library).env("FRC_LD_OTHER", "");
        let Output { status, stderr, .. } = command.output().unwrap();
        if status.success() { Ok(output) } else { Err(String::from_utf8_lossy(&stderr).into_owned()) }
    };
    let gnu = ["-flavor", "gnu"];
    let listed = format!("--version-script={}", script.display());
    let listed = ["-soname=libshown.so", &listed];
    let theirs = link(&lld, &gnu, "theirs", &listed).unwrap();
    let ours = link(Path::new(OURS), &[], "ours", &listed).unwrap();

    // What others see and need, and what debuggers see, with its kind and length but without the address.
    let nm = |library: &Path, table: &str| {
        let text = run(&tool("llvm-nm"), &[table.as_ref(), "-f".as_ref(), "posix".as_ref(), library.as_ref()]);
        let line = |line: &str| {
            let words: Vec<&str> = line.split(' ').collect();
            [words[0], words[1], words.get(3).copied().unwrap_or("")].join(" ")
        };
        text.lines().map(line).filter(|line| !line.starts_with('_')).collect::<BTreeSet<String>>()
    };
    assert_eq!(nm(&ours, "-D"), nm(&theirs, "-D"));
    assert_eq!(nm(&ours, "--defined-only"), nm(&theirs, "--defined-only"));
    let is_there = |name: &str| nm(&ours, "--defined-only").iter().any(|line| line.starts_with(name));
    assert!(is_there("unlisted_function ") && !is_there("kept_away "));
    let head = |library: &Path| run(&tool("llvm-readobj"), &["--dynamic-table".as_ref(), library.as_ref()]);
    for part in ["Library soname: [libshown.so]", "STATIC_TLS", "BIND_NOW"] {
        assert!(head(&theirs).contains(part) && head(&ours).contains(part), "{part}: {}", head(&ours));
    }
    // The loader does not open programs as libraries.
    assert!(!head(&ours).contains("PIE"), "{}", head(&ours));

    let program = place.join("user");
    let args: [&OsStr; 4] = [user.as_ref(), theirs.as_ref(), "-o".as_ref(), program.as_ref()];
    run(Path::new("cc"), &args);
    let prints = |library: &Path| {
        let out = Command::new(&program).env("LD_LIBRARY_PATH", library.parent().unwrap()).output().unwrap(); // ubs:ignore[rust.security.command-executable]
        assert!(out.status.success(), "{}: {}", library.display(), String::from_utf8_lossy(&out.stderr));
        String::from_utf8_lossy(&out.stdout).into_owned()
    };
    let wanted = "1634567894306\n7684967894306\n";
    assert_eq!((prints(&theirs), prints(&ours)), (wanted.to_owned(), wanted.to_owned()));
    let selfish = link(&lld, &gnu, "selfish", &[&listed[..], &["-Bsymbolic"]].concat()).unwrap();
    assert_ne!(prints(&selfish), wanted);

    // Without a list, others see everything that is not hidden. Without a name, the loader gets the path.
    let theirs = link(&lld, &gnu, "their-all", &[]).unwrap();
    let ours = link(Path::new(OURS), &[], "our-all", &[]).unwrap();
    assert_eq!(nm(&ours, "-D"), nm(&theirs, "-D"));
    let hello = build(
        "hello",
        "library",
        &[&format!("-Clink-arg=-Wl,--no-as-needed,--allow-shlib-undefined,{}", ours.display())],
    )
    .unwrap();
    let needed = run(&tool("llvm-readobj"), &["--needed-libs".as_ref(), hello.as_ref()]);
    assert!(needed.lines().any(|line| line.trim() == ours.to_str().unwrap()), "{needed}");

    // A name on the list that nobody has.
    let wrong = format!("--version-script={}", wrong.display());
    let both: [(&Path, &[&str]); 2] = [(&lld, &gnu), (Path::new(OURS), &[])];
    for (program, first) in both {
        let error = link(program, first, "refused", &[&wrong]).unwrap_err();
        assert!(error.contains("from_nobody"), "{}: {error}", program.display());
    }
}

/// Has thread-local variables itself, and changes one of the library before it asks for the sum.
const USER_OF_THREADS: &str = "
@format = private constant [13 x i8] c\"%013ld %d%d\\0A\\00\"
@from_program = global i32 9
@first = thread_local global i32 6
@second = internal thread_local(localdynamic) global i32 7
@third = internal thread_local(localdynamic) global i32 1
@counter = external thread_local global i32
declare i64 @sum()
declare i32 @printf(ptr, ...)
declare ptr @llvm.threadlocal.address.p0(ptr)

define i32 @main() {
  %counter = call ptr @llvm.threadlocal.address.p0(ptr @counter)
  %old = load volatile i32, ptr %counter
  store volatile i32 2, ptr %counter
  %sum = call i64 @sum()
  %first = call ptr @llvm.threadlocal.address.p0(ptr @first)
  %a = load volatile i32, ptr %first
  %second = call ptr @llvm.threadlocal.address.p0(ptr @second)
  %b = load volatile i32, ptr %second
  %third = call ptr @llvm.threadlocal.address.p0(ptr @third)
  %c = load volatile i32, ptr %third
  %ab = add i32 %a, %b
  %abc = add i32 %ab, %c
  call i32 (ptr, ...) @printf(ptr @format, i64 %sum, i32 %old, i32 %abc)
  ret i32 0
}
";

/// Functions that the loader chooses say where thread-local variables are (TLSDESC). Our code generator asks for them in
/// every crate that may end up in a library, and LLVM only if it is told to.
#[test]
fn the_loader_finds_thread_local_variables() {
    let place = folder("linker/threads");
    let object = |name: &str, ir: &str| {
        let object = compile_with(&["-enable-tlsdesc"], &place, name, &format!("{TARGET}{ir}"));
        let relocations = run(&tool("llvm-readobj"), &["--relocations".as_ref(), object.as_ref()]);
        for wanted in ["R_X86_64_GOTPC32_TLSDESC", "R_X86_64_TLSDESC_CALL", "_TLS_MODULE_BASE_"] {
            assert!(relocations.contains(wanted), "no {wanted} in {name}: {relocations}");
        }
        object
    };
    let (library, user) = (object("library", LIBRARY), object("user", USER_OF_THREADS));
    let lld = tool("rust-lld");
    let mut printed = Vec::new();
    for (who, linker, first) in [("theirs", &*lld, &["-flavor", "gnu"][..]), ("ours", Path::new(OURS), &[])] {
        let folder = folder(&format!("linker/threads/{who}"));
        let (shown, program) = (folder.join("libshown.so"), folder.join("user"));
        let mut command = Command::new(linker);
        command.args(first).args(["-shared", "-z", "now", "--hash-style=gnu", "-soname=libshown.so", "-o"]);
        let out = command.args([&shown, &library]).env("FRC_LD_OTHER", "").output().unwrap();
        assert!(out.status.success(), "{who}: {}", String::from_utf8_lossy(&out.stderr));
        let loads = run(&tool("llvm-readobj"), &["--dyn-relocations".as_ref(), shown.as_ref()]);
        assert!(loads.contains("R_X86_64_TLSDESC counter"), "{who}: {loads}");

        let mut command = Command::new("cc");
        if who == "ours" {
            command.arg(place_linker(&folder));
        }
        let out = command.args([&user, &shown]).arg("-o").arg(&program).env("FRC_LD_OTHER", "").output().unwrap();
        assert!(out.status.success(), "{who}: {}", String::from_utf8_lossy(&out.stderr));
        let out = Command::new(&program).env("LD_LIBRARY_PATH", &folder).output().unwrap(); // ubs:ignore[rust.security.command-executable]
        assert!(out.status.success(), "{who}: {:?} {}", out.status, String::from_utf8_lossy(&out.stderr));
        printed.push(String::from_utf8_lossy(&out.stdout).into_owned());
    }
    // The fifth digit is what the program wrote into the variable of the library.
    assert_eq!(printed, ["1234267892302 514\n"; 2]);
}

#[test]
fn a_missing_function_is_named_with_the_one_that_needs_it() {
    let error = build("missing", "debug", &[]).unwrap_err();
    let line = error.lines().find(|line| line.contains("frc-ld: error: ")).unwrap_or_else(|| panic!("{error}"));
    assert!(line.contains("nobody defines `nowhere`") && line.contains("caller"), "{line}");
}
