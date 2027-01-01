//! Compares exports with what the same rustc says about the same source when it runs without Igor.
//!
//! rustc's side comes from its object files, its list of instances (`-Zprint-mono-items`), its MIR text (`--emit=mir`)
//! and its dump of the bodies the borrow checker reads. None of that passes through Igor.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Mutex, OnceLock};

use frc_export as x;
use frc_export::Wire;
use frc_export::text::Printer;

struct Case {
    name: &'static str,
    program: &'static str,
    edition: &'static str,
    flags: &'static [&'static str],
    /// For `FRC_IGOR_PHASES`.
    phases: &'static str,
    /// Without optimization, LLVM keeps every function it is given.
    keeps_all: bool,
}

const DEFAULT: Case =
    Case { name: "", program: "", edition: "2024", flags: &[], phases: "checked,runtime", keeps_all: true };
const CASES: [Case; 5] = [
    Case { name: "shapes", program: "shapes", flags: &["-Cpanic=abort"], ..DEFAULT },
    Case {
        name: "constructs",
        program: "constructs",
        flags: &["-Cdebug-assertions=on", "-Cdebuginfo=line-tables-only"],
        ..DEFAULT
    },
    Case { name: "optimized", program: "constructs", flags: &["-Copt-level=3"], keeps_all: false, ..DEFAULT },
    Case { name: "older", program: "older", edition: "2021", phases: "checked,elaborated,runtime", ..DEFAULT },
    Case { name: "lonely", program: "lonely", ..DEFAULT },
];

/// The outputs of both compilers for one crate.
struct Compiled {
    name: String,
    /// The folder with rustc's outputs.
    rustc: PathBuf,
    /// The name of rustc's outputs without `lib` and ending.
    file: String,
    keeps_all: bool,
    /// Whether this is a crate of a whole project.
    project: bool,
    /// What rustc printed with `-Zprint-mono-items`.
    items: String,
    export: Vec<u8>,
}

fn compiled(number: usize) -> &'static Compiled {
    static DONE: [OnceLock<Compiled>; CASES.len()] = [const { OnceLock::new() }; CASES.len()];
    DONE[number].get_or_init(|| {
        let case = &CASES[number];
        let [rustc, igor] = ["rustc", "igor"].map(|by| scratch(&format!("{}/{by}", case.name)));
        let args = |out: &Path| {
            let mut args = vec!["--emit=obj,mir,metadata,llvm-ir".into(), "-Zmir-include-spans=off".into()];
            args.extend(case.flags.iter().map(|flag| flag.to_string()));
            args.extend(["--out-dir".into(), out.display().to_string()]);
            args
        };
        let dumps = format!("-Zdump-mir-dir={}", rustc.join("dumps").display());
        let mut theirs = args(&rustc);
        theirs.extend(["-Zprint-mono-items".into(), "-Zdump-mir=RemoveUnreferencedLocals".into(), dumps]);
        let plain = compile(plain_rustc(), case, &theirs);
        assert!(plain.status.success(), "rustc: {}", String::from_utf8_lossy(&plain.stderr));
        let items = String::from_utf8(plain.stdout).unwrap();
        let ours = compile(igor_program(), case, &args(&igor));
        assert!(ours.status.success(), "igor: {}", String::from_utf8_lossy(&ours.stderr));
        // Igor must not change what rustc does.
        for name in [format!("{}.o", case.program), format!("lib{}.rmeta", case.program)] {
            let same = std::fs::read(rustc.join(&name)).unwrap() == std::fs::read(igor.join(&name)).unwrap();
            assert!(same, "{}: {name} differs", case.name);
        }
        assert_eq!(same_messages(&[plain.stderr, ours.stderr]), Ok(()));
        let export = std::fs::read(igor.join(format!("{}.frcx", case.program))).unwrap();
        let (name, file) = (case.name.into(), case.program.into());
        Compiled { name, rustc, file, keeps_all: case.keeps_all, project: false, items, export }
    })
}

fn scratch(name: &str) -> PathBuf {
    let path = Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
    std::fs::create_dir_all(&path).unwrap();
    path
}

fn igor_program() -> Command {
    Command::new(env!("CARGO_BIN_EXE_frc-igor"))
}

fn plain_rustc() -> Command {
    Command::new(std::env::var_os("RUSTC").unwrap_or("rustc".into())) // ubs:ignore - Cargo's own variable
}

fn compile(mut compiler: Command, case: &Case, args: &[String]) -> Output {
    compiler.current_dir(env!("CARGO_MANIFEST_DIR")).env("RUSTC_ICE", "0").env("FRC_IGOR_PHASES", case.phases);
    compiler.arg(format!("tests/programs/{}.rs", case.program)).arg(format!("--edition={}", case.edition));
    compiler.arg("--crate-type=rlib").args(args).output().unwrap()
}

impl Compiled {
    fn export(&self) -> x::Export<'_> {
        x::Export::open(&self.export).unwrap()
    }

    /// Whether the export has bodies as they were checked.
    fn keeps_checked_bodies(&self) -> bool {
        self.export().table::<x::Body>().iter().any(|body| body.unwrap().phase == x::Phase::Checked)
    }

    /// rustc's text of the final bodies.
    fn mir(&self) -> String {
        std::fs::read_to_string(self.rustc.join(format!("{}.mir", self.file))).unwrap()
    }
}

type Check = fn(&Compiled) -> Result<String, String>;

/// Runs a check on every case and names the case that fails.
fn all(check: Check) {
    for number in 0..CASES.len() {
        let of = compiled(number);
        match check(of) {
            Ok(found) => println!("{}: {found}", of.name),
            Err(why) => panic!("{}: {why}", of.name),
        }
    }
}

/// The checks themselves are in [`compiled`], so that no other test looks at a case that fails them.
#[test]
fn rustc_does_the_same_work_under_igor() {
    (0..CASES.len()).for_each(|number| _ = compiled(number));
}

fn same_messages([rustc, igor]: &[Vec<u8>; 2]) -> Result<(), String> {
    let [rustc, igor] = [rustc, igor].map(|text| String::from_utf8_lossy(text));
    if rustc == igor { Ok(()) } else { Err(format!("messages differ\nrustc:\n{rustc}\nigor:\n{igor}")) }
}

#[test]
fn exports_are_valid_and_complete() {
    all(complete);
}

fn complete(of: &Compiled) -> Result<String, String> {
    let export = of.export();
    export.check().map_err(|fault| fault.to_string())?;
    let meta = export.meta().unwrap();
    let version = String::from_utf8(plain_rustc().arg("-vV").output().unwrap().stdout).unwrap();
    let commit = export.str(meta.commit).unwrap();
    if !version.contains(&format!("commit-hash: {commit}")) {
        return Err(format!("the export names commit {commit}, but this is {version}"));
    }
    let expected = [
        "user type annotations",
        "debug information of removed statements",
        "the crate's metadata inside the output",
        "scripts for the debugger",
    ];
    let omitted = meta.omitted.iter().map(|omitted| export.str(omitted.what).unwrap());
    let surprises: Vec<_> = omitted.filter(|what| !expected.contains(what)).collect();
    if !surprises.is_empty() {
        return Err(format!("not exported: {surprises:?}"));
    }

    // As many bodies as rustc writes. It lists the version of a `const fn` for constant evaluation separately.
    let (mut plain, mut promoted, mut skip) = (0, 0, false);
    for line in of.mir().lines() {
        if line == "// MIR FOR CTFE" {
            skip = true;
        } else if let Some(name) = body_name(line) {
            match name.contains("promoted[") {
                true => promoted += 1,
                false if skip => skip = false,
                false => plain += 1,
            }
        }
    }
    let mut checked = [0, 0];
    for body in export.table::<x::Body>().iter().map(Result::unwrap) {
        // rustc checks the body of a `global_asm!` item but does not count it.
        let counted = !is_global_asm(&x::text::code(&export, &body.code).unwrap());
        if counted && body.phase == x::Phase::Checked || constructs(&export, &body) {
            checked[usize::from(body.promoted.is_some())] += 1;
        }
    }
    let found = [meta.built, meta.promoted];
    if [plain, promoted] != checked || checked != found {
        return Err(format!("rustc built {plain} + {promoted} bodies, the file has {checked:?} and says {found:?}"));
    }
    Ok(format!("{plain} bodies and {promoted} promoted constants"))
}

/// Whether this is the name of the item itself, and not of a constant inside it.
fn is_global_asm(name: &str) -> bool {
    name.rsplit("::").next().unwrap().starts_with("{global_asm#")
}

#[test]
fn instances_are_those_of_rustc() {
    all(instances);
}

fn instances(of: &Compiled) -> Result<String, String> {
    let export = of.export();
    // Codegen unit, kind of item and linkage, with the number of items.
    let mut theirs = BTreeMap::new();
    for line in of.items.lines() {
        let item = line.strip_prefix("MONO_ITEM ").ok_or(format!("unexpected line {line}"))?;
        let (name, units) = item.rsplit_once(" @@").ok_or(format!("unexpected line {line}"))?;
        let kind = name.split(' ').next().unwrap();
        for unit in units.split_whitespace() {
            *theirs.entry(format!("{kind} {unit}")).or_insert(0) += 1;
        }
    }
    let mut ours = BTreeMap::new();
    let (mut functions, mut statics, mut vanishing) = (BTreeSet::new(), BTreeSet::new(), BTreeSet::new());
    for unit in export.table::<x::Unit>().iter().map(Result::unwrap) {
        for item in &unit.items {
            let kind = match item.item {
                x::Item::Fn { inst } => {
                    let instance = export.table::<x::Instance>().get(inst.0).unwrap();
                    let symbol = export.str(instance.symbol.unwrap()).unwrap().to_owned();
                    if instance.attributes.inline == x::Inline::Always && item.linkage == x::Linkage::Internal {
                        // LLVM inlines and drops these even without optimization.
                        vanishing.insert(symbol.clone());
                    }
                    functions.insert(symbol);
                    "fn"
                }
                x::Item::Static { def } => {
                    let mut all = export.table::<x::Static>().iter().map(Result::unwrap);
                    let found = all.find(|found| found.def == def).ok_or("a static has no record")?;
                    statics.insert(export.str(found.symbol).unwrap().to_owned());
                    "static"
                }
                x::Item::Asm { def, options, .. } => {
                    // The body of the same item says it again, and has the operands.
                    let bodies = export.table::<x::Body>().iter().map(Result::unwrap);
                    let mut of_item = bodies.filter(|body| matches!(body.code, x::Code::Item { def: of } if of == def));
                    let found = of_item.next().map(|body| {
                        body.blocks.iter().find_map(|block| match block.end.kind {
                            x::TerminatorKind::Asm { options, .. } => Some(options),
                            _ => None,
                        })
                    });
                    if found != Some(Some(options)) && of.keeps_checked_bodies() {
                        return Err(format!("global_asm! has options {options}, its body {found:?}"));
                    }
                    "global_asm"
                }
            };
            let linkage = match item.linkage {
                x::Linkage::External => "External",
                x::Linkage::AvailableExternally => "Available",
                x::Linkage::LinkOnceAny => "OnceAny",
                x::Linkage::LinkOnceOdr => "OnceODR",
                x::Linkage::WeakAny => "WeakAny",
                x::Linkage::WeakOdr => "WeakODR",
                x::Linkage::Internal => "Internal",
                x::Linkage::ExternalWeak => "ExternalWeak",
            };
            let unit = export.str(unit.name).unwrap();
            *ours.entry(format!("{kind} {unit}[{linkage}]")).or_insert(0) += 1;
        }
    }
    if ours != theirs {
        return Err(format!("units differ\n  rustc: {theirs:?}\n  export: {ours:?}"));
    }
    let here = export.table::<x::Instance>().iter().filter(|one| one.as_ref().unwrap().here).count();
    if here != functions.len() {
        return Err(format!("{here} instances are marked as generated here, {} are in units", functions.len()));
    }

    let found = format!("{} functions and {} statics", functions.len(), statics.len());
    let objects = [format!("{}.o", of.file), format!("lib{}.rlib", of.file)].map(|name| of.rustc.join(name));
    let (mut code, data) = match objects.iter().find(|path| path.exists()) {
        Some(object) => symbols(object),
        None => linked(&of.rustc, &of.file).ok_or("rustc left no object file")?,
    };
    let meta = export.meta().unwrap();
    for shim in &meta.shims {
        let name = export.str(shim.symbol).unwrap();
        if !code.remove(name) {
            return Err(format!("{name} is said to be added by rustc, but is in no object file"));
        }
        let to = shim.to.map(|to| export.str(to).unwrap());
        let calls = calls(&of.rustc, &of.file, name);
        if !calls.iter().map(String::as_str).eq(to) {
            return Err(format!("{name} is said to lead to {to:?}, but rustc's leads to {calls:?}"));
        }
    }
    // The C function that calls `lang_start` with the function `main` of the program.
    if meta.entry.is_some() {
        code.remove("main");
    }
    // LLVM's back end writes a function for this intrinsic. rustc does not list it either.
    let catches = |one: &x::Instance| x::text::code(&export, &one.code).unwrap().ends_with("intrinsics::catch_unwind");
    if export.table::<x::Instance>().iter().any(|one| catches(&one.unwrap())) {
        code.remove("__rust_try");
    }
    let missing: Vec<_> = code.difference(&functions).collect();
    if !missing.is_empty() {
        return Err(format!("functions in the object file but not in the export: {missing:?}"));
    }
    if of.keeps_all {
        let extra = functions.difference(&code).filter(|name| !vanishing.contains(*name));
        let extra: Vec<_> = extra.chain(statics.difference(&data)).collect();
        if !extra.is_empty() {
            return Err(format!("in the export but not in the object file: {extra:?}"));
        }
    }
    Ok(format!("{found}, {} functions in the object file", code.len()))
}

/// The object files that a linked output was made of. `-Csave-temps` keeps them.
fn objects(folder: &Path, file: &str) -> Vec<PathBuf> {
    let names = std::fs::read_dir(folder).unwrap().map(|entry| entry.unwrap().file_name().into_string().unwrap());
    let ours = names.filter(|name| name.starts_with(&format!("{file}.")) && name.ends_with(".rcgu.o"));
    ours.map(|name| folder.join(name)).collect()
}

/// The same as [`symbols`] for all [`objects`], if there are any.
fn linked(folder: &Path, file: &str) -> Option<(BTreeSet<String>, BTreeSet<String>)> {
    let all = objects(folder, file).into_iter().map(|object| symbols(&object));
    all.reduce(|(mut code, mut data), (more_code, more_data)| {
        code.extend(more_code);
        data.extend(more_data);
        (code, data)
    })
}

/// The functions that a small function calls or jumps to, according to the relocations in its [`objects`].
fn calls(folder: &Path, file: &str, function: &str) -> Vec<String> {
    let plain = |name: &str| match name.strip_prefix('_') {
        Some(name) if cfg!(target_os = "macos") => name.to_owned(),
        _ => name.to_owned(),
    };
    let mut found = Vec::new();
    for object in objects(folder, file) {
        if !symbols(&object).0.contains(function) {
            continue;
        }
        let output = Command::new(llvm("llvm-objdump")).args(["-d", "-r"]).arg(object).output().unwrap();
        assert!(output.status.success(), "llvm-objdump: {}", String::from_utf8_lossy(&output.stderr));
        let mut here = false;
        for line in String::from_utf8(output.stdout).unwrap().lines() {
            if let Some((_, name)) = line.strip_suffix(">:").and_then(|line| line.split_once(" <")) {
                here = plain(name) == function;
            } else if here && (line.contains("R_") || line.contains("_RELOC_")) {
                let name = line.split_whitespace().last().unwrap();
                found.push(plain(name.split(['+', '-']).next().unwrap()));
            }
        }
    }
    found
}

/// The names of functions and of data that an object file or library defines, without the assembler's own labels.
fn symbols(object: &Path) -> (BTreeSet<String>, BTreeSet<String>) {
    let output = Command::new(llvm("llvm-nm")).args(["--defined-only", "--format=posix"]).arg(object).output().unwrap();
    assert!(output.status.success(), "llvm-nm: {}", String::from_utf8_lossy(&output.stderr));
    let (mut code, mut data) = (BTreeSet::new(), BTreeSet::new());
    let mut from_rustc = true;
    for line in String::from_utf8(output.stdout).unwrap().lines() {
        // A line like this names the next member of a library. Those of a C compiler are not our concern.
        if let Some(member) = line.strip_suffix(':').filter(|member| !member.contains(' ')) {
            from_rustc = member.ends_with(".rcgu.o");
        }
        let mut fields = line.split(' ').filter(|_| from_rustc);
        let (Some(name), Some(kind)) = (fields.next(), fields.next()) else { continue };
        let name = if cfg!(target_os = "macos") { name.strip_prefix('_').unwrap_or("") } else { name };
        if !name.is_empty() {
            if matches!(kind, "T" | "t" | "W") { &mut code } else { &mut data }.insert(name.to_owned());
        }
    }
    (code, data)
}

/// A program of the toolchain's component `llvm-tools`.
fn llvm(name: &str) -> PathBuf {
    static FOLDER: OnceLock<PathBuf> = OnceLock::new();
    let folder = FOLDER.get_or_init(|| {
        let ask = |args: &[&str]| String::from_utf8(plain_rustc().args(args).output().unwrap().stdout).unwrap();
        let version = ask(&["-vV"]);
        let host = version.lines().find_map(|line| line.strip_prefix("host: ")).unwrap();
        PathBuf::from(ask(&["--print=sysroot"]).trim()).join(format!("lib/rustlib/{host}/bin"))
    });
    folder.join(name)
}

/// An instance made for concrete types, or by the compiler, exists because something refers to it. If a link led to the
/// wrong function, the right one would be left without a reason.
#[test]
fn every_instance_has_a_reason() {
    all(reasons);
}

fn reasons(of: &Compiled) -> Result<String, String> {
    let export = of.export();
    let instances: Vec<_> = export.table::<x::Instance>().iter().map(Result::unwrap).collect();
    let mut reasons = HashSet::new();
    let mut note = |space, id| {
        if space == x::Space::Inst {
            reasons.insert(id);
        }
    };
    for instance in &instances {
        instance.filled.walk(&mut note);
        instance.behind.walk(&mut note);
    }
    export.table::<x::Alloc>().iter().for_each(|alloc| alloc.unwrap().walk(&mut note));
    export.meta().unwrap().entry.walk(&mut note);
    // rustc makes drop glue for these although nothing calls it.
    let statics: HashSet<_> = export.table::<x::Static>().iter().filter_map(|of| of.unwrap().ty).collect();
    let object = |ty: x::TyId| matches!(export.table::<x::Type>().get(ty.0), Ok(x::Type::Dyn { .. }));
    let (mut found, mut idle, mut wrong) = (0, 0, Vec::new());
    for (id, instance) in (0..).zip(&instances) {
        let made = !matches!(instance.code, x::Code::Item { .. })
            || instance.args.iter().any(|arg| !matches!(arg, x::Arg::Region { .. }));
        if !instance.here || !made {
            continue;
        }
        match instance.code {
            _ if reasons.contains(&id) => found += 1,
            x::Code::DropGlue { ty: Some(ty), .. } if statics.contains(&ty) || object(ty) => idle += 1,
            _ => wrong.push(x::text::instance(&export, x::InstId(id)).unwrap()),
        }
    }
    if !wrong.is_empty() {
        return Err(format!("nothing refers to {} instances: {wrong:?}", wrong.len()));
    }
    Ok(format!("{found} instances have a reason, {idle} are glue that nothing calls"))
}

#[test]
fn exports_keep_to_every_rule() {
    all(rules);
}

fn rules(of: &Compiled) -> Result<String, String> {
    let (_, found) = x::Tables::checked(of.export()).map_err(|flaw| flaw.to_string())?;
    Ok(format!("{} instances with {} places", found.instances, found.places))
}

#[test]
fn calls_come_from_the_same_places() {
    all(locations);
}

/// Compares what panics report as their place with the constants in the code that rustc gives to LLVM.
fn locations(of: &Compiled) -> Result<String, String> {
    let Ok(code) = std::fs::read(of.rustc.join(format!("{}.ll", of.file))) else { return Ok("no LLVM code".into()) };
    let (mut strings, mut constants) = (HashMap::new(), Vec::new());
    for line in String::from_utf8_lossy(&code).lines().filter(|line| line.starts_with('@')) {
        let Some((name, value)) = line.split_once(" = ") else { continue };
        if let Some((_, value)) = value.split_once("<{ ptr, [16 x i8] }> <{ ptr ") {
            let (file, rest) = value.split_once(", [16 x i8] c\"").ok_or_else(|| format!("unexpected: {line}"))?;
            constants.push((file.to_owned(), unescape(rest)));
        } else if let Some((_, value)) = value.split_once(" x i8] c\"") {
            strings.insert(name.to_owned(), unescape(value));
        }
    }
    let number = |bytes: &[u8]| u32::from_le_bytes(bytes.try_into().unwrap());
    // The name of the file ends with a zero that its length does not count. That tells these from other constants.
    let location = |name: &[u8], rest: &[u8]| {
        let name = name.strip_suffix(&[0])?;
        let counted = rest[..8] == (name.len() as u64).to_le_bytes();
        counted.then(|| (String::from_utf8_lossy(name).into_owned(), number(&rest[8..12]), number(&rest[12..])))
    };
    let known = constants.iter().filter_map(|(file, rest)| location(strings.get(file)?, rest));
    let theirs: BTreeSet<_> = known.collect();

    let export = of.export();
    // rustc leaves out an assertion that it sees cannot fail, such as that 2 is not 0 in a division by 2.
    let mut asserted = HashSet::new();
    for body in export.table::<x::Body>().iter().map(Result::unwrap) {
        let ends = body.blocks.iter().map(|block| &block.end);
        asserted.extend(ends.filter(|end| matches!(end.kind, x::TerminatorKind::Assert { .. })).map(|end| end.span));
    }
    let (mut ours, mut optional) = (BTreeSet::new(), BTreeSet::new());
    for caller in export.table::<x::Caller>().iter().map(Result::unwrap) {
        let place = (export.str(caller.at.file).unwrap().to_owned(), caller.at.line, caller.at.column);
        if asserted.contains(&caller.span) {
            optional.insert(place.clone());
        }
        ours.insert(place);
    }
    // While rustc generates code, it also skips what follows a condition that turns out to be constant. The programs here
    // have no such code, whole projects do.
    let extra: Vec<_> = ours.difference(&theirs).filter(|place| !optional.contains(place)).collect();
    if of.keeps_all && !of.project && !extra.is_empty() {
        return Err(format!("only the export has calls from {extra:?}"));
    }
    let calls = ours.len();
    // Constants can hold locations as well.
    let allocs: Vec<_> = export.table::<x::Alloc>().iter().map(Result::unwrap).collect();
    for alloc in &allocs {
        if let x::Alloc::Memory { data, pointers, .. } = alloc
            && let ([pointer], bytes) = (&pointers[..], export.bytes(*data).unwrap())
            && let (0, 24, Some(x::Alloc::Memory { data: name, .. })) =
                (pointer.at, bytes.len(), allocs.get(pointer.to.index()))
        {
            ours.extend(location(export.bytes(*name).unwrap(), &bytes[8..]));
        }
    }
    let missing: Vec<_> = theirs.difference(&ours).collect();
    if !missing.is_empty() {
        return Err(format!("the export lacks calls from {missing:?}"));
    }
    Ok(format!("{calls} places of calls, {} in rustc's code", theirs.len()))
}

/// The bytes of a string in LLVM's notation, up to the closing quote.
fn unescape(text: &str) -> Vec<u8> {
    let (mut out, mut rest) = (Vec::new(), text.as_bytes());
    while let [first, tail @ ..] = rest {
        rest = match (first, tail) {
            (b'"', _) => break,
            (b'\\', [b'\\', tail @ ..]) => {
                out.push(b'\\');
                tail
            }
            (b'\\', [high, low, tail @ ..]) => {
                let digits = [*high, *low];
                out.push(u8::from_str_radix(std::str::from_utf8(&digits).unwrap(), 16).unwrap());
                tail
            }
            _ => {
                out.push(*first);
                tail
            }
        };
    }
    out
}

#[test]
fn bodies_say_the_same() {
    all(bodies);
}

fn bodies(of: &Compiled) -> Result<String, String> {
    let mut found = Vec::new();
    let generates = of.export().table::<x::Instance>().iter().any(|instance| instance.unwrap().here);
    for (phase, ours, theirs) in texts(of) {
        if ours.is_empty() && (generates || phase == x::Phase::Checked) {
            return Err(format!("no body of phase {phase:?}"));
        }
        compare(&ours, &theirs).map_err(|why| format!("{phase:?}: {why}"))?;
        found.push(format!("{} {phase:?}", ours.len()));
    }
    Ok(format!("bodies with the same text: {}", found.join(", ")))
}

/// For each phase that rustc printed: our text of each body, and rustc's text of all of them.
fn texts(of: &Compiled) -> Vec<(x::Phase, Vec<String>, String)> {
    let last = of.mir();
    let mut out = Vec::new();
    if let Ok(dumps) = std::fs::read_dir(of.rustc.join("dumps")) {
        // Constants that are only a number have no dump. The final text gives their value.
        let numbers = last.lines().filter(|line| line.starts_with("const ") && line.ends_with(';'));
        let mut early: String = numbers.map(|line| format!("{line}\n")).collect();
        for file in dumps {
            let path = file.unwrap().path();
            let name = path.to_string_lossy();
            // The same pass runs again later. This is the run after which the borrow checker reads the body.
            if name.contains(".1-1-") && name.ends_with(".RemoveUnreferencedLocals.after.mir") {
                early += &std::fs::read_to_string(&path).unwrap();
            }
        }
        out.push((x::Phase::Checked, printed(&of.export(), x::Phase::Checked), early));
    } else {
        // Without dumps, rustc's final text still has each body by name.
        let theirs: HashSet<_> = parse(&last).into_iter().map(|body| body.name).collect();
        for text in printed(&of.export(), x::Phase::Checked) {
            let [body] = &parse(&text)[..] else { panic!("not one body:\n{text}") };
            if is_global_asm(&body.name) {
                // rustc has no use for it after checking.
                continue;
            }
            assert!(theirs.contains(&body.name), "{}: rustc has no body named {}", of.name, body.name);
        }
    }
    out.push((x::Phase::Runtime, printed(&of.export(), x::Phase::Runtime), last));
    out
}

/// Whether this is the constructor of a struct or variant of this crate. rustc has only the final form of these.
fn constructs(export: &x::Export<'_>, body: &x::Body) -> bool {
    let x::Code::Item { def } = body.code else { return false };
    let def = export.table::<x::Def>().get(def.0).unwrap();
    def.local && export.str(def.kind).unwrap().starts_with("tuple ")
}

/// The bodies of this crate's own functions in one phase, as text.
fn printed(export: &x::Export<'_>, phase: x::Phase) -> Vec<String> {
    let mut out = Vec::new();
    for (id, body) in (0..).zip(export.table::<x::Body>().iter().map(Result::unwrap)) {
        let x::Code::Item { def } = body.code else { continue };
        let def = export.table::<x::Def>().get(def.0).unwrap();
        // rustc lists promoted constants after optimization only.
        if def.local && body.phase == phase && body.promoted.is_none() {
            out.push(Printer::generic(*export, x::BodyId(id)).unwrap().print().unwrap());
        }
    }
    out
}

/// Fails unless rustc's text has a body with the same name and contents for each of ours.
fn compare(ours: &[String], theirs: &str) -> Result<(), String> {
    let theirs = parse(theirs);
    for text in ours {
        let [body] = &parse(text)[..] else { return Err(format!("not one body:\n{text}")) };
        let named: Vec<_> = theirs.iter().filter(|other| other.name == body.name).collect();
        let same = |other: &&Parsed| other.lines.iter().zip(&body.lines).take_while(|(a, b)| a.0 == b.0).count();
        if named.iter().any(|other| other.lines.len() == body.lines.len() && same(other) == body.lines.len()) {
            continue;
        }
        let Some(nearest) = named.iter().copied().max_by_key(same) else {
            return Err(format!("rustc has no body named {}", body.name));
        };
        let at = same(&nearest);
        return Err(format!(
            "{} differs in line {at}\n  rustc:  {:?}\n  export: {:?}",
            body.name,
            nearest.lines.get(at),
            body.lines.get(at)
        ));
    }
    Ok(())
}

struct Parsed {
    name: String,
    /// Declarations and variables, sorted, then the blocks in order.
    lines: Vec<Line>,
}

/// What [`tokens`] keeps of a line, which is what counts, and the line itself for messages.
type Line = (Vec<String>, String);

/// The lines of a text, with an `asm!` on a single one. rustc prints the breaks in its template as they are.
fn whole_lines(text: &str) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    for line in text.lines() {
        match out.last_mut() {
            Some(last) if last.trim_start().starts_with("asm!(") && !last.contains(") -> ") => {
                last.push_str("\\n");
                last.push_str(line);
            }
            _ => out.push(line.to_owned()),
        }
    }
    out
}

fn parse(text: &str) -> Vec<Parsed> {
    let mut out: Vec<Parsed> = Vec::new();
    let (mut inside, mut comment, mut layout) = (false, false, false);
    let mut declared = Vec::new();
    let mut blocks = Vec::new();
    let finish = |declared: &mut Vec<Line>, blocks: &mut Vec<Line>, out: &mut Vec<Parsed>| {
        if let Some(last) = out.last_mut()
            && last.lines.is_empty()
        {
            declared.sort();
            last.lines.append(declared);
            last.lines.append(blocks);
        }
    };
    for line in &whole_lines(text) {
        let trimmed = line.trim();
        // rustc prints the layout of a coroutine inside its body. `every_field_has_an_offset` looks at ours.
        if comment || trimmed.starts_with("/*") {
            comment = !trimmed.ends_with("*/");
        } else if layout || trimmed == "coroutine layout {" {
            layout = line != "    }";
        } else if trimmed.starts_with("coroutine debug ") {
            // The same variable follows as a field of the coroutine.
        } else if line.starts_with("yields ") || trimmed == "{" {
            // The first line of a coroutine's body goes on here.
        } else if !line.starts_with(' ') && !line.is_empty() {
            if let Some(name) = body_name(line) {
                finish(&mut declared, &mut blocks, &mut out);
                out.push(Parsed { name, lines: Vec::new() });
                inside = true;
                // rustc declares arguments here, an export on lines of their own.
                let arguments = (1..).map(|n| format!("_{n}")).take_while(|n| line.contains(&format!("{n}: ")));
                declared.extend(arguments.map(|n| (vec![format!("let {n}")], line.into())));
                if let Some((_, value)) = line.split_once(" = const ") {
                    // A constant that is only a number. Its body assigns the number and returns.
                    declared.push((vec!["let mut _0".into()], line.into()));
                    let assign = format!("_0 = const {value}");
                    blocks.extend(["bb0", "return"].map(|text| (vec![text.into()], line.into())));
                    blocks.insert(1, (tokens(&assign), line.into()));
                }
            } else if line != "}" {
                // The contents of constant memory follow the bodies that use it.
                inside = false;
            }
        } else if !inside || trimmed.is_empty() || trimmed == "}" || trimmed.starts_with("scope ") {
        } else if trimmed.starts_with("let ") {
            let mut name = trimmed.split(':').next().unwrap().to_owned();
            if trimmed.ends_with("// argument") {
                name = name.replace("let mut ", "let ");
            }
            declared.push((vec![name], trimmed.into()));
        } else if let Some(variable) = trimmed.strip_prefix("debug ") {
            let (name, value) = variable.split_once(" => ").unwrap_or((variable, ""));
            let mut kept = vec![format!("debug {}", name.split(':').next().unwrap())];
            kept.extend(tokens(value));
            declared.push((kept, trimmed.into()));
        } else if trimmed.starts_with("bb") && !trimmed.contains(" = ") {
            blocks.push((vec![trimmed.split(':').next().unwrap().to_owned()], trimmed.into()));
        } else if let Some((target, name, arguments)) = call(trimmed) {
            let mut kept = tokens(target);
            // rustc prefers the name of a public re-export: `pub use intrinsics::ub_checks as check_library_ub`.
            kept.push(format!("call {}", if name == "check_library_ub" { "ub_checks" } else { name }));
            kept.extend(tokens(arguments));
            blocks.push((kept, trimmed.into()));
        } else {
            blocks.push((tokens(trimmed), trimmed.into()));
        }
    }
    finish(&mut declared, &mut blocks, &mut out);
    out
}

/// The last part of the path in the first line of a body, or nothing if the line does not start one.
fn body_name(line: &str) -> Option<String> {
    let kinds = ["fn ", "const ", "static mut ", "static "];
    // Constants inside functions come without a word in front.
    let bare = !line.starts_with(' ') && line.ends_with(" = {");
    let path = kinds.iter().find_map(|kind| line.strip_prefix(kind)).or(bare.then_some(line))?;
    Some(last_name(path).0.to_owned())
}

/// Splits the call of a function that is known by name: what stands before it, the name, and what follows it.
fn call(line: &str) -> Option<(&str, &str, &str)> {
    // An arrow can also belong to a type, as in `dyn Fn() -> u8`.
    let continues = |(_, to): (&str, &str)| ["[", "bb", "unwind "].iter().any(|start| to.starts_with(start));
    let start = match line.strip_prefix("tailcall ") {
        Some(_) => "tailcall ".len(),
        None if line.rsplit_once(" -> ").is_some_and(continues) => line.find(" = ")? + " = ".len(),
        None => return None,
    };
    let path = line[start..].strip_prefix("const fn ").unwrap_or(&line[start..]);
    let (name, rest) = last_name(path);
    let named = rest.starts_with('(') && !["", "yield"].contains(&name);
    named.then_some((&line[..start], name, rest))
}

/// The last name in the path at the start of a text, without generic arguments, and what follows the path.
fn last_name(path: &str) -> (&str, &str) {
    let bytes = path.as_bytes();
    let (mut depth, mut starts, mut end) = (0, vec![0], path.len());
    for (at, &byte) in bytes.iter().enumerate() {
        match byte {
            b'<' | b'{' | b'[' => depth += 1,
            b'>' if at > 0 && bytes[at - 1] == b'-' => {}
            b'>' | b'}' | b']' => depth -= 1,
            b':' if depth == 0 && bytes.get(at + 1) == Some(&b':') => starts.push(at + 2),
            b':' if depth == 0 && at > 0 && bytes[at - 1] == b':' => {}
            b'(' | b':' | b' ' if depth == 0 => {
                end = at;
                break;
            }
            _ => {}
        }
    }
    let rest = &path[end..];
    // The generic arguments of a function stand after its name, like a name of their own: `next::<u8>`.
    while starts.len() > 1 && path[starts[starts.len() - 1]..].starts_with('<') {
        end = starts.pop().unwrap() - 2;
    }
    let last = starts.pop().unwrap();
    // A promoted constant goes by the name of its function as well.
    let start = if path[last..].starts_with("promoted[") { starts.pop().unwrap_or(last) } else { last };
    (&path[start..end], rest)
}

const WORDS: &[&str] = &[
    // Statements and values.
    "FakeRead",
    "ForMatchGuard",
    "ForMatchedPlace",
    "ForGuardBinding",
    "ForLet",
    "ForIndex",
    "StorageLive",
    "StorageDead",
    "StorageAlloc",
    "PlaceMention",
    "AscribeUserType",
    "assume",
    "copy_nonoverlapping",
    "ConstEvalCounter",
    "nop",
    "BackwardIncompatibleDropHint",
    "discriminant",
    "deref_copy",
    "copy",
    "move",
    "no_retag",
    "UbChecks",
    "ContractChecks",
    "OverflowChecks",
    "shallow",
    "reborrow",
    "coerce",
    "wrap_binder",
    "unwrap_binder",
    "maybe_dangling",
    "view",
    // Casts.
    "PointerExposeProvenance",
    "PointerWithExposedProvenance",
    "ReifyFnPointer",
    "UnsafeFnPointer",
    "ClosureFnPointer",
    "MutToConstPointer",
    "ArrayToPointer",
    "Unsize",
    "IntToInt",
    "FloatToInt",
    "FloatToFloat",
    "IntToFloat",
    "PtrToPtr",
    "FnPtrToPtr",
    "Transmute",
    "BoxDerefTransmute",
    "Subtype",
    // Terminators.
    "goto",
    "switchInt",
    "resume",
    "terminate",
    "abi",
    "cleanup",
    "return",
    "unreachable",
    "drop",
    "tailcall",
    "assert",
    "yield",
    "coroutine_drop",
    "falseEdge",
    "falseUnwind",
    "unwind",
    "continue",
    "asm",
    "in",
    "out",
    "lateout",
    "inout",
    "inlateout",
    "sym_fn",
    "sym_static",
    "label",
];

/// Operators. Only a `(` tells them from types and parameters with the same names.
const OPERATORS: &[&str] = &[
    "Add",
    "AddUnchecked",
    "AddWithOverflow",
    "Sub",
    "SubUnchecked",
    "SubWithOverflow",
    "Mul",
    "MulUnchecked",
    "MulWithOverflow",
    "Div",
    "Rem",
    "BitXor",
    "BitAnd",
    "BitOr",
    "Shl",
    "ShlUnchecked",
    "Shr",
    "ShrUnchecked",
    "Eq",
    "Lt",
    "Le",
    "Ne",
    "Ge",
    "Gt",
    "Cmp",
    "Offset",
    "Not",
    "Neg",
    "PtrMetadata",
];

const INTEGERS: &[&str] = &["u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128", "isize"];

/// The number that rustc writes as `i32::MIN` or `u8::MAX`.
fn limit(ty: &str, which: &str) -> Option<String> {
    let bits = match ty.get(1..)? {
        "size" => usize::BITS,
        digits => digits.parse().ok()?,
    };
    let half = 1u128 << (bits - 1);
    let value = match (&ty[..1], which) {
        ("u", "MAX") => (half - 1 + half).to_string(),
        ("i", "MAX") => (half - 1).to_string(),
        ("i", "MIN") => format!("-{half}"),
        _ => return None,
    };
    Some(format!("{value}_{ty}"))
}

/// Reduces a line of MIR to what both printers spell alike: locals, fields, indices, blocks with the names of their
/// edges, operators, kinds of operands and borrows, and whole numbers. Types, paths and quoted text are left out.
fn tokens(line: &str) -> Vec<String> {
    let text: Vec<char> = line.chars().collect();
    let at = |index: usize| text.get(index).copied().unwrap_or(' ');
    let before = |index: usize, what: &str| {
        let what: Vec<char> = what.chars().collect();
        text[..index].ends_with(&what)
    };
    let word_from = |start: usize| -> String {
        text[start.min(text.len())..].iter().take_while(|c| c.is_alphanumeric() || **c == '_').collect()
    };
    let mut out = Vec::new();
    let mut i = 0;
    let mut after_place = false;
    while i < text.len() {
        let (c, next) = (text[i], at(i + 1));
        let place = std::mem::replace(&mut after_place, false);
        if c == '/' && next == '/' {
            break;
        } else if c == '/' && next == '*' {
            while i < text.len() && !(at(i) == '*' && at(i + 1) == '/') {
                i += 1;
            }
            i += 2;
        } else if c == '"' {
            i += 1;
            while i < text.len() && text[i] != '"' {
                i += if text[i] == '\\' { 2 } else { 1 };
            }
            i += 1;
        } else if c == '\'' && (next == '\\' || at(i + 2) == '\'') {
            i += 2;
            while i < text.len() && text[i] != '\'' {
                i += 1;
            }
            i += 1;
        } else if c.is_alphabetic() || c == '_' {
            let word = word_from(i);
            let end = i + word.chars().count();
            let digits = |prefix: &str| {
                word.strip_prefix(prefix).is_some_and(|n| !n.is_empty() && n.chars().all(|c| c.is_ascii_digit()))
            };
            let previous = if i == 0 { ' ' } else { text[i - 1] };
            if digits("_") {
                out.push(word);
                after_place = true;
            } else if digits("bb") {
                // The name of the edge stands before the block.
                let mut start = i;
                if before(i, ": ") {
                    start = i - 2;
                    while start > 0 && (text[start - 1].is_alphanumeric() || text[start - 1] == '_') {
                        start -= 1;
                    }
                }
                out.push(text[start..end].iter().collect());
            } else if before(i, " = &") && line.find(" = ") == Some(i - 4) {
                out.push(format!("&{word}"));
                if word == "raw" {
                    out.push(word_from(end + 1));
                }
            } else if word == "const" && ["true", "false"].contains(&word_from(end + 1).as_str()) {
                out.push(word_from(end + 1));
            } else if before(i, "const ") && (at(end), at(end + 1)) == (':', ':') {
                out.extend(limit(&word, &word_from(end + 2)));
            } else if OPERATORS.contains(&word.as_str()) {
                if at(end) == '(' && previous != ':' {
                    out.push(word);
                }
            } else if WORDS.contains(&word.as_str())
                && !matches!(previous, ':' | '.' | '<' | '@' | '#' | '&' | '/')
                && (word != "view" || at(end) == '!')
                && !before(i, "as ")
                && !matches!(at(end), ':' | '<' | '>')
                // A type with such a name: `Unsize { spans: move _2 }`, here `Unsize variant#0 { move _2 }`.
                && !(at(end) == ' ' && (at(end + 1) == '{' || word_from(end + 1) == "variant"))
            {
                out.push(word);
            }
            i = end;
        } else if c.is_ascii_digit() {
            let number = word_from(i);
            let end = i + number.chars().count();
            let whole = number.split_once('_').is_some_and(|(_, suffix)| INTEGERS.contains(&suffix));
            if whole && (before(i, "const ") || before(i, "const -")) {
                out.push(if before(i, "-") { format!("-{number}") } else { number });
            }
            i = end;
        } else if c == '.' && next.is_ascii_digit() && (place || matches!(at(i.wrapping_sub(1)), ')' | ']')) {
            let field = word_from(i + 1);
            i += 1 + field.chars().count();
            out.push(format!(".{field}"));
        } else if c == '[' && next != '_' && (place || matches!(at(i.wrapping_sub(1)), ')' | ']')) {
            let index: String = text[i..].iter().take_while(|c| **c != ']').collect();
            i += index.chars().count();
            out.push(index);
        } else {
            if c == '!' && ["copy", "move", "const"].contains(&word_from(i + 1).as_str()) {
                out.push("!".into());
            }
            after_place = place && c == ']';
            i += 1;
        }
    }
    if line.starts_with("discriminant(") {
        out.extend(line.rsplit(' ').next().map(|variant| variant.trim_end_matches(';').to_owned()));
    }
    out
}

/// The comparison of bodies is worth something only if it notices small mistakes.
#[test]
fn the_comparison_notices_mistakes() {
    let texts = texts(compiled(1));
    let edits = [
        ("move _", "copy _"),
        ("_2", "_1"),
        ("AddWithOverflow", "SubWithOverflow"),
        ("= BitAnd(", "= BitOr("),
        ("[_", "[_9"),
        ("return: bb1", "return: bb2"),
        ("unwind continue", "unwind unreachable"),
        ("0: bb", "1: bb"),
        (".0: ", ".1: "),
        ("[0 of 2]", "[1 of 2]"),
        ("= &mut ", "= &"),
        ("&raw const", "&raw mut"),
        ("Transmute", "PtrToPtr"),
        ("assert(!", "assert("),
        ("const 3_u32", "const 4_u32"),
        ("const true", "const false"),
        ("return;", "unreachable;"),
        ("let mut _0", "let _0"),
        ("StorageDead(", "StorageLive("),
        ("FakeRead(ForLet", "FakeRead(ForIndex"),
        ("= &fake ", "= &"),
        ("real: bb", "imaginary: bb"),
        ("maybe_panics(", "stops_unwinding("),
        ("::unchecked_add::<", "::unchecked_sub::<"),
    ];
    let mut wrong = Vec::new();
    for (from, to) in edits {
        let mut all = texts.iter().flat_map(|(_, ours, theirs)| ours.iter().map(move |text| (text, theirs)));
        let Some((text, theirs)) = all.find(|(text, _)| text.contains(from)) else {
            wrong.push(format!("no body contains {from:?}"));
            continue;
        };
        if let Err(why) = compare(std::slice::from_ref(text), theirs) {
            wrong.push(format!("differs before {from:?} is changed: {why}"));
        } else if compare(&[text.replacen(from, to, 1)], theirs).is_ok() {
            wrong.push(format!("nobody noticed {from:?} become {to:?} in\n{text}"));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// Constructs that no program here brings about, with the reason. The test also fails if one of them does occur.
#[rustfmt::skip]
const ABSENT: &[(&str, &str, &str)] = &[
    ("StatementKind", "Coverage", "needs instrumentation, and its data is reported as not exported"),
    ("StatementKind", "ConstEvalCounter", "only in bodies for constant evaluation, which are not exported"),
    ("StatementKind", "Nop", "rustc removes these before the end of each phase"),
    ("Projection", "OpaqueCast", "matches on a hidden type where it is defined, which is unstable"),
    ("Projection", "PhantomDeref", "types that need it crash the borrow checker of the pin"),
    ("Projection", "MaybeDangling", "no pass of the pin creates it"),
    ("Projection", "View", "rustc does not finish compiling view types yet"),
    ("Rvalue", "CopyForDeref", "rustc creates and removes these within one query, so no driver sees them"),
    ("RuntimeCheck", "Contracts", "the library of the pin has no function that asks for it"),
    ("Assertion", "ResumedAfterDrop", "needs asynchronous drop, which is unstable"),
];

/// The tests of `frc-export` damage every word of a small file. This damages some words of a real one.
#[test]
fn a_damaged_export_is_refused_or_read() {
    let of = compiled(1);
    let words = of.export.len() / 4;
    let refused = AtomicUsize::new(0);
    std::thread::scope(|scope| {
        for worker in 0..4 {
            let refused = &refused;
            scope.spawn(move || {
                let mut file = of.export.clone();
                for sample in (worker..1200).step_by(4) {
                    let at = sample * words / 1200 * 4;
                    let old: [u8; 4] = file[at..at + 4].try_into().unwrap();
                    let new = [0, 1, 0x7fff_ffff, u32::MAX][sample / 4 % 4];
                    file[at..at + 4].copy_from_slice(&u32::to_le_bytes(new));
                    let accepted = x::Export::open(&file).is_ok_and(|export| {
                        for id in 0..export.table::<x::Body>().len() {
                            _ = Printer::generic(export, x::BodyId(id)).and_then(|body| body.print());
                        }
                        x::Tables::checked(export).is_ok()
                    });
                    refused.fetch_add(usize::from(!accepted), Ordering::Relaxed);
                    file[at..at + 4].copy_from_slice(&old);
                }
            });
        }
    });
    // Many words are free, such as positions in the source.
    assert!(refused.into_inner() > 200);
}

#[test]
fn programs_use_every_construct() {
    let mut used = BTreeSet::new();
    for number in 0..CASES.len() {
        let export = compiled(number).export();
        let mut note = |part: &dyn x::Part| {
            used.insert(part.name());
        };
        export.table::<x::Body>().iter().for_each(|body| body.unwrap().visit(&mut note));
        export.table::<x::Instance>().iter().for_each(|instance| instance.unwrap().filled.visit(&mut note));
    }
    macro_rules! variants {
        ($($name:ident),*) => { [$((stringify!($name), x::$name::VARIANTS)),*] };
    }
    let all = variants![
        Phase,
        StatementKind,
        FakeRead,
        Projection,
        Operand,
        RuntimeCheck,
        Rvalue,
        Borrow,
        Cast,
        Binary,
        Unary,
        Aggregate,
        TerminatorKind,
        Unwind,
        Terminate,
        Assertion,
        AsmPiece,
        AsmOperand,
        AsmReg,
        Link,
        LinkKind
    ];
    let mut wrong = Vec::new();
    for (of, variants) in all {
        for variant in variants {
            let excused = ABSENT.iter().any(|(a, b, _)| (a, b) == (&of, variant));
            if used.contains(&(of, *variant)) == excused {
                wrong.push(format!("{of}::{variant} {}", if excused { "occurs after all" } else { "never occurs" }));
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// Builds the project in `FRC_CORPUS` with Igor. Returns its folder, one for outputs, and the commands Cargo ran.
fn project() -> (PathBuf, PathBuf, Vec<String>) {
    let project = PathBuf::from(std::env::var_os("FRC_CORPUS").expect("FRC_CORPUS names the folder of a project"));
    let target = scratch(&format!("project/{}", project.file_name().unwrap().display()));
    let mut cargo = Command::new("cargo");
    cargo
        .args(["build", "-vv", "--message-format=json"])
        .current_dir(&project)
        .env("RUSTC", env!("CARGO_BIN_EXE_frc-igor"));
    cargo.env("CARGO_TARGET_DIR", target.join("igor")).env("CARGO_INCREMENTAL", "0");
    // Cargo shows only the commands it runs. So the file keeps those of earlier runs with the same Igor, even of runs that
    // were interrupted.
    let version = String::from_utf8(igor_program().arg("-vV").output().unwrap().stdout).unwrap();
    let program = version.lines().next().unwrap().rsplit(' ').next().unwrap();
    let saved = target.join(format!("commands-{program}"));
    let log = std::fs::File::options().create(true).append(true).open(&saved).unwrap();
    let output = cargo.stderr(log).output().unwrap();
    let log = std::fs::read_to_string(&saved).unwrap();
    assert!(output.status.success(), "{log}");
    let commands = log.split("Running `").skip(1).filter_map(whole_command);
    let commands: BTreeMap<_, _> =
        commands.map(|command| (after(command, " --out-dir "), command.to_owned())).collect();
    // Cargo reports every compilation, also those it did not have to repeat. None may go missing here.
    let compiled = String::from_utf8(output.stdout).unwrap().matches(r#""reason":"compiler-artifact""#).count();
    let found = commands.len();
    assert!(compiled > 0 && compiled == found, "{compiled} compilations, but {found} commands in {}", saved.display());
    let commands = commands.into_values().collect();
    (project, target, commands)
}

/// The command at the start of a text, if it compiles a crate. A backtick ends it, but not one between quotes, such as in
/// the description of a package.
fn whole_command(text: &str) -> Option<&str> {
    let mut ends = text.match_indices("`\n").map(|(end, _)| &text[..end]);
    let command = ends.find(|command| command.replace(r"\'", "").matches('\'').count() % 2 == 0)?;
    command.contains(" --crate-name ").then_some(command)
}

#[test]
fn commands_are_read_to_their_end() {
    let lib = "D='files such as `.gitignore`\n It'\\''s fast' rustc --crate-name a a.rs";
    let log = format!("Running `{lib}`\nRunning `build-script-build`\nRunning `rustc --crate-name b b.rs`\n");
    let found: Vec<_> = log.split("Running `").skip(1).filter_map(whole_command).collect();
    assert_eq!(found, [lib, "rustc --crate-name b b.rs"]);
}

/// The same checks on a whole project: `FRC_CORPUS=<its folder> cargo test --test agree -- --ignored --nocapture`.
///
/// Cargo builds it with Igor. Then plain rustc compiles each crate again, with the same command, for its own account.
#[test]
#[ignore = "builds the project in FRC_CORPUS twice"]
fn a_project_agrees() {
    let (project, target, commands) = project();
    let checks: [(&str, Check); 6] = [
        ("complete", complete),
        ("instances", instances),
        ("reasons", reasons),
        ("rules", rules),
        ("bodies", bodies),
        ("locations", locations),
    ];
    let wrong = Mutex::new(Vec::new());
    for_each(&commands, 6, |_, command| {
        let of = again(command, &project, &target.join("rustc"));
        for (what, check) in checks {
            match check(&of) {
                Ok(found) => println!("{}: {found}", of.name),
                Err(why) => wrong.lock().unwrap().push(format!("{} {what}: {why}", of.name)),
            }
        }
    });
    let wrong = wrong.into_inner().unwrap();
    assert!(wrong.is_empty(), "{} of {} crates, {}", wrong.len(), commands.len(), wrong.join("\n"));
    println!("{} crates agree", commands.len());
}

/// Does something for every command, a few at a time.
fn for_each(commands: &[String], workers: usize, work: impl Fn(usize, &str) + Sync) {
    let next = AtomicUsize::new(0);
    std::thread::scope(|scope| {
        for _ in 0..workers {
            scope.spawn(|| {
                loop {
                    let at = next.fetch_add(1, Ordering::Relaxed);
                    let Some(command) = commands.get(at) else { break };
                    work(at, command);
                }
            });
        }
    });
}

/// What the export adds to the work of rustc, for a debug build and for `cargo check`.
///
/// The other side is Igor without an export. The `rustc` program would be the wrong one: it has an allocator of its own,
/// which hides the cost. The limit is for instructions, because they hardly depend on what else the computer does. Cycles
/// come closer to time and vary more. Only macOS tells both for a process without further tools. The linker is not
/// included.
#[test]
#[cfg(target_os = "macos")]
#[ignore = "compiles the crates in FRC_CORPUS four times"]
fn a_project_costs_little() {
    let (project, _, commands) = project();
    let out = scratch(&format!("costs/{}", project.file_name().unwrap().display()));
    let total = Mutex::new([[0; 4]; 2]);
    println!("million instructions without an export and per cent added by it, for a build and a check");
    for_each(&commands, 3, |at, command| {
        // Build scripts share a name, so each crate needs its own folder.
        let out = out.join(at.to_string());
        std::fs::create_dir_all(&out).unwrap();
        let to = format!(" --out-dir {}", after(command, " --out-dir "));
        let command = command.replacen(&to, &format!(" --out-dir '{}'", out.display()), 1);
        let emit = format!(" --emit={}", after(&command, " --emit="));
        let check = command.replacen(&emit, " --emit=metadata", 1);
        let cost = |command: &str, phases: &str| {
            let command = format!("exec env FRC_IGOR_PHASES={phases} {command}");
            let mut time = Command::new("/usr/bin/time");
            let output = time.args(["-l", "sh", "-c", &command]).current_dir(&project).output().unwrap();
            let text = String::from_utf8_lossy(&output.stderr);
            assert!(output.status.success(), "{command}\n{text}");
            ["instructions retired", "cycles elapsed"].map(|what| {
                let line = text.lines().find_map(|line| line.trim().strip_suffix(what)).unwrap();
                line.trim().parse::<u64>().unwrap() / 1_000_000
            })
        };
        let (without, with) = ("none", "checked,runtime");
        let found = [cost(&command, without), cost(&command, with), cost(&check, without), cost(&check, with)];
        let [instructions, cycles] = [0, 1].map(|what| found.map(|run| run[what]));
        for (total, found) in total.lock().unwrap().iter_mut().zip([instructions, cycles]) {
            (0..4).for_each(|run| total[run] += found[run]);
        }
        println!("{}", shares(after(&command, " --crate-name "), instructions));
    });
    let [total, cycles] = total.into_inner().unwrap();
    println!("{}\n{}", shares("all", total), shares("all, in cycles", cycles));
    assert!(total[1] * 100 < total[0] * 115, "the export adds 15 per cent or more to a build");
    assert!(total[3] * 100 < total[2] * 115, "the export adds 15 per cent or more to a check");
}

#[cfg(target_os = "macos")]
fn shares(name: &str, [build, build_with, check, check_with]: [u64; 4]) -> String {
    let added = |with: u64, without: u64| (with as f64 / without as f64 - 1.0) * 100.0;
    let (built, checked) = (added(build_with, build), added(check_with, check));
    format!("{name:24} {build:8} {built:+6.1} % {check:8} {checked:+6.1} %")
}

/// The value of an argument in a command.
fn after<'a>(command: &'a str, what: &str) -> &'a str {
    command.split_once(what).map_or("", |(_, rest)| rest.split(' ').next().unwrap())
}

/// Runs a command that Cargo gave to Igor with plain rustc, for its MIR and list of instances.
fn again(command: &str, project: &Path, out: &Path) -> Compiled {
    let after = |what: &str| after(command, what);
    let theirs = after(" --out-dir ");
    // Build scripts and programs have no extra file name. All of them have a folder of their own.
    let file = format!("{}{}", after(" --crate-name "), after("extra-filename="));
    let [.., package, hash, _] = &theirs.split('/').collect::<Vec<_>>()[..] else { panic!("no folder in {command}") };
    let name = format!("{package}-{hash} {}", after(" --crate-name "));
    let out = out.join(format!("{package}-{hash}"));
    std::fs::create_dir_all(&out).unwrap();
    let rustc = plain_rustc().get_program().to_string_lossy().into_owned();
    let command = command.replacen(env!("CARGO_BIN_EXE_frc-igor"), &rustc, 1).replacen(
        &format!(" --out-dir {theirs}"),
        &format!(" --out-dir '{}'", out.display()),
        1,
    );
    let run = |command: String| {
        // Cargo prints its commands quoted for a shell.
        let output = Command::new("sh").args(["-c", &command]).current_dir(project).output().unwrap(); // ubs:ignore
        assert!(output.status.success(), "{command}\n{}", String::from_utf8_lossy(&output.stderr));
        String::from_utf8(output.stdout).unwrap()
    };
    let items = run(format!("{command} -Zprint-mono-items -Csave-temps"));
    // On its own, because rustc divides a crate into other codegen units if it also writes MIR.
    let mir = command.replacen(&format!(" --emit={}", after(" --emit=")), " --emit=mir,llvm-ir", 1);
    run(format!("{mir} -Zmir-include-spans=off"));
    let export = std::fs::read(Path::new(theirs).join(format!("{file}.frcx"))).unwrap();
    let keeps_all = !command.contains(" opt-level=");
    Compiled { name, rustc: out, file, keeps_all, project: true, items, export }
}

#[test]
fn checking_alone_exports_checked_bodies() {
    let out = scratch("check");
    let args = ["--emit=metadata".into(), format!("--out-dir={}", out.display())];
    let output = compile(igor_program(), &CASES[1], &args);
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
    let file = std::fs::read(out.join("constructs.frcx")).unwrap();
    let export = x::Export::open(&file).unwrap();
    assert_eq!(x::Tables::checked(export).map(drop), Ok(()));
    let bodies = export.table::<x::Body>();
    assert!(
        bodies.iter().map(Result::unwrap).all(|body| {
            body.phase == if constructs(&export, &body) { x::Phase::Runtime } else { x::Phase::Checked }
        })
    );
    let meta = export.meta().unwrap();
    assert_eq!(bodies.len(), meta.built + meta.promoted);
    assert_eq!(meta.built, compiled(1).export().meta().unwrap().built);
    assert_eq!(export.table::<x::Instance>().iter().filter(|one| one.as_ref().unwrap().here).count(), 0);
}

/// What Igor recorded about a trait goal.
#[derive(Debug)]
struct Goal {
    rustc: String,
    table: String,
    rule: String,
    goal: String,
}

impl Goal {
    fn is_answered_wrongly(&self) -> bool {
        self.table != "pass" && self.table != self.rustc
    }
}

fn goals(program: &'static str, name: &str, igor: Command) -> Vec<Goal> {
    let case = Case { program, phases: "goals", ..DEFAULT };
    let [ours, theirs] = [name, "rustc"].map(|by| scratch(&format!("goals/{program}/{by}")));
    let args = |out: &Path| ["--emit=metadata".into(), format!("--out-dir={}", out.display())];
    let output = compile(igor, &case, &args(&ours));
    let plain = compile(plain_rustc(), &case, &args(&theirs));
    assert_eq!(output.status.code(), plain.status.code());
    assert_eq!(same_messages(&[plain.stderr, output.stderr]), Ok(()));
    if plain.status.success() {
        let metadata = [&ours, &theirs].map(|out| std::fs::read(out.join(format!("lib{program}.rmeta"))).unwrap());
        assert!(metadata[0] == metadata[1], "{program}: the metadata differs");
    }
    let text = std::fs::read_to_string(ours.join(format!("{program}.goals"))).unwrap();
    let rows = text.lines().skip(1).map(|line| line.split('\t').map(String::from).collect::<Vec<_>>());
    rows.filter(|row| row[0] == "trait")
        .map(|row| Goal { rustc: row[2].clone(), table: row[3].clone(), rule: row[4].clone(), goal: row[11].clone() })
        .collect()
}

#[test]
fn the_table_answers_goals_as_rustc_does() {
    let goals = goals("goals", "igor", igor_program());
    let wrong: Vec<_> = goals.iter().filter(|goal| goal.is_answered_wrongly()).collect();
    assert!(wrong.is_empty(), "{wrong:#?}");
    // The three that were wrong once are asked, and so is something for each rule.
    for part in ["Option<(A, B)>: std::clone::Clone", "CoerceUnsized<&dyn goals::Node>", "Error: std::convert::Into"] {
        assert!(goals.iter().any(|goal| goal.goal.contains(part)), "no goal `{part}` in {goals:#?}");
    }
    let rules: BTreeSet<_> = goals.iter().map(|goal| goal.rule.as_str()).collect();
    for rule in ["scalar", "shared reference", "head", "part", "parts", "where clause", "bound of the type", "impl"] {
        assert!(rules.contains(rule), "no goal for the rule `{rule}`, only {rules:?}");
    }
}

#[test]
fn a_wrong_answer_of_the_table_is_noticed() {
    let right = goals("goals_rejected", "igor", igor_program());
    assert_eq!(right.iter().filter(|goal| goal.is_answered_wrongly()).count(), 0, "{right:#?}");
    for asked in [
        "Cell<u8>: std::marker::Sync",
        "Rc<u8>: std::marker::Send",
        "&mut u8: std::marker::Copy",
        "String: std::marker::Copy",
    ] {
        let found = right.iter().any(|goal| goal.goal.ends_with(asked) && goal.rustc == "no" && goal.table == "no");
        assert!(found, "no goal `{asked}` in {right:#?}");
    }
    let mut igor = igor_program();
    igor.env("FRC_IGOR_WRONG_TABLE", "1");
    let wrong = goals("goals_rejected", "wrong", igor);
    assert!(wrong.iter().any(|goal| goal.is_answered_wrongly() && goal.goal.contains("Cell<u8>")), "{wrong:#?}");
}

#[test]
fn a_program_is_linked_from_what_the_export_names() {
    let out = scratch("linked");
    let compile = |mut compiler: Command, by: &str| {
        let out = out.join(by);
        compiler.current_dir(env!("CARGO_MANIFEST_DIR")).args([
            "tests/programs/linked.rs",
            "--edition=2024",
            "-Csave-temps",
        ]);
        compiler.args(["--emit=link,mir,llvm-ir", "-Zprint-mono-items", "-Zmir-include-spans=off"]);
        compiler.args(["-Zon-broken-pipe=kill", "--out-dir"]).arg(&out);
        let output = compiler.output().unwrap();
        assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
        (out, String::from_utf8(output.stdout).unwrap())
    };
    let (rustc, items) = compile(plain_rustc(), "rustc");
    // Printing the list of items is no reason for Igor to stay silent.
    let (igor, _) = compile(igor_program(), "igor");
    // The program names itself, unlike its file.
    let export = std::fs::read(igor.join("renamed.frcx")).unwrap();
    let (name, file) = ("linked".into(), "renamed".into());
    let of = Compiled { name, rustc, file, keeps_all: true, project: false, items, export };
    assert_eq!(x::Tables::checked(of.export()).map(drop), Ok(()));
    println!("{}", instances(&of).unwrap());
    let export = of.export();
    // rustc calls `lang_start` with the address of `main` first, and last with what to do about closed pipes.
    let entry = export.meta().unwrap().entry.unwrap();
    let symbol = |inst: x::InstId| {
        let instance = export.table::<x::Instance>().get(inst.0).unwrap();
        export.str(instance.symbol.unwrap()).unwrap()
    };
    let llvm = std::fs::read_to_string(of.rustc.join("renamed.ll")).unwrap();
    let main = llvm.split("\ndefine ").find(|function| function.lines().next().unwrap().contains(" @main(")).unwrap();
    let call = main.lines().find(|line| line.contains(&format!("@{}(", symbol(entry.start.unwrap())))).unwrap();
    assert!(call.contains(&format!("(ptr @{}, ", symbol(entry.main))), "{call}");
    assert!(call.contains(&format!(" i8 {})", entry.sigpipe)), "{call} but {}", entry.sigpipe);
    let shims = export.meta().unwrap().shims;
    let named = |part: &str| shims.iter().filter(|shim| export.str(shim.symbol).unwrap().contains(part)).count();
    assert_eq!(
        (named("rust_alloc"), named("rust_dealloc"), named("no_alloc_shim")),
        (2, 1, 1),
        "{} shims",
        shims.len()
    );
}

#[test]
fn a_rejected_crate_leaves_its_errors_and_no_bodies() {
    let out = scratch("rejected");
    let args = ["--emit=metadata".into(), format!("--out-dir={}", out.display())];
    let case = Case { program: "rejected", ..DEFAULT };
    let output = compile(igor_program(), &case, &args);
    let plain = compile(plain_rustc(), &case, &args);
    assert_eq!(output.status.code(), plain.status.code());
    assert_eq!(same_messages(&[plain.stderr.clone(), output.stderr]), Ok(()));
    let plain = plain.stderr;
    let file = std::fs::read(out.join("rejected.frcx")).unwrap();
    let export = x::Export::open(&file).unwrap();
    assert_eq!(x::Tables::checked(export).map(drop), Ok(()));
    assert_eq!(export.meta().unwrap().verdict, x::Verdict::Rejected);
    assert_eq!((export.table::<x::Body>().len(), export.table::<x::Instance>().len()), (0, 0));
    let errors: Vec<_> = export
        .table::<x::Rejection>()
        .iter()
        .map(|error| {
            let error = error.unwrap();
            let place = error.place.map(|at| (export.str(at.file).unwrap(), at.line, at.column));
            (error.code.map(|code| export.str(code).unwrap()), place)
        })
        .collect();
    let file = "tests/programs/rejected.rs";
    let text = String::from_utf8(plain).unwrap();
    let mut lints = 0;
    for error in export.table::<x::Rejection>().iter() {
        let message = export.str(error.unwrap().message).unwrap();
        assert!(text.contains(message), "rustc does not say `{message}`");
        lints += usize::from(message == "unused variable: `nobody_reads_this`");
    }
    assert_eq!(lints, 1);
    let expected = [(Some("E0308"), (file, 5, 5)), (None, (file, 19, 9)), (Some("E0505"), (file, 11, 10))];
    assert_eq!(errors[..3], expected.map(|(code, place)| (code, Some(place))));
}

/// Igor's comparison of types for a program: the number of bodies, the number of those with the same types, and the
/// reasons why others were left out.
fn types(program: &'static str, name: &str, igor: Command) -> (usize, usize, Vec<String>) {
    let edition = if program == "older" { "2021" } else { "2024" };
    let case = Case { program, edition, phases: "types", ..DEFAULT };
    let out = scratch(&format!("types/{name}"));
    // The folder stays from one run to the next. An old answer must not count, and an empty file has no first line.
    let file = out.join(Path::new(program).file_name().unwrap()).with_extension("types");
    std::fs::write(&file, "").unwrap();
    let output = compile(igor, &case, &["--emit=metadata".into(), format!("--out-dir={}", out.display())]);
    assert!(output.status.success(), "{program}: {}", String::from_utf8_lossy(&output.stderr));
    let text = std::fs::read_to_string(&file).unwrap();
    let mut lines = text.lines();
    let counts: Vec<_> = lines.next().unwrap().split('\t').map(|column| column.split(' ').next().unwrap()).collect();
    // The one question about types that Cortex leaves to rustc.
    let lines = lines.filter(|line| !line.contains("\tis frozen: what an opaque type or a coroutine holds\t"));
    (counts[1].parse().unwrap(), counts[2].parse().unwrap(), lines.map(String::from).collect())
}

#[test]
fn cortex_finds_the_same_types_as_rustc() {
    let programs = ["types", "constructs", "shapes", "older"];
    for program in
        programs.into_iter().chain(["../run/data", "../run/ends", "../run/floats", "../run/ints", "../run/maps"])
    {
        let (all, same, left_out) = types(program, "igor", igor_program());
        let mut left_out: Vec<_> = left_out.iter().map(|line| line.splitn(3, '\t').last().unwrap()).collect();
        left_out.sort_unstable();
        // Unstable constructs, inline assembly and closures that are `async`.
        let missing: &[_] = match program {
            "constructs" => &[
                "assembly",
                "async_closure",
                "bare",
                "binders",
                "coroutine",
                "reborrows",
                "tail",
                "{global_asm#0}",
                "{global_asm#1}",
            ],
            _ => &[],
        };
        let missing_here = left_out.iter().map(|what| what.split(':').next().unwrap());
        assert!(missing_here.eq(missing.iter().copied()), "{program}: {left_out:#?}");
        assert_eq!(same, all - missing.len(), "{program}");
        assert!(same > 0, "{program}");
    }
}

#[test]
fn a_wrong_type_of_cortex_is_noticed() {
    let mut igor = igor_program();
    igor.env("FRC_IGOR_WRONG_TYPES", "1");
    let (all, same, left_out) = types("types", "wrong", igor);
    assert!(same < all);
    let found = left_out.iter().any(|line| line.contains("another type") && line.contains("i64 and not i32"));
    assert!(found, "{left_out:#?}");
}

/// Cortex also says about each type whether something happens when a value goes away, whether it is copied, whether there can
/// be one and whether it is frozen. If it does not hear of `T: Copy`, that is noticed.
#[test]
fn a_wrong_answer_about_a_type_is_noticed() {
    let mut igor = igor_program();
    igor.env("FRC_IGOR_WRONG_TYPES", "nature");
    let (all, same, left_out) = types("types", "nature", igor);
    assert_eq!(same, all, "{left_out:#?}");
    for question in ["needs drop", "is copied"] {
        let named = |line: &String| line.contains(&format!("\t{question}: another answer\tT in natures: "));
        assert!(left_out.iter().any(named), "{left_out:#?}");
    }
}

/// The bodies are checked in reverse order as well, and get the same types. If only that run is wrong, it is noticed.
#[test]
fn another_order_is_compared() {
    let mut igor = igor_program();
    igor.env("FRC_IGOR_WRONG_TYPES", "backwards");
    let (all, same, left_out) = types("types", "backwards", igor);
    assert_eq!(same, all, "{left_out:#?}");
    let named = |line: &String| line.contains("another type in reverse order") && line.ends_with("i64 and not i32");
    assert!(!left_out.is_empty() && left_out.iter().any(named), "{left_out:#?}");
}

/// Workers of the compute lane find the same types as the run that was compared with rustc. If only they are wrong,
/// every measurement says so.
#[test]
fn the_replay_notices_other_types() {
    for (name, wrong) in [("replay", None), ("wrong_replay", Some("replay"))] {
        let mut igor = igor_program();
        igor.env("FRC_IGOR_REPLAY", "2");
        if let Some(value) = wrong {
            igor.env("FRC_IGOR_WRONG_TYPES", value);
        }
        let (all, same, lines) = types("types", name, igor);
        assert_eq!(same, all, "{lines:#?}");
        let mut columns: Vec<Vec<&str>> = lines.iter().map(|line| line.split('\t').collect()).collect();
        if cfg!(target_os = "linux") {
            let memory = columns.remove(0);
            assert_eq!((memory[0], memory.len()), ("memory", 3), "{lines:#?}");
            // rustc may find enough free memory for a program this small.
            let [ours, _] = [1, 2].map(|n| memory[n].parse::<u64>().unwrap());
            assert!(ours > 0, "{lines:#?}");
        }
        let (replay, others): (Vec<_>, Vec<_>) = columns.into_iter().partition(|columns| columns[0] == "replay");
        assert!(replay.iter().all(|columns| columns.len() == 13), "{lines:#?}");
        // It says which body it is and what differs.
        let named = |columns: &Vec<&str>| {
            columns[1] == "another type in the replay" && columns[2].ends_with("type: i64 and not i32")
        };
        assert_eq!(others.iter().any(named), wrong.is_some(), "{lines:#?}");
        assert_eq!(others.is_empty(), wrong.is_none(), "{lines:#?}");
        // Two rounds, and in each of them one worker twice at least.
        assert!(replay.len() >= 4, "{lines:#?}");
        for columns in replay {
            let different: usize = columns[11].parse().unwrap();
            assert_eq!(different > 0, wrong.is_some(), "{lines:#?}");
        }
    }
}

/// Where programs run: what the compiler has to know, and what starts them.
#[cfg(all(target_os = "linux", target_env = "gnu"))]
#[derive(Clone, Copy)]
struct Runner {
    name: &'static str,
    compiler: &'static [&'static str],
    start: &'static [&'static str],
}

#[cfg(all(target_os = "linux", target_env = "gnu"))]
const HERE: Runner = Runner { name: "here", compiler: &[], start: &[] };

#[cfg(all(target_os = "linux", target_env = "gnu"))]
const A64: Runner = Runner {
    name: "a64",
    compiler: &["--target=aarch64-unknown-linux-gnu", "-Clinker=aarch64-linux-gnu-gcc"],
    start: &["qemu-aarch64", "-L", "/usr/aarch64-linux-gnu"],
};

/// Reflex's generators, by what `FRC_IGOR_CODEGEN` calls them. The one that starts from Sinew only knows x86-64.
#[cfg(all(target_os = "linux", target_env = "gnu"))]
fn generators(runner: Runner) -> &'static [&'static str] {
    if cfg!(target_arch = "x86_64") && runner.compiler.is_empty() { &["1", "sinew"] } else { &["1"] }
}

/// Builds a program. Igor's messages say who made the code.
#[cfg(all(target_os = "linux", target_env = "gnu"))]
fn built(mut compiler: Command, runner: Runner, program: &str, panic: &str, folder: &str) -> (PathBuf, String) {
    let out = scratch(&format!("run/{}-{folder}", runner.name));
    compiler.args(runner.compiler);
    compiler.current_dir(env!("CARGO_MANIFEST_DIR")).env("RUSTC_ICE", "0").env("FRC_IGOR_TIME", "1");
    compiler.arg(format!("tests/run/{program}.rs")).arg("--edition=2024").arg(format!("-Cpanic={panic}"));
    let output = compiler.arg(format!("--out-dir={}", out.display())).output().unwrap();
    let messages = String::from_utf8(output.stderr).unwrap();
    assert!(output.status.success(), "{program}: {messages}");
    (out.join(program), messages)
}

/// The exit code or the signal. Whether the system dumped the memory of the process as well depends on how many others
/// crash at that moment.
#[cfg(all(target_os = "linux", target_env = "gnu"))]
fn end(status: std::process::ExitStatus) -> [Option<i32>; 2] {
    [status.code(), std::os::unix::process::ExitStatusExt::signal(&status)]
}

/// How a program ends and what it prints, with backtraces. A crash leaves no core file, and an endless recursion ends
/// after 8 MB.
#[cfg(all(target_os = "linux", target_env = "gnu"))]
fn outcome(runner: Runner, program: &Path, args: &[String]) -> ([Option<i32>; 2], String, Vec<String>) {
    let mut command = Command::new("prlimit");
    command.env("RUST_BACKTRACE", "1").args(["--core=1", "--stack=8388608"]).args(runner.start).arg(program).args(args);
    let output = command.output().unwrap();
    let own = format!("{}::", program.file_name().unwrap().display());
    let errors = String::from_utf8(output.stderr).unwrap();
    let lines = errors.lines().filter_map(|line| match line.trim_start().split_once(": ") {
        // LLVM inlines some functions of the standard library, and has one more to catch panics.
        Some((number, frame)) if number.parse::<u32>().is_ok() => {
            frame.contains(&own).then(|| frame.rsplit(" - ").next().unwrap().to_string())
        }
        _ if line.starts_with("     ") => None,
        // The number of a thread differs from run to run.
        _ if line.starts_with("thread '") => {
            let (before, after) = line.split_once(" (").unwrap();
            Some(before.to_string() + after.split_once(')').unwrap().1)
        }
        _ => Some(line.to_string()),
    });
    (end(output.status), String::from_utf8(output.stdout).unwrap(), lines.collect())
}

#[test]
#[cfg(all(target_os = "linux", target_env = "gnu"))]
fn programs_run_the_same_with_code_from_reflex() {
    run_the_same(HERE);
}

#[test]
#[cfg(all(target_os = "linux", target_env = "gnu"))]
#[ignore = "needs aarch64-linux-gnu-gcc, qemu-aarch64 and Rust's standard library for that target"]
fn programs_run_the_same_on_aarch64() {
    run_the_same(A64);
}

/// All that a program prints, with every frame of its backtraces.
#[cfg(all(target_os = "linux", target_env = "gnu"))]
fn traces(runner: Runner, program: &Path, ending: &str) -> Vec<String> {
    let mut command = Command::new("prlimit");
    command.env("RUST_BACKTRACE", "1").arg("--core=1").args(runner.start).arg(program).arg(ending);
    let output = command.output().unwrap();
    let all = String::from_utf8([output.stdout, output.stderr].concat()).unwrap();
    let lines = all.lines().map(|line| {
        // A function that LLVM inlined is there, but its frame has no number. The number of a thread is never the same.
        let line = line.trim_start().trim_start_matches(|c: char| c.is_ascii_digit()).trim_start_matches(": ");
        match line.split_once(" (").zip(line.split_once(") panicked")) {
            Some(((thread, _), (_, rest))) => format!("{thread} panicked{rest}"),
            None => line.to_string(),
        }
    });
    // LLVM needs one more function to catch panics.
    lines.filter(|line| line != "__rust_try").chain([format!("{:?}", end(output.status))]).collect()
}

/// Variables are the only difference between the two kinds of debug information that a backtrace could show.
#[test]
#[cfg(all(target_os = "linux", target_env = "gnu"))]
fn backtraces_name_the_same_lines() {
    trace_the_same(HERE);
}

#[test]
#[cfg(all(target_os = "linux", target_env = "gnu"))]
#[ignore = "needs aarch64-linux-gnu-gcc, qemu-aarch64 and Rust's standard library for that target"]
fn backtraces_name_the_same_lines_on_aarch64() {
    trace_the_same(A64);
}

#[cfg(all(target_os = "linux", target_env = "gnu"))]
fn trace_the_same(runner: Runner) {
    std::thread::scope(|scope| {
        // A dev build inlines only functions of the standard library, and none into a function in a section of its own.
        for (panic, inlines) in [("abort", "-Zinline-mir=no"), ("unwind", "-Zinline-mir=yes")] {
            scope.spawn(move || {
                let ours = generators(runner).iter().map(|by| {
                    let mut igor = igor_program();
                    igor.env("FRC_IGOR_CODEGEN", by).args(["-Cdebuginfo=2", inlines]);
                    let (ours, messages) = built(igor, runner, "lines", panic, &format!("reflex-{by}-{panic}"));
                    // The older one has no code for functions in sections of their own.
                    let left = if *by == "1" { 3 } else { 0 };
                    let expected = format!("llvm {left}, debug information without variables and types");
                    assert!(messages.contains(&expected), "{messages}");
                    ours
                });
                let ours: Vec<PathBuf> = ours.collect();
                let mut rustc = plain_rustc();
                rustc.args(["-Cdebuginfo=2", inlines]);
                let (theirs, _) = built(rustc, runner, "lines", panic, &format!("rustc-{panic}"));
                for_each(&numbers(7), 2, |_, ending| {
                    let theirs = traces(runner, &theirs, ending);
                    assert!(theirs.len() > 400, "{theirs:?}");
                    for program in &ours {
                        let ours = traces(runner, program, ending);
                        let first = ours.iter().zip(&theirs).position(|(a, b)| a != b);
                        let near = |all: &[String]| first.map(|at| all[at.saturating_sub(3)..=at].join("\n"));
                        assert_eq!(near(&ours), near(&theirs), "{} {ending}", program.display());
                        assert_eq!(ours.len(), theirs.len(), "{} {ending}", program.display());
                    }
                });
            });
        }
    });
}

/// The arguments that make a program end in each of its ways. Each program is run by two threads and no more: Linux may
/// have a limit for processes that crash at the same time, and qemu always gets as far as the system's crash handler.
#[cfg(all(target_os = "linux", target_env = "gnu"))]
fn numbers(last: u32) -> Vec<String> {
    (0..=last).map(|number| number.to_string()).collect()
}

#[cfg(all(target_os = "linux", target_env = "gnu"))]
fn run_the_same(runner: Runner) {
    std::thread::scope(|scope| {
        // The last numbers say how many functions LLVM generates at least, for each of the generators, and on AArch64. The
        // older one has no code that makes an enum from 128 bits, none for inline assembly, and no message for types
        // without values. Two of the programs do nothing on AArch64.
        let programs = [
            ("assembly", 2, [13, 0], 0),
            ("atomics", 0, [0, 0], 0),
            ("data", 0, [0, 0], 0),
            ("floats", 0, [0, 0], 0),
            ("ints", 0, [2, 0], 2),
            ("maps", 0, [0, 0], 0),
            ("packed", 0, [0, 0], 0),
            ("ends", 29, [6, 0], 6),
            ("panics", 9, [0, 0], 0),
            ("processor", 0, [100, 0], 0),
            ("shared", 1, [3, 1], 3),
            ("weak", 0, [0, 0], 0),
        ];
        let is_x64 = generators(runner).len() == 2;
        for (program, endings, left, on_arm) in programs {
            let left = if is_x64 { left } else { [on_arm, 0] };
            for panic in ["abort", "unwind"] {
                // In one of the two, functions are inlined as in an optimized build.
                let inlines = if panic == "unwind" { "-Zinline-mir=yes" } else { "-Zinline-mir=no" };
                scope.spawn(move || {
                    let ours = generators(runner).iter().zip(left).map(|(by, left)| {
                        let mut igor = igor_program();
                        igor.env("FRC_IGOR_CODEGEN", by).arg(inlines);
                        let (ours, messages) = built(igor, runner, program, panic, &format!("reflex-{by}-{panic}"));
                        let about = format!("{program} {panic} {by}: {messages}");
                        let number = |before: &str, after: &str| {
                            let (_, rest) = messages.split_once(before)?;
                            rest.split_once(after)?.0.parse::<u32>().ok()
                        };
                        assert_ne!(number(&format!("igor: {program} reflex "), " functions ").expect(&about), 0);
                        // Of several inlined functions, one is left.
                        let least = if panic == "unwind" { left.min(1) } else { left };
                        assert!(
                            number(" us, llvm ", "\n").is_some_and(|n| n >= least && (n > 0) == (left > 0)),
                            "{about}"
                        );
                        ours
                    });
                    let ours: Vec<PathBuf> = ours.collect();
                    let mut rustc = plain_rustc();
                    rustc.arg(inlines);
                    let (theirs, _) = built(rustc, runner, program, panic, &format!("rustc-{panic}"));
                    for_each(&numbers(endings), 2, |_, ending| {
                        let args = [ending.to_string()];
                        let theirs = outcome(runner, &theirs, &args);
                        for ours in &ours {
                            assert_eq!(outcome(runner, ours, &args), theirs, "{} {ending}", ours.display());
                        }
                    });
                });
            }
        }
    });
}

/// The bodies in an export always have these checks. Whoever makes the code has to drop them if the build does not want them.
#[test]
#[cfg(all(target_os = "linux", target_env = "gnu"))]
fn arithmetic_wraps_if_the_build_says_so() {
    let program = |mut compiler: Command, folder: &str, checks: &str| {
        compiler.arg(format!("-Coverflow-checks={checks}"));
        built(compiler, HERE, "wraps", "unwind", &format!("{folder}-{checks}"))
    };
    let theirs = ["no", "yes"].map(|checks| program(plain_rustc(), "rustc", checks).0);
    let endings = |program: &Path| -> Vec<_> {
        numbers(5).iter().map(|ending| outcome(HERE, program, std::slice::from_ref(ending))).collect()
    };
    let expected = theirs.each_ref().map(|program| endings(program));
    // Without the checks only what no option turns off ends the program, and with them the first line does.
    let codes = expected.each_ref().map(|all| all.iter().map(|one| one.0[0]).collect::<Vec<_>>());
    assert_eq!(codes[0], [Some(0), Some(101), Some(101), Some(101), Some(101), Some(101)]);
    assert_eq!(codes[1], [Some(101); 6]);
    for by in generators(HERE) {
        for (checks, expected) in ["no", "yes"].into_iter().zip(&expected) {
            let mut igor = igor_program();
            igor.env("FRC_IGOR_CODEGEN", by);
            let (ours, messages) = program(igor, &format!("reflex-{by}"), checks);
            assert!(messages.contains("igor: wraps reflex ") && messages.contains(" us, llvm 0\n"), "{messages}");
            assert_eq!(&endings(&ours), expected, "{by} {checks}");
        }
    }
}

/// Both generators, one after the other, with one folder for what `rustc` wants to use again. They leave different functions
/// to LLVM, and `rustc` checks that everything it remembers is what it would find out now.
#[test]
#[cfg(all(target_os = "linux", target_env = "gnu", target_arch = "x86_64"))]
fn what_rustc_remembers_is_for_one_generator() {
    // Nobody else has used this one.
    let folder = scratch(&format!("run/remembered-{}", std::process::id()));
    let outcomes = |program: &Path| -> Vec<_> {
        numbers(2).iter().map(|ending| outcome(HERE, program, std::slice::from_ref(ending))).collect()
    };
    let (theirs, _) = built(plain_rustc(), HERE, "assembly", "unwind", "rustc-remembered");
    let theirs = outcomes(&theirs);
    let mut left = Vec::new();
    for by in ["1", "sinew", "1", "sinew"] {
        let mut igor = igor_program();
        igor.env("FRC_IGOR_CODEGEN", by).arg("-Zincremental-verify-ich");
        igor.arg(format!("-Cincremental={}", folder.display()));
        let (ours, messages) = built(igor, HERE, "assembly", "unwind", "reflex-remembered");
        let (_, count) = messages.split_once(" us, llvm ").unwrap();
        left.push(count.split(|c: char| !c.is_ascii_digit()).next().unwrap().to_string());
        assert_eq!(outcomes(&ours), theirs, "{by}: {messages}");
    }
    assert!(left[0] == left[2] && left[1] == left[3] && left[0] != "0" && left[1] == "0", "{left:?}");
    for start in ["igor-1-", "igor-sinew-"] {
        let mut names = std::fs::read_dir(&folder).unwrap().map(|entry| entry.unwrap().file_name());
        assert!(names.any(|name| name.as_encoded_bytes().starts_with(start.as_bytes())), "no folder {start}");
    }
}

/// An edit can give a function to LLVM or take it back. `rustc` sees no difference between these programs until it looks
/// at the code: they have the same functions, and each has as many statements as before.
#[test]
#[cfg(all(target_os = "linux", target_env = "gnu", target_arch = "x86_64"))]
fn an_edit_changes_what_llvm_makes() {
    let folder = scratch(&format!("run/edited-{}", std::process::id()));
    let (source, program) = (folder.join("edited.rs"), folder.join("edited"));
    // The generator has no code for directives.
    for left in [[false, false], [true, false], [true, true], [false, true], [false, false]] {
        let functions = ["first", "second"].iter().zip(left).enumerate().map(|(n, (name, is_left))| {
            let text = if is_left { format!(".byte 0xb8, {n}, 0, 0, 0") } else { format!("mov eax, {n}") };
            format!("fn {name}() -> u32 {{ let x; unsafe {{ std::arch::asm!(\"{text}\", out(\"eax\") x) }}; x }}\n")
        });
        let main = "fn main() { println!(\"{} {}\", first(), second()); }\n";
        std::fs::write(&source, functions.collect::<String>() + main).unwrap();
        let mut igor = igor_program();
        igor.env("RUSTC_ICE", "0").env("FRC_IGOR_TIME", "1").env("FRC_IGOR_CODEGEN", "sinew").arg(&source);
        igor.arg("--edition=2024").arg(format!("-Cincremental={}", folder.join("kept").display()));
        let output = igor.arg("-o").arg(&program).output().unwrap();
        let messages = String::from_utf8(output.stderr).unwrap();
        assert!(output.status.success(), "{left:?}: {messages}");
        let named = ["first", "second"].map(|name| messages.contains(&format!("{name}: ")));
        assert_eq!(named, left, "{messages}");
        assert_eq!(outcome(HERE, &program, &[]), ([Some(0), None], "0 1\n".to_owned(), Vec::new()), "{left:?}");
    }
}

/// A program with what can connect the parts of a crate: each module has one of its own, and generic functions are in a
/// second one.
const CONNECTED: &str = r#"
use std::fmt::Debug;

mod shapes {
    pub const SIDES: usize = 4;
    pub static NAMES: [&str; 2] = ["square", "circle"];
    pub static COUNT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(10);
    thread_local!(pub static LAST: std::cell::Cell<u32> = const { std::cell::Cell::new(7) });

    pub struct Shape {
        pub name: &'static str,
        pub size: u32,
    }

    pub trait Area {
        fn area(&self) -> u32;
        fn twice(&self) -> u32 { self.area() * crate::tools::small(1) }
    }

    impl Area for Shape {
        fn area(&self) -> u32 { self.size * self.size }
    }

    impl Drop for Shape {
        fn drop(&mut self) { LAST.set(LAST.get() + self.size) }
    }
}

mod tools {
    #[inline(always)]
    pub fn small(n: u32) -> u32 { n + 1 }

    pub fn largest<T: Copy + PartialOrd>(all: &[T]) -> T {
        let mut best = all[0];
        for one in all { if *one > best { best = *one } }
        best
    }

    pub fn apply(f: impl Fn(u32) -> u32, n: u32) -> u32 { f(f(n)) }

    #[track_caller]
    pub fn place() -> u32 { std::panic::Location::caller().line() }
}

mod work {
    use crate::{shapes::{self, Area, Shape}, tools};

    pub fn all() -> Vec<u32> {
        let shape = Shape { name: shapes::NAMES[0], size: shapes::SIDES as u32 };
        let more: Box<dyn Area> = Box::new(Shape { name: shapes::NAMES[1], size: 3 });
        let factor = tools::small(1);
        vec![shape.twice(), more.area(), tools::largest(&[3, 9, 2]), tools::apply(|n| n * factor, 5), tools::place()]
    }

    pub fn fails(n: usize) -> u32 { [1, 2, 3][n] }
}

fn show<T: Debug>(what: T) { println!("{what:?}") }

fn main() {
    show(work::all());
    show((shapes::COUNT.load(std::sync::atomic::Ordering::Relaxed), shapes::LAST.get(), shapes::NAMES));
    show(tools::largest(&[1.5, 0.5]));
    show(std::panic::catch_unwind(|| work::fails(std::env::args().count() + 2)).is_err());
}
"#;

/// After each edit, an incremental build makes the same bytes as a build from nothing, and the program does what
/// `rustc`'s does. So nothing was wrong with any object file that was used again.
#[test]
#[cfg(all(target_os = "linux", target_env = "gnu", target_arch = "x86_64"))]
fn after_an_edit_the_program_is_the_one_built_from_nothing() {
    let by_llvm = "{ unsafe { std::arch::asm!(\".byte 0x90\") }; ";
    let (area, small) = (format!("{by_llvm}self.size * self.size }}"), format!("{by_llvm}n + 1 }}"));
    let odd = format!("#[unsafe(export_name = \"odd: name\")] pub fn fails(n: usize) -> u32 {by_llvm}");
    let odd = ("pub fn fails(n: usize) -> u32 { ", odd.as_str());
    let edits = [
        ("", ""),
        // In a function, in a generic one, in one that is inlined everywhere, in a closure, and in a default method.
        ("size: 3 }", "size: 5 }"),
        ("let mut best = all[0];", "let mut best = all[all.len() - 1];"),
        ("{ n + 1 }", "{ n + 2 }"),
        ("|n| n * factor", "|n| n + factor"),
        ("self.area() * ", "self.area() + "),
        // What others read: a constant, statics, a thread-local one.
        ("SIDES: usize = 4", "SIDES: usize = 6"),
        ("\"circle\"]", "\"round\"]"),
        ("AtomicUsize::new(10)", "AtomicUsize::new(11)"),
        ("Cell::new(7)", "Cell::new(8)"),
        // Another layout, another signature, something that is no longer dropped.
        ("pub struct Shape", "#[repr(align(64))]\n    pub struct Shape"),
        ("fails(n: usize) -> u32", "fails(n: usize) -> u64"),
        ("impl Drop for Shape", "impl Shape"),
        // All places move, and then some of them do.
        ("use std::fmt::Debug;", "\n\nuse std::fmt::Debug;"),
        ("    pub fn fails", "\n    pub fn fails"),
        ("        let", "            let"),
        // A function more, one that is gone, another name, and the same ones in another order.
        ("fn show<", "fn more() { show(3u8) }\n\nfn show<"),
        ("    show(tools::largest(&[1.5, 0.5]));\n", ""),
        ("apply", "use_twice"),
        ("    show(work::all());\n", "    show(tools::largest(&[2.5f32, 0.5]));\n    show(work::all());\n"),
        // Functions for LLVM: one that nobody can leave out, and one of which each part has a copy. Then all parts stay as
        // they are, and LLVM has to make its function all the same.
        ("{ n + 1 }", &small),
        ("{ self.size * self.size }", &area),
        ("{ self.size * self.size }", &area),
        odd,
        odd,
        ("", ""),
        // The same text in a file with another name, which is in the debug information of all parts.
        ("", ""),
    ];
    let folder = scratch(&format!("run/parts-{}", std::process::id()));
    let (program, last) = (folder.join("connected"), edits.len() - 1);
    let build = |mut compiler: Command, source: &Path, kept: &str| {
        compiler.env("RUSTC_ICE", "0").env("FRC_IGOR_TIME", "1").env("FRC_IGOR_CODEGEN", "sinew").arg(source);
        compiler.args(["--crate-name=connected", "--edition=2024", "-g", "-o"]).arg(&program);
        let output = compiler.arg(format!("-Cincremental={}", folder.join(kept).display())).output().unwrap();
        let messages = String::from_utf8(output.stderr).unwrap();
        assert!(output.status.success(), "{messages}");
        (std::fs::read(&program).unwrap(), outcome(HERE, &program, &[]), messages)
    };
    for (n, (before, after)) in edits.into_iter().enumerate() {
        let found = CONNECTED.matches(before).count();
        assert!(before.is_empty() || found > 0, "{before}");
        let text = if before.is_empty() { CONNECTED.to_owned() } else { CONNECTED.replace(before, after) };
        let source = folder.join(if n < last { "connected.rs" } else { "renamed.rs" });
        std::fs::write(&source, text).unwrap();
        let mut igor = igor_program();
        igor.arg("-Zincremental-verify-ich");
        let (ours, does, messages) = build(igor, &source, "kept");
        let (fresh, _, _) = build(igor_program(), &source, &format!("fresh-{n}"));
        assert!(ours == fresh, "{n} {after}: other bytes than from nothing: {messages}");
        assert_eq!(does, build(plain_rustc(), &source, "rustc").1, "{after}: {messages}");
        // No edit concerns what this program has of the standard library.
        assert_eq!(messages.contains(" parts are old"), n > 0 && n < last, "{after}: {messages}");
        let left = messages.contains("the directive `.byte`");
        assert_eq!(left, after.contains(".byte"), "{after}: {messages}");
    }
}

/// If `main` comes from another crate, the first part of this one starts it, and no other.
#[test]
#[cfg(all(target_os = "linux", target_env = "gnu", target_arch = "x86_64"))]
fn one_part_starts_a_main_from_elsewhere() {
    let folder = scratch(&format!("run/starts-{}", std::process::id()));
    let build = |name: &str, text: &str, more: &str| {
        let source = folder.join(name).with_extension("rs");
        std::fs::write(&source, text).unwrap();
        let mut igor = igor_program();
        igor.env("FRC_IGOR_TIME", "1").env("FRC_IGOR_CODEGEN", "sinew").arg(&source).arg(more);
        igor.args(["--edition=2024", "-Cembed-bitcode=no", "-g", "--out-dir"]).arg(&folder);
        let output = igor.arg(format!("-Cincremental={}", folder.join("kept").display())).output().unwrap();
        let messages = String::from_utf8(output.stderr).unwrap();
        assert!(output.status.success(), "{messages}");
        messages
    };
    build("starts", "pub fn main() { println!(\"{:?}\", vec![1]) }", "--crate-type=rlib");
    let library = format!("--extern=starts={}", folder.join("libstarts.rlib").display());
    for (value, changed) in [(1, None), (1, Some(0)), (2, Some(1))] {
        // The functions of `core` are in parts by module, so `min` has one that hardly knows any type.
        let text = format!(
            "mod one {{ #[unsafe(no_mangle)] extern \"C\" fn in_one() -> u32 {{ {value} }} }}\n\
             mod two {{\n    use std::num::NonZero;\n    #[unsafe(no_mangle)]\n    \
             extern \"C\" fn in_two(a: NonZero<usize>, b: NonZero<usize>) -> NonZero<usize> {{ a.min(b) }}\n}}\n\
             pub use starts::main;\n"
        );
        let messages = build("started", &text, &library);
        assert!(messages.contains(" us, llvm 0,"), "{messages}");
        let counts = messages.split_once(" parts are old").and_then(|(before, _)| before.rsplit_once(", "));
        let counts = counts.map(|(_, counts)| counts.split_once(" of ").unwrap());
        let counts = counts.map(|(old, all)| all.parse::<u32>().unwrap() - old.parse::<u32>().unwrap());
        assert_eq!(counts, changed, "{messages}");
        assert_eq!(outcome(HERE, &folder.join("started"), &[]), ([Some(0), None], "[1]\n".to_owned(), Vec::new()));
    }
}

/// The cores share the functions of a crate in another way each time. Nobody can see that in the program.
#[test]
#[cfg(all(target_os = "linux", target_env = "gnu", target_arch = "x86_64"))]
fn the_program_is_the_same_on_any_number_of_cores() {
    let status = std::fs::read_to_string("/proc/self/status").unwrap();
    let allowed = status.lines().find_map(|line| line.strip_prefix("Cpus_allowed_list:")).unwrap().trim();
    let first = allowed.split(['-', ',']).next().unwrap();
    let programs = [allowed, first, allowed, allowed].map(|cores| {
        let mut igor = Command::new("taskset");
        igor.args(["--cpu-list", cores, env!("CARGO_BIN_EXE_frc-igor"), "-g"]).env("FRC_IGOR_CODEGEN", "sinew");
        let (program, messages) = built(igor, HERE, "maps", "unwind", "reflex-cores");
        // Igor does small crates on one core.
        let functions = messages.split_once("igor: maps reflex ").expect(&messages).1.split_once(" functions ");
        assert!(functions.unwrap().0.parse::<u32>().unwrap() > 200, "{messages}");
        std::fs::read(program).unwrap()
    });
    // Not `assert_eq!`, which would print all of them.
    let same: Vec<bool> = programs.iter().map(|program| *program == programs[0]).collect();
    assert_eq!(same, [true; 4]);
}

/// In a program, the linker makes up for an address that was wrongly taken as near. In a shared library, it refuses it.
#[test]
#[cfg(all(target_os = "linux", target_env = "gnu"))]
fn a_shared_library_finds_what_lies_elsewhere() {
    // LLVM makes the code of shared libraries, but not that of other crates in them.
    let library = |mut compiler: Command, folder: &str| {
        compiler.args(["--crate-type=rlib", "-Cembed-bitcode=no"]);
        let (path, messages) = built(compiler, HERE, "library", "unwind", folder);
        let mut shell = plain_rustc();
        shell.args(["--crate-type=cdylib", "--extern"]);
        shell.arg(format!("library={}", path.with_file_name("liblibrary.rlib").display()));
        let (path, _) = built(shell, HERE, "shell", "unwind", folder);
        (path.with_file_name("libshell.so"), messages)
    };
    let mut rustc = plain_rustc();
    rustc.arg("-Zexport-executable-symbols");
    let (loads, _) = built(rustc, HERE, "loads", "unwind", "rustc-unwind");
    let printed = |library: PathBuf| outcome(HERE, &loads, &[library.display().to_string()]);

    let theirs = printed(library(plain_rustc(), "rustc-unwind").0);
    assert_eq!((theirs.0, theirs.1.lines().count()), ([Some(0), None], 8), "{theirs:?}");
    // With its own function `who`, the library would get less than this.
    assert!(theirs.1.lines().all(|line| line.parse::<i32>().unwrap() > 100_000), "{theirs:?}");
    for by in generators(HERE) {
        let mut igor = igor_program();
        igor.env("FRC_IGOR_CODEGEN", by);
        let (ours, messages) = library(igor, &format!("reflex-{by}-unwind"));
        assert!(messages.contains("igor: library reflex ") && messages.contains(" us, llvm 0\n"), "{messages}");
        // Code of the other generator would say nothing about this one.
        assert!(!messages.contains("    not "), "{messages}");
        assert_eq!(printed(ours), theirs, "{by}");
    }
}

#[test]
#[cfg(all(target_os = "linux", target_env = "gnu"))]
fn llvm_makes_the_code_that_reflex_cannot() {
    let mut igor = igor_program();
    igor.env("FRC_IGOR_CODEGEN", "1");
    igor.arg("-Copt-level=1");
    let (program, messages) = built(igor, HERE, "ends", "unwind", "llvm");
    assert!(messages.contains("igor: ends llvm because of optimization"), "{messages}");
    assert_eq!(outcome(HERE, &program, &["17".into()]).0, [Some(3), None]);

    let theirs = outcome(HERE, &built(plain_rustc(), HERE, "replaceable", "unwind", "rustc-unwind").0, &[]);
    assert_eq!((theirs.0, theirs.1.lines().count()), ([Some(0), None], 1), "{theirs:?}");
    for by in generators(HERE) {
        let mut igor = igor_program();
        igor.env("FRC_IGOR_CODEGEN", by);
        let (ours, messages) = built(igor, HERE, "replaceable", "unwind", &format!("reflex-{by}-unwind"));
        let why = "an item that other crates know by a second name";
        assert!(messages.contains(&format!("igor: replaceable llvm because of {why}\n")), "{messages}");
        assert_eq!(outcome(HERE, &ours, &[]), theirs, "{by}");
    }
}

/// Each side of a call has to know where the other one puts things. Here two compilers make them, and both crates call
/// functions of the other one.
#[test]
#[cfg(all(target_os = "linux", target_env = "gnu"))]
fn values_pass_between_the_code_of_two_compilers() {
    let compiler = |by: &str| {
        let mut igor = igor_program();
        igor.env("FRC_IGOR_CODEGEN", by);
        if by == "rustc" { plain_rustc() } else { igor }
    };
    let printed = |[library, program]: [&str; 2]| {
        let folder = format!("{library}-{program}-unwind");
        let mut first = compiler(library);
        first.args(["--crate-type=rlib", "-Cembed-bitcode=no"]);
        let (path, about_library) = built(first, HERE, "passing", "unwind", &folder);
        let mut second = compiler(program);
        second.arg(format!("--extern=passing={}", path.with_file_name("libpassing.rlib").display()));
        let (path, about_program) = built(second, HERE, "passes", "unwind", &folder);
        for (by, name, messages) in [(library, "passing", about_library), (program, "passes", about_program)] {
            assert!(by == "rustc" || messages.contains(&format!("igor: {name} reflex ")), "{messages}");
        }
        outcome(HERE, &path, &[])
    };
    let theirs = printed(["rustc"; 2]);
    assert_eq!((theirs.0, theirs.1.lines().next()), ([Some(0), None], Some("misplaced: [0, 0, 0]")), "{theirs:?}");
    assert!(theirs.1.lines().count() > 250, "{theirs:?}");
    let mut wrong = Vec::new();
    for by in generators(HERE) {
        for pair in [[by, "rustc"], ["rustc", by]] {
            let ours = printed(pair);
            let same = ours.1.lines().zip(theirs.1.lines()).take_while(|(ours, theirs)| ours == theirs).count();
            if ours != theirs {
                let next = |of: &str| of.lines().nth(same).map(str::to_string);
                wrong.push((pair, ours.0, next(&ours.1), next(&theirs.1)));
            }
        }
    }
    assert!(wrong.is_empty(), "{wrong:#?}");
}

/// Reflex knows nothing of these options. Whoever asks for one, often for protection, has to get it.
#[test]
#[cfg(all(target_os = "linux", target_env = "gnu", target_arch = "x86_64"))]
fn llvm_makes_the_code_for_options_that_reflex_does_not_know() {
    let library = |option: Option<&str>| {
        let mut igor = igor_program();
        igor.current_dir(env!("CARGO_MANIFEST_DIR")).env("RUSTC_ICE", "0");
        igor.envs([("FRC_IGOR_CODEGEN", "1"), ("FRC_IGOR_TIME", "1")]).arg("-Cembed-bitcode=no").args(option);
        let name = option.unwrap_or("none").replace(['=', '/', ' '], "-");
        let out = scratch("options").join(name);
        std::fs::create_dir_all(&out).unwrap();
        igor.args(["tests/run/maps.rs", "--edition=2024", "--crate-type=rlib"]);
        let messages = igor.arg("--out-dir").arg(out).output().unwrap().stderr;
        String::from_utf8(messages).unwrap()
    };
    let options = [
        ("-Zstack-protector=all", "a stack protector"),
        ("-Zcf-protection=full", "control-flow protection"),
        ("-Zfunction-return=thunk-extern", "another way to return"),
        ("-Zinstrument-mcount", "calls of mcount"),
        ("-Zinstrument-xray", "XRay"),
        ("-Zpatchable-function-entry=8", "patchable functions"),
        ("-Zdefault-visibility=hidden", "another visibility of symbols"),
        ("-Zmin-function-alignment=32", "an alignment of functions"),
        ("-Zemit-stack-sizes", "a list of stack sizes"),
        ("-Ccode-model=large", "another code model"),
        ("-Cpasses=mem2reg", "passes of LLVM"),
        ("-Cllvm-args=-enable-misched", "options of LLVM"),
        ("-Cembed-bitcode=yes", "what other crates need for optimization"),
    ];
    std::thread::scope(|scope| {
        scope.spawn(|| assert!(library(None).contains("igor: maps reflex ")));
        for (option, why) in options {
            scope.spawn(move || {
                let messages = library(Some(option));
                assert!(messages.contains(&format!("igor: maps llvm because of {why}\n")), "{option}: {messages}");
            });
        }
    });

    let profiles = scratch("options").join(format!("profiles-{}", std::process::id()));
    let mut igor = igor_program();
    igor.env("FRC_IGOR_CODEGEN", "1").arg(format!("-Cprofile-generate={}", profiles.display()));
    let (program, messages) = built(igor, HERE, "maps", "unwind", "profile");
    assert!(messages.contains("igor: maps llvm because of a profile to write"), "{messages}");
    assert_eq!(outcome(HERE, &program, &[]).0, [Some(0), None]);
    assert!(std::fs::read_dir(profiles).unwrap().count() > 0, "the program wrote no profile");
}
