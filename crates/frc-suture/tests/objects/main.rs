//! Objects and archives, read by Suture and by `llvm-readobj` of the pinned toolchain, which never sees our code.
//!
//! The inputs come from `llc` and `llvm-ar` of the same toolchain, so these tests need no C compiler and run on every
//! host. On Linux the standard library is read as well. `FRC_OBJECTS=<folders> cargo test -p frc-suture --test objects --
//! --ignored --nocapture` takes all objects and archives in other folders, such as the target folder of a project.

#[allow(dead_code)]
#[path = "../chain/mod.rs"]
mod chain;

use chain::Random;
use frc_suture::archive::{Member, members};
use frc_suture::object::{Binding, Fault, Object, Place, SymbolKind};
use std::collections::BTreeMap;
use std::ffi::OsStr;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::{env, fs};

const TRIPLES: [&str; 2] = ["x86_64-unknown-linux-gnu", "aarch64-unknown-linux-gnu"];

/// What LLVM's IR cannot say.
const ASSEMBLY: &str = r#"
.globl fixed
fixed = 0x123456789
.text
.type chooser,%gnu_indirect_function
chooser: ret
.data
.type only_one,%gnu_unique_object
only_one: .long 1
.section .linked,"ao",%progbits,.text
.long 1
.section .kept,"aR",%progbits
.quad fixed - 5
.section .not_loaded,"MSe",%progbits,1
.asciz "x"
"#;

fn run(tool: &Path, args: &[&OsStr]) -> String {
    let out = Command::new(tool).args(args).output(); // ubs:ignore[rust.security.command-executable]
    let out = out.unwrap_or_else(|error| panic!("{}: {error}", tool.display()));
    assert!(out.status.success(), "{}: {}", tool.display(), String::from_utf8_lossy(&out.stderr));
    String::from_utf8_lossy(&out.stdout).into_owned()
}

fn sysroot() -> PathBuf {
    let rustc = env::var_os("RUSTC").unwrap_or_else(|| "rustc".into());
    run(Path::new(&rustc), &["--print".as_ref(), "sysroot".as_ref()]).trim().into()
}

/// A tool of the toolchain. Without it nothing has been checked, so the test fails.
fn tool(name: &str) -> PathBuf {
    let rustc = env::var_os("RUSTC").unwrap_or_else(|| "rustc".into());
    let version = run(Path::new(&rustc), &["-vV".as_ref()]);
    let host = version.lines().find_map(|line| line.strip_prefix("host: ")).unwrap();
    let tool = sysroot().join("lib/rustlib").join(host).join("bin").join(name);
    assert!(tool.exists(), "no {}: rustup component add llvm-tools", tool.display());
    tool
}

/// A folder for one test. It may have files of an earlier run, so a test writes whatever it reads.
fn folder(name: &str) -> PathBuf {
    let folder = Path::new(env!("CARGO_TARGET_TMPDIR")).join("objects").join(name);
    fs::create_dir_all(&folder).unwrap();
    folder
}

/// The object that `llc` makes of some IR and some lines for the assembler.
fn compile(folder: &Path, name: &str, triple: &str, options: &[&str], ir: &str, assembly: &str) -> Vec<u8> {
    let mut source = ir.to_owned();
    for line in assembly.lines() {
        writeln!(source, "module asm \"{}\"", line.replace('"', "\\22")).unwrap();
    }
    let (from, to) = (folder.join(format!("{name}.ll")), folder.join(format!("{name}.o")));
    fs::write(&from, source).unwrap();
    let triple = format!("-mtriple={triple}");
    let mut args: Vec<&OsStr> = vec!["-filetype=obj".as_ref(), triple.as_ref(), "-o".as_ref(), to.as_ref()];
    args.extend(options.iter().map(OsStr::new));
    args.push(from.as_ref());
    run(&tool("llc"), &args);
    fs::read(to).unwrap()
}

/// Everything in an object, one line for each thing.
type Listing = BTreeMap<&'static str, Vec<String>>;

fn text(name: &[u8]) -> String {
    String::from_utf8_lossy(name).into_owned()
}

/// What Suture finds.
fn ours(file: &[u8]) -> Result<Listing, Fault> {
    let object = Object::read(file)?;
    let mut out = Listing::new();
    let mut add = |what, line| out.entry(what).or_default().push(line);
    for (n, section) in object.sections.iter().enumerate() {
        let frc_suture::object::Section { kind, flags, size, align, link, info, entry, .. } = *section;
        let name = text(section.name);
        add("section", format!("{n} {name} {kind:#x} {flags:#x} {size} {link} {info} {align} {entry}"));
        // SHT_NULL and SHT_NOBITS have no contents.
        if !matches!(kind, 0 | 8) {
            assert_eq!(section.bytes.len() as u64, size);
            let start = section.bytes.as_ptr() as usize - file.as_ptr() as usize;
            add("contents", format!("{n} {start:#x}"));
        }
        // LLVM goes through the tables (SHT_RELA), and names their numbers.
        if kind == 4 {
            assert_eq!(object.sections[info as usize].relocations, Some(n as u32));
            for relocation in object.relocations(info as usize) {
                let relocation = relocation?;
                let (at, kind, symbol) = (relocation.at, relocation.kind, relocation.symbol);
                add("relocation", format!("{n} {at:#x} {kind} {symbol} {:#x}", relocation.addend));
            }
        }
    }
    for n in 0..object.symbol_count() as u32 {
        let symbol = object.symbol(n)?;
        let mut name = text(symbol.name);
        let place = match symbol.place {
            Place::Undefined => 0,
            Place::Absolute => 0xfff1,
            Place::Common => 0xfff2,
            Place::Section(section) => {
                // LLVM shows the name of the section.
                if symbol.kind == SymbolKind::Section && name.is_empty() {
                    name = text(object.sections[section as usize].name);
                }
                section
            }
        };
        let binding = match symbol.binding {
            Binding::Local => 0,
            Binding::Global => 1,
            Binding::Weak => 2,
            Binding::Unique => 10,
        };
        let kind = match symbol.kind {
            SymbolKind::Unknown => 0,
            SymbolKind::Data => 1,
            SymbolKind::Function => 2,
            SymbolKind::Section => 3,
            SymbolKind::File => 4,
            SymbolKind::Common => 5,
            SymbolKind::ThreadLocal => 6,
            SymbolKind::Indirect => 10,
        };
        let (value, size, other) = (symbol.value, symbol.size, symbol.other);
        add("symbol", format!("{n} {name} {value:#x} {size} {binding} {kind} {other} {place:#x}"));
    }
    for group in object.groups() {
        let group = group?;
        add("group", format!("{} {} {:?}", text(group.name), group.is_shared, group.sections));
    }
    Ok(out)
}

/// The number in the parentheses at the end of `name (number)`, and the name.
fn numbered(field: &str) -> (&str, u64) {
    let (name, rest) = field.rsplit_once('(').unwrap_or_else(|| panic!("no number in {field}"));
    (name.trim(), value(rest.strip_suffix(')').unwrap()))
}

fn value(number: &str) -> u64 {
    match number.strip_prefix("0x") {
        Some(digits) => u64::from_str_radix(digits, 16).unwrap(),
        None => number.parse().unwrap(),
    }
}

/// What LLVM finds in each of these files, in the same words.
fn theirs(files: &[PathBuf]) -> Vec<Listing> {
    let options = ["--elf-output-style=LLVM", "-S", "-s", "-r", "--expand-relocs", "--section-groups"];
    let mut args: Vec<&OsStr> = options.iter().map(OsStr::new).collect();
    args.extend(files.iter().map(|file| file.as_os_str()));
    let out = run(&tool("llvm-readobj"), &args);

    let mut listings: Vec<Listing> = Vec::new();
    let mut fields: BTreeMap<&str, &str> = BTreeMap::new();
    let (mut table, mut symbols) = (0, 0);
    let mut in_group: Option<Vec<u64>> = None;
    for line in out.lines() {
        let line = line.trim();
        if line.starts_with("File: ") {
            listings.push(Listing::new());
            symbols = 0;
            continue;
        }
        let Some(listing) = listings.last_mut() else { continue };
        let mut add = |what, line| listing.entry(what).or_default().push(line);
        if let Some(sections) = &mut in_group {
            if line.starts_with(']') {
                let is_shared = numbered(fields["Type"]).1 == 1;
                add("group", format!("{} {is_shared} {sections:?}", fields["Signature"]));
                in_group = None;
            } else {
                sections.push(numbered(line).1);
            }
        } else if let Some((name, rest)) = line.strip_suffix(" {").and_then(|line| line.split_once(") "))
            && let Some(number) = name.strip_prefix("Section (")
        {
            assert!(!rest.is_empty());
            table = value(number);
        } else if matches!(line, "Section {" | "Symbol {" | "Relocation {" | "Group {") {
            fields.clear();
            fields.insert("is", line);
        } else if line == "Section(s) in group [" {
            in_group = Some(Vec::new());
        } else if let Some(rest) = line.strip_suffix(')')
            && let Some((name @ ("Flags" | "Other"), number)) = rest.split_once(" [ (")
        {
            fields.insert(name, number);
        } else if line == "}" {
            let is = fields.remove("is");
            let field = |name| *fields.get(name).unwrap_or_else(|| panic!("no {name} in {fields:?}"));
            match is {
                Some("Section {") => {
                    let kind = numbered(field("Type")).1;
                    let number = value(field("Index"));
                    // The length of the first one can be the number of all sections.
                    let size = if number == 0 { 0 } else { value(field("Size")) };
                    let flags = fields.get("Flags").map_or(0, |flags| value(flags));
                    let align = value(field("AddressAlignment")).max(1);
                    let (link, info, entry) = (field("Link"), field("Info"), field("EntrySize"));
                    let name = numbered(field("Name")).0;
                    add(
                        "section",
                        format!("{number} {name} {kind:#x} {flags:#x} {size} {link} {info} {align} {entry}"),
                    );
                    if !matches!(kind, 0 | 8) {
                        add("contents", format!("{number} {:#x}", value(field("Offset"))));
                    }
                }
                Some("Symbol {") => {
                    let [binding, kind, place] = ["Binding", "Type", "Section"].map(|name| numbered(field(name)).1);
                    let (at, size, other) = (value(field("Value")), field("Size"), value(field("Other")));
                    let name = numbered(field("Name")).0;
                    add("symbol", format!("{symbols} {name} {at:#x} {size} {binding} {kind} {other} {place:#x}"));
                    symbols += 1;
                }
                Some("Relocation {") => {
                    let [kind, symbol] = ["Type", "Symbol"].map(|name| numbered(field(name)).1);
                    let (at, addend) = (value(field("Offset")), value(field("Addend")));
                    add("relocation", format!("{table} {at:#x} {kind} {symbol} {addend:#x}"));
                }
                _ => {}
            }
        } else if let Some((name, field)) = line.split_once(':') {
            fields.insert(name, field.trim());
        }
    }
    listings
}

/// Compares both listings and counts what was compared.
fn compare(what: &str, ours: &Listing, theirs: &Listing, counts: &mut BTreeMap<&'static str, usize>) {
    for (&kind, lines) in theirs {
        let mine = ours.get(kind).map_or(&[][..], Vec::as_slice);
        if let Some(n) = (0..lines.len().max(mine.len())).find(|&n| lines.get(n) != mine.get(n)) {
            panic!("{what}, {kind} {n}:\n  Suture {:?}\n  LLVM   {:?}", mine.get(n), lines.get(n));
        }
        *counts.entry(kind).or_default() += lines.len();
    }
    assert!(ours.keys().all(|kind| theirs.contains_key(kind)), "{what}: more than LLVM finds");
}

/// Compares objects that have names, and that need not be files yet.
fn compare_all(name: &str, objects: &[(String, &[u8])]) -> BTreeMap<&'static str, usize> {
    let folder = folder(name);
    let mut counts = BTreeMap::new();
    // Each chunk overwrites the files of the one before.
    for objects in objects.chunks(64) {
        let write = |(n, (_, bytes)): (usize, &(String, &[u8]))| {
            let path = folder.join(format!("{n}.o"));
            fs::write(&path, bytes).unwrap();
            path
        };
        let files: Vec<PathBuf> = objects.iter().enumerate().map(write).collect();
        let listings = theirs(&files);
        assert_eq!(listings.len(), objects.len());
        for ((what, bytes), listing) in objects.iter().zip(&listings) {
            let ours = ours(bytes).unwrap_or_else(|fault| panic!("{what}: {fault:?}"));
            compare(what, &ours, listing, &mut counts);
        }
    }
    counts
}

/// All objects in the archives and object files of a folder, and what we leave to another linker.
fn compare_folders(name: &str, folders: &[PathBuf]) -> BTreeMap<&'static str, usize> {
    let mut files = Vec::new();
    let mut open = folders.to_vec();
    while let Some(folder) = open.pop() {
        for entry in fs::read_dir(&folder).unwrap_or_else(|error| panic!("{}: {error}", folder.display())) {
            let path = entry.unwrap().path();
            if path.is_dir() && !path.is_symlink() {
                open.push(path);
            } else if path.extension().is_some_and(|extension| matches!(extension.to_str(), Some("rlib" | "a" | "o"))) {
                files.push(path);
            }
        }
    }
    files.sort();
    let mut counts: BTreeMap<&'static str, usize> = BTreeMap::new();
    let mut left: BTreeMap<&'static str, usize> = BTreeMap::new();
    for path in &files {
        let file = fs::read(path).unwrap();
        let whole = [Member { name: b"", size: file.len() as u64, bytes: Some(&file) }];
        let all = match members(&file) {
            Ok(all) => {
                *counts.entry("archive").or_default() += 1;
                all
            }
            Err(Fault::Unsupported("not an archive")) => whole.to_vec(),
            Err(fault) => panic!("{}: {fault:?}", path.display()),
        };
        let mut objects = Vec::new();
        for member in all {
            let bytes = member.bytes.expect("no thin archive");
            match Object::read(bytes) {
                Ok(_) => objects.push((format!("{}({})", path.display(), text(member.name)), bytes)),
                Err(Fault::Unsupported(why)) => *left.entry(why).or_default() += 1,
                Err(fault) => panic!("{}({}): {fault:?}", path.display(), text(member.name)),
            }
        }
        *counts.entry("object").or_default() += objects.len();
        for (what, count) in compare_all(name, &objects) {
            *counts.entry(what).or_default() += count;
        }
    }
    println!("{} files, the same: {counts:?}, left to another linker: {left:?}", files.len());
    counts
}

const FEATURES: &str = include_str!("features.ll");

#[test]
fn llvm_reads_the_same_in_objects_with_everything() {
    let folder = folder("features");
    let split = ["-function-sections", "-data-sections"];
    let ways: [&[&str]; 4] = [
        &[],
        &["-relocation-model=pic"],
        &["-relocation-model=static", split[0]],
        &["-relocation-model=pic", split[0], split[1]],
    ];
    let mut objects = Vec::new();
    for triple in TRIPLES {
        for (n, options) in ways.into_iter().enumerate() {
            let name = format!("{triple}-{n}");
            objects.push((name.clone(), compile(&folder, &name, triple, options, FEATURES, ASSEMBLY)));
        }
    }
    let objects: Vec<_> = objects.iter().map(|(name, bytes)| (name.clone(), &bytes[..])).collect();
    let counts = compare_all("features-again", &objects);
    println!("the same: {counts:?}");
    // Both readers could agree on nothing.
    for (what, at_least) in [("section", 200), ("symbol", 250), ("relocation", 250), ("group", 24)] {
        assert!(counts[what] >= at_least, "{counts:?}");
    }
    // The input has what it promises.
    let object = Object::read(objects[0].1).unwrap();
    let symbols: Vec<_> = (0..object.symbol_count() as u32).map(|n| object.symbol(n).unwrap()).collect();
    let find = |name: &str| *symbols.iter().find(|symbol| symbol.name == name.as_bytes()).unwrap();
    assert_eq!((find("fixed").place, find("fixed").value), (Place::Absolute, 0x1_2345_6789));
    assert_eq!((find("tentative").place, find("tentative").value), (Place::Common, 16));
    assert_eq!(find("chooser").kind, SymbolKind::Indirect);
    assert_eq!(find("only_one").binding, Binding::Unique);
    assert_eq!((find("maybe").binding, find("maybe").place), (Binding::Weak, Place::Undefined));
    assert_eq!(find("in_group_too").other & 3, 2);
}

#[test]
fn sections_may_have_large_numbers() {
    let folder = folder("many-sections");
    let mut assembly = String::new();
    // More than fit into 16 bits, and the last ones have symbols and relocations.
    for n in 0..70_000 {
        writeln!(assembly, ".section .s{n},\"a\",%progbits").unwrap();
        if n % 1000 == 999 {
            writeln!(assembly, "place{n}: .quad place{n}, elsewhere{n}").unwrap();
        }
    }
    let file = compile(&folder, "many", TRIPLES[0], &[], "", &assembly);
    let object = Object::read(&file).unwrap();
    assert!(object.sections.len() > 70_000);
    let counts = compare_all("many-sections-again", &[("many".into(), &file)]);
    println!("the same: {counts:?}");
    assert_eq!(counts["relocation"], 140);
}

#[test]
#[cfg(target_os = "linux")]
fn llvm_reads_the_same_in_the_standard_library() {
    let rustc = env::var_os("RUSTC").unwrap_or_else(|| "rustc".into());
    let folder = run(Path::new(&rustc), &["--print".as_ref(), "target-libdir".as_ref()]);
    let counts = compare_folders("std", &[folder.trim().into()]);
    assert!(counts["archive"] > 10 && counts["object"] > 100, "{counts:?}");
}

#[test]
#[ignore = "takes the folders in FRC_OBJECTS"]
fn llvm_reads_the_same_in_other_folders() {
    let folders = env::var_os("FRC_OBJECTS").expect("FRC_OBJECTS names folders with objects");
    let counts = compare_folders("others", &env::split_paths(&folders).collect::<Vec<_>>());
    assert!(counts["object"] > 0);
}

#[test]
fn archives_have_the_files_that_went_in() {
    let folder = folder("archives");
    let object = compile(&folder, "features", TRIPLES[0], &[], FEATURES, "");
    let inputs: [(&str, &[u8]); 6] = [
        ("short.o", b"abc"),
        ("sixteen-letters-", b"four"),
        ("a name that does not fit into the header.o", b"abcde"),
        ("empty.o", b""),
        ("features.o", &object),
        ("last.o", b"x"),
    ];
    let paths: Vec<PathBuf> = inputs.iter().map(|(name, _)| folder.join(name)).collect();
    for ((_, bytes), path) in inputs.iter().zip(&paths) {
        fs::write(path, bytes).unwrap();
    }
    for form in ["gnu", "bsd", "darwin", "gnu --thin"] {
        let archive = folder.join(format!("{}.a", form.replace(' ', "")));
        let (form, is_thin) = form.split_once(' ').map_or((form, false), |(form, _)| (form, true));
        let form = format!("--format={form}");
        fs::write(&archive, if is_thin { b"!<thin>\n" } else { b"!<arch>\n" }).unwrap();
        let mut args: Vec<&OsStr> = vec![form.as_ref()];
        args.extend(is_thin.then_some(OsStr::new("--thin")));
        args.extend(["rcs".as_ref(), archive.as_os_str()]);
        args.extend(paths.iter().map(|path| path.as_os_str()));
        // The first file goes in once more, as a second member with the same name.
        run(&tool("llvm-ar"), &args);
        let mut again: Vec<&OsStr> = vec![form.as_ref()];
        again.extend(is_thin.then_some(OsStr::new("--thin")));
        again.extend(["qs".as_ref(), archive.as_os_str(), paths[0].as_os_str()]);
        run(&tool("llvm-ar"), &again);

        let file = fs::read(&archive).unwrap();
        let found = members(&file).unwrap_or_else(|fault| panic!("{form}: {fault:?}"));
        let wanted: Vec<_> = inputs.iter().chain([&inputs[0]]).collect();
        assert_eq!(
            found.len(),
            wanted.len(),
            "{form}: {:?}",
            found.iter().map(|one| text(one.name)).collect::<Vec<_>>()
        );
        for (member, (name, bytes)) in found.iter().zip(wanted) {
            let mut bytes = bytes.to_vec();
            if form.ends_with("darwin") {
                // Apple's linker wants objects at multiples of 8, so there are newlines behind each one. They count as
                // a part of it, also for `llvm-ar t` and `llvm-ar p`.
                bytes.resize(bytes.len().next_multiple_of(8), b'\n');
            }
            assert_eq!(member.size, bytes.len() as u64, "{form}: {name}");
            if is_thin {
                assert_eq!(member.bytes, None);
                assert_eq!(fs::read(folder.join(text(member.name))).unwrap(), bytes, "{form}: {name}");
            } else {
                assert_eq!((text(member.name).as_str(), member.bytes), (*name, Some(&*bytes)), "{form}");
            }
        }
    }
}

#[test]
fn other_files_are_left_to_others() {
    let folder = folder("others");
    let source = folder.join("a.ll");
    fs::write(&source, "define void @f() { ret void }\n").unwrap();
    let bitcode = folder.join("a.bc");
    run(&tool("llvm-as"), &[source.as_ref(), "-o".as_ref(), bitcode.as_ref()]);
    let why = |file: &[u8]| match Object::read(file) {
        Err(Fault::Unsupported(why)) => why,
        other => panic!("{other:?}"),
    };
    assert_eq!(why(&fs::read(&bitcode).unwrap()), "LLVM bitcode");
    let compiled = |triple| compile(&folder, triple, triple, &[], "define void @f() { ret void }\n", "");
    assert_eq!(why(&compiled("i686-unknown-linux-gnu")), "not for a little-endian processor with 64 bits");
    assert_eq!(why(&compiled("powerpc64-unknown-linux-gnu")), "not for a little-endian processor with 64 bits");
    assert_eq!(why(&compiled("riscv64-unknown-linux-gnu")), "for another processor");
    assert_eq!(why(&compiled("aarch64-apple-darwin")), "not an ELF file");
    assert_eq!(why(b""), "not an ELF file");
    assert_eq!(members(&compiled(TRIPLES[0])), Err(Fault::Unsupported("not an archive")));
}

#[test]
fn a_field_that_lies_is_an_error() {
    let folder = folder("lies");
    let file = compile(&folder, "features", TRIPLES[0], &[], FEATURES, "");
    let table = u64::from_le_bytes(file[40..48].try_into().unwrap()) as usize;
    let object = Object::read(&file).unwrap();
    let number = |kind: u32| object.sections.iter().position(|section| section.kind == kind).unwrap();
    let (symbols, relocations, group) = (number(2), number(4), number(17));
    let target = object.sections[relocations].info as usize;
    let start = |section: usize| object.sections[section].bytes.as_ptr() as usize - file.as_ptr() as usize;
    // Writes something somewhere and says what the reader finds.
    let find = |at: usize, bytes: &[u8]| {
        let mut file = file.clone();
        file[at..at + bytes.len()].copy_from_slice(bytes);
        ours(&file).expect_err("a wrong file")
    };
    let head = |section: usize, field: usize| table + 64 * section + field;
    use Fault::{Broken, Unsupported};
    let cases = [
        (find(16, &[2]), Unsupported("not a relocatable object")),
        (find(48, &[1]), Unsupported("flags for the processor")),
        (find(58, &[40]), Broken("entries of the section table have another length")),
        (find(40, &[0xff; 8]), Broken("the section table is not in the file")),
        (find(60, &[0xff, 0xfe]), Broken("the section table is not in the file")),
        (find(62, &[0xff, 0xfe]), Broken("there is no section with the names of sections")),
        (find(head(target, 0), &[0xff; 4]), Broken("a name without an end")),
        (find(head(target, 24), &[0xff; 8]), Broken("a section is not in the file")),
        (find(head(target, 32), &[0xff; 8]), Broken("a section is not in the file")),
        (find(head(target, 48), &[3]), Broken("an alignment is not a power of two")),
        (find(head(target, 4), &[2]), Broken("symbols have another length")),
        (find(head(relocations, 4), &[2]), Unsupported("two tables of symbols")),
        (find(head(symbols, 40), &[0xff; 4]), Broken("there is no section with the names of symbols")),
        (find(head(symbols, 44), &[0xff; 4]), Broken("more local symbols than symbols")),
        (find(head(symbols, 44), &[1, 0, 0, 0]), Broken("a local symbol among the others")),
        (find(head(symbols, 56), &[16]), Broken("symbols have another length")),
        (find(head(relocations, 4), &[9]), Unsupported("relocations in another form")),
        (find(head(relocations, 32), &[23]), Broken("a table of relocations ends inside of one")),
        (find(head(relocations, 40), &[1]), Broken("relocations for symbols that do not exist")),
        (find(head(relocations, 44), &[0; 4]), Broken("relocations for a section that does not exist")),
        (find(head(relocations, 44), &[0xff; 4]), Broken("relocations for a section that does not exist")),
        (find(head(relocations, 56), &[16]), Broken("relocations have another length")),
        (find(start(relocations), &[0xff; 8]), Broken("a relocation behind the end of its section")),
        (find(start(relocations) + 12, &[0xff; 4]), Broken("a relocation for a symbol that does not exist")),
        (find(start(symbols) + 24, &[0xff; 4]), Broken("a name without an end")),
        (find(start(symbols) + 28, &[0x30]), Unsupported("a symbol with an unknown binding")),
        (find(start(symbols) + 28, &[0x07]), Unsupported("a symbol of an unknown type")),
        (find(start(symbols) + 30, &[0xf0, 0xfe]), Broken("a symbol in a section that does not exist")),
        (find(start(symbols) + 30, &[0x02, 0xff]), Unsupported("a symbol in a special place")),
        (find(start(symbols) + 30, &[0xff, 0xff]), Broken("a symbol without its section")),
        (find(start(group), &[2]), Unsupported("a group with unknown flags")),
        (find(start(group) + 4, &[0xff; 4]), Broken("a group with a section that does not exist")),
        (find(head(group, 44), &[0xff; 4]), Broken("there is no symbol with this number")),
    ];
    for (n, (found, wanted)) in cases.into_iter().enumerate() {
        assert_eq!(found, wanted, "case {n}");
    }
}

/// No file makes a reader panic, or read outside of it.
#[test]
fn damaged_files_are_errors_and_nothing_worse() {
    let folder = folder("damaged");
    let object = compile(&folder, "features", TRIPLES[0], &["-function-sections"], FEATURES, ASSEMBLY);
    let (input, archive) = (folder.join("a name that is longer than sixteen.o"), folder.join("a.a"));
    fs::write(&input, &object).unwrap();
    let mut archives = Vec::new();
    for form in ["--format=gnu", "--format=bsd"] {
        fs::write(&archive, b"!<arch>\n").unwrap();
        run(&tool("llvm-ar"), &[form.as_ref(), "rcs".as_ref(), archive.as_ref(), input.as_ref()]);
        archives.push(fs::read(&archive).unwrap());
    }
    let read = |file: &[u8]| {
        let all = members(file).unwrap_or_default();
        let inside = all.iter().filter_map(|member| member.bytes).filter(|bytes| ours(bytes).is_ok()).count();
        ours(file).is_ok() || inside > 0
    };
    assert!(read(&object) && archives.iter().all(|archive| read(archive)));
    for end in 0..object.len() {
        assert!(!read(&object[..end]), "{end} of {} bytes", object.len());
    }
    let rounds = env::var("FRC_ROUNDS").ok().and_then(|rounds| rounds.parse().ok()).unwrap_or(20_000);
    let seed = env::var("FRC_SEED").ok().and_then(|seed| seed.parse().ok()).unwrap_or(0x5eed_u64);
    println!("FRC_SEED={seed} FRC_ROUNDS={rounds}");
    let mut random = Random(seed);
    let mut accepted = 0;
    for _ in 0..rounds {
        let mut file = [&object, &archives[0], &archives[1]][random.below(3)].clone();
        for _ in 0..=random.below(3) {
            // The headers and tables are at the start and at the end.
            let near = random.below(200.min(file.len()));
            let at = [near, file.len() - 1 - near, random.below(file.len())][random.below(3)];
            let interesting = [0, 1, 0x7f, 0x80, 0xff, b'/', b'0', b'9', random.next() as u8];
            let byte = interesting[random.below(interesting.len())];
            let end = (at + [1, 1, 2, 4, 8][random.below(5)]).min(file.len());
            file[at..end].fill(byte);
        }
        accepted += usize::from(read(&file));
    }
    println!("{accepted} of {rounds} damaged files were read");
    // Most changes hit contents, so a good share still reads, and a good share does not.
    assert!(accepted > rounds / 20 && accepted < rounds * 19 / 20, "{accepted} of {rounds}");
}
