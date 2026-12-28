//! `frc-ld`: links a program or a shared library for x86-64 Linux, with the arguments that a C compiler gives to `ld`.
//!
//! The C compiler knows where the start files and the libraries of the system are. It takes this linker if a folder that
//! `-B` names has it under the name `ld`.
//!
//! An option that we do not know is not left out, because that could make another program than the one that was asked
//! for. Whenever we fail, the next `ld` in `PATH` gets the same arguments, and a line says why. So its word counts when a
//! program is refused, not ours. Two environment variables change what happens:
//!
//! - `FRC_LD_OTHER` is the path of the other linker. If it is empty there is none, and our errors are the last word.
//! - `FRC_LD_LOG` is a file. Each link adds a line to it, with tabs between who linked, the milliseconds, the program and
//!   the reason for the other linker.

use asupersync::process::Command;
use asupersync::runtime::RuntimeBuilder;
use asupersync::types::Budget;
use frc_spark::{Config, Worker, par_map, session};
use frc_suture::archive::members;
use frc_suture::object::{Fault, Object};
use frc_suture::resolve::{File, Input};
use frc_suture::shared::Library;
use frc_suture::{Options, Product, Seal, Strip, Way, link, resolve, script, write};
use std::ffi::OsString;
use std::fmt::Display;
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::Instant;

fn main() -> ExitCode {
    let start = Instant::now();
    let given: Vec<OsString> = std::env::args_os().skip(1).collect();
    let words = words(&given);
    let program = words.as_ref().ok().and_then(|words| words.iter().skip_while(|word| *word != "-o").nth(1).cloned());
    let result = words.and_then(Arguments::parse).and_then(|arguments| arguments.run());

    let other = match std::env::var_os("FRC_LD_OTHER") {
        Some(path) => Some(PathBuf::from(path)).filter(|path| !path.as_os_str().is_empty()),
        None => next_linker(),
    };
    let (who, is_linked) = match (&result, &other) {
        (Ok(()), _) => ("frc-ld".to_owned(), true),
        (Err(why), None) => {
            eprintln!("frc-ld: error: {why}");
            ("nobody".to_owned(), false)
        }
        (Err(why), Some(other)) => {
            eprintln!("frc-ld: {} links this program, because: {why}", other.display());
            // If that is another copy of this linker, it is the last one.
            let status = Command::new(other).args(&given).env("FRC_LD_OTHER", "").status();
            if let Err(error) = &status {
                eprintln!("frc-ld: error: {}: {error}", other.display());
            }
            (other.display().to_string(), status.is_ok_and(|status| status.success()))
        }
    };
    if let Some(log) = std::env::var_os("FRC_LD_LOG") {
        let time = start.elapsed().as_secs_f64() * 1000.0;
        let (program, why) = (program.unwrap_or_default(), result.err().unwrap_or_default());
        let line = format!("{who}\t{time:.1}\t{program}\t{why:?}\n");
        let file = std::fs::OpenOptions::new().create(true).append(true).open(&log);
        // Links that run at the same time do not mix their lines, because each is written at once.
        if let Err(error) = file.and_then(|mut file| file.write_all(line.as_bytes())) {
            eprintln!("frc-ld: error: {}: {error}", log.display());
            return ExitCode::FAILURE;
        }
    }
    if is_linked { ExitCode::SUCCESS } else { ExitCode::FAILURE }
}

/// The first `ld` in `PATH` that is not this program.
fn next_linker() -> Option<PathBuf> {
    let own = std::env::current_exe().and_then(std::fs::canonicalize).ok()?;
    let is_other = |path: &PathBuf| path.is_file() && path.canonicalize().is_ok_and(|path| path != own);
    std::env::split_paths(&std::env::var_os("PATH")?).map(|folder| folder.join("ld")).find(is_other)
}

/// The arguments, with those from files in the places of the files.
fn words(given: &[OsString]) -> Result<Vec<String>, String> {
    let mut words = Vec::new();
    for word in given {
        let word = word.to_str().ok_or_else(|| format!("not UTF-8: {}", word.display()))?;
        match word.strip_prefix('@') {
            // Too many arguments for the system come in a file.
            Some(path) => words.extend(split(&read_text(path)?)),
            None => words.push(word.to_owned()),
        }
    }
    Ok(words)
}

/// What the command line asks for.
struct Arguments {
    output: PathBuf,
    /// Whether it is a shared library and not a program.
    is_library: bool,
    /// What others call the library.
    own_name: String,
    /// The path of a file that lists what others can use.
    version_script: Option<String>,
    entry: Option<String>,
    interpreter: String,
    folders: Vec<PathBuf>,
    files: Vec<Request>,
    /// Names that the program needs in any case.
    needed: Vec<String>,
    run_path: String,
    keeps_all: bool,
    strip: Strip,
    /// If nobody says it, only programs check them.
    checks_libraries: Option<bool>,
    has_identifier: bool,
    workers: Option<usize>,
}

/// A file that the command line or a linker script names.
struct Request {
    /// A path, or `-l` and the name of a library.
    name: String,
    how: How,
}

/// The options that count for the files after them.
#[derive(Clone, Copy)]
struct How {
    is_static: bool,
    as_needed: bool,
    /// Whether all members of an archive are in the program.
    is_whole: bool,
}

impl Arguments {
    fn parse(words: Vec<String>) -> Result<Arguments, String> {
        let mut parsed = Arguments {
            output: "a.out".into(),
            is_library: false,
            own_name: String::new(),
            version_script: None,
            entry: None,
            interpreter: String::new(),
            folders: Vec::new(),
            files: Vec::new(),
            needed: Vec::new(),
            run_path: String::new(),
            keeps_all: true,
            strip: Strip::Nothing,
            checks_libraries: None,
            has_identifier: false,
            workers: None,
        };
        let mut is_pie = false;
        let mut how = How { is_static: false, as_needed: false, is_whole: false };
        let mut saved = Vec::new();
        let mut words = words.into_iter();
        while let Some(word) = words.next() {
            let Some(option) = word.strip_prefix('-').filter(|option| !option.is_empty()) else {
                parsed.files.push(Request { name: word, how });
                continue;
            };
            // Long options may have one dash or two.
            let option = option.strip_prefix('-').unwrap_or(option);
            let (name, given) = match option.split_once('=') {
                Some((name, value)) => (name, Some(value.to_owned())),
                None => (option, None),
            };
            let mut value = || given.clone().or_else(|| words.next()).ok_or(format!("`{word}` needs a value"));
            let unsupported = || Err(format!("not supported yet: the option `{word}`"));
            match name {
                "o" | "output" => parsed.output = value()?.into(),
                "e" | "entry" => parsed.entry = Some(value()?),
                "shared" | "Bshareable" => parsed.is_library = true,
                "soname" | "h" => parsed.own_name = value()?,
                "version-script" => {
                    if parsed.version_script.replace(value()?).is_some() {
                        return Err("not supported yet: several version scripts".into());
                    }
                }
                // As we do in any case.
                "no-undefined-version" => {}
                "u" | "undefined" => parsed.needed.push(value()?),
                "dynamic-linker" | "I" => parsed.interpreter = value()?,
                "L" | "library-path" => parsed.folders.push(value()?.into()),
                "l" | "library" => parsed.files.push(Request { name: format!("-l{}", value()?), how }),
                "rpath" | "R" => {
                    if !parsed.run_path.is_empty() {
                        parsed.run_path.push(':');
                    }
                    parsed.run_path += &value()?;
                }
                "threads" => {
                    let count = value()?;
                    parsed.workers = Some(count.parse().map_err(|_| format!("not a number of threads: `{count}`"))?);
                }
                "pie" | "pic-executable" => is_pie = true,
                "no-pie" => is_pie = false,
                "gc-sections" => parsed.keeps_all = false,
                "no-gc-sections" => parsed.keeps_all = true,
                "strip-debug" | "S" => parsed.strip = Strip::Debug,
                "strip-all" | "s" => parsed.strip = Strip::All,
                "build-id" => parsed.has_identifier = given.as_deref() != Some("none"),
                "allow-shlib-undefined" => parsed.checks_libraries = Some(false),
                "no-allow-shlib-undefined" => parsed.checks_libraries = Some(true),
                "Bstatic" | "dn" | "non_shared" => how.is_static = true,
                "Bdynamic" | "dy" | "call_shared" => how.is_static = false,
                "as-needed" => how.as_needed = true,
                "no-as-needed" => how.as_needed = false,
                "whole-archive" => how.is_whole = true,
                "no-whole-archive" => how.is_whole = false,
                "push-state" => saved.push(how),
                "pop-state" => how = saved.pop().ok_or("`--pop-state` without `--push-state`")?,
                "m" if value()? == "elf_x86_64" => {}
                "hash-style" if matches!(&*value()?, "gnu" | "both") => {}
                // How programs from here are anyway.
                "z" if matches!(&*value()?, "relro" | "now" | "noexecstack" | "text" | "nostart-stop-gc") => {}
                "eh-frame-hdr" | "enable-new-dtags" | "start-group" | "end-group" | "(" | ")" => {}
                // Bitcode is not supported, so there is nothing to do for the plugin of the C compiler.
                "plugin" => drop(value()?),
                "plugin-opt" => {}
                _ if word.starts_with("--") => return unsupported(),
                // Short options with their value in the same word.
                _ => match word.split_at_checked(2).unwrap_or_default() {
                    ("-L", folder) => parsed.folders.push(folder.into()),
                    ("-l", _) => parsed.files.push(Request { name: word, how }),
                    ("-o", path) => parsed.output = path.into(),
                    ("-O", _) | ("-z", "relro" | "now" | "noexecstack" | "text") | ("-m", "elf_x86_64") => {}
                    _ => return unsupported(),
                },
            }
        }
        if parsed.is_library {
            if is_pie || parsed.entry.is_some() {
                return Err("not supported yet: a shared library that is a program too (`-shared`)".into());
            }
            return Ok(parsed);
        }
        if parsed.version_script.is_some() {
            return Err("not supported yet: a program with a version script (`--version-script`)".into());
        }
        if !is_pie {
            return Err("not supported yet: a program that has a fixed address (without `-pie`)".into());
        }
        if parsed.interpreter.is_empty() {
            return Err("not supported yet: a program without a loader (`-dynamic-linker`)".into());
        }
        Ok(parsed)
    }

    fn run(&self) -> Result<(), String> {
        let runtime = RuntimeBuilder::new().worker_threads(1).enable_platform_reactor(false).build();
        let runtime = runtime.map_err(|error| format!("cannot start: {error}"))?;
        let cx = runtime.handle().request_cx_with_budget(Budget::INFINITE);
        let config = Config { workers: self.workers, unpinned: false };
        session(&cx, &config, |w| self.link(w)).map_err(|error| error.to_string())?.0
    }

    fn link(&self, w: &Worker) -> Result<(), String> {
        let files = par_map(w, &self.files, |_| 100_000, |_, request| self.open(&request.name, request.how, 0));
        let files = files.into_iter().collect::<Result<Vec<_>, _>>()?.into_iter().flatten().collect::<Vec<_>>();
        let borrowed: Vec<&Opened> = files.iter().collect();
        let parts = par_map(w, &borrowed, |_| 10_000, |_, file| file.parts());
        let parts = parts.into_iter().collect::<Result<Vec<_>, _>>()?.into_iter().flatten().collect::<Vec<_>>();
        let inputs = par_map(w, &parts, |_| 2_000, |_, part| part.read().map_err(|fault| text(&part.name, fault)));
        let inputs = inputs.into_iter().collect::<Result<Vec<_>, _>>()?;

        let exports = match &self.version_script {
            Some(path) => Some(script::exports(read_text(path)?.as_bytes()).map_err(|fault| text(path, fault))?),
            None => None,
        };
        let exports: Option<Vec<&[u8]>> = exports.as_ref().map(|names| names.iter().map(String::as_bytes).collect());
        let entry = self.entry.as_deref().unwrap_or("_start").as_bytes();
        let mut needed: Vec<&[u8]> = self.needed.iter().map(String::as_bytes).collect();
        let product = if self.is_library {
            Product::Library { name: self.own_name.as_bytes(), exports: exports.as_deref() }
        } else {
            needed.push(entry);
            Product::Program { entry, interpreter: self.interpreter.as_bytes() }
        };
        let names = resolve(w, &inputs, &needed).map_err(|problem| problem.to_string())?;
        let options = Options {
            product,
            kept: &needed,
            keeps_all: self.keeps_all,
            strip: self.strip,
            checks_libraries: self.checks_libraries.unwrap_or(!self.is_library),
            run_path: self.run_path.as_bytes(),
            has_identifier: self.has_identifier,
        };
        let program = link(w, &inputs, &names, &options).map_err(|problem| problem.to_string())?;
        let seal = program.identifier.map_or(Seal::None, Seal::Identifier);
        write(w, &self.output, &program, seal, Way::Write).map_err(|error| text(self.output.display(), error))?;
        Ok(())
    }

    /// Reads a file, or the files that a linker script names.
    ///
    /// These are plain calls of `std::fs`: the worker that reads a file looks into it next, while it is in its cache.
    fn open(&self, name: &str, how: How, depth: u32) -> Result<Vec<Opened>, String> {
        let path = self.find(name, how.is_static)?;
        let bytes = std::fs::read(&path).map_err(|error| text(path.display(), error))?;
        if matches!(bytes.first_chunk(), Some(b"\x7fELF" | b"!<ar" | b"!<th" | b"BC\xc0\xde")) {
            let is_searched = name.starts_with("-l");
            return Ok(vec![Opened { path, bytes, how, is_searched }]);
        }
        if depth > 8 {
            return Err(text(path.display(), "linker scripts that name each other"));
        }
        let mut files = Vec::new();
        for named in script::read(&bytes).map_err(|fault| text(path.display(), fault))? {
            let how = How { as_needed: how.as_needed || named.as_needed, ..how };
            files.extend(self.open(&named.name, how, depth + 1)?);
        }
        Ok(files)
    }

    fn find(&self, name: &str, is_static: bool) -> Result<PathBuf, String> {
        let Some(library) = name.strip_prefix("-l") else {
            // What a script names without a folder may be in any of them.
            let path = Path::new(name);
            let mut places = self.folders.iter().map(|folder| folder.join(path));
            let is_elsewhere = path.is_relative() && !path.exists();
            return Ok(is_elsewhere.then(|| places.find(|place| place.is_file())).flatten().unwrap_or(path.into()));
        };
        let names = match library.strip_prefix(':') {
            Some(file) => vec![file.to_owned()],
            None if is_static => vec![format!("lib{library}.a")],
            None => vec![format!("lib{library}.so"), format!("lib{library}.a")],
        };
        let mut places = self.folders.iter().flat_map(|folder| names.iter().map(move |name| folder.join(name)));
        places.find(|place| place.is_file()).ok_or_else(|| format!("no folder has the library `{name}`"))
    }
}

/// A file in memory.
struct Opened {
    path: PathBuf,
    bytes: Vec<u8>,
    how: How,
    /// Whether `-l` asked for it, and not its path.
    is_searched: bool,
}

/// An object or a library, not yet read.
struct Part<'a> {
    name: String,
    bytes: &'a [u8],
    how: How,
    /// Whether it is a member of an archive.
    is_member: bool,
    /// The path that the command line has for it.
    path: Option<&'a [u8]>,
}

impl Opened {
    fn parts(&self) -> Result<Vec<Part<'_>>, String> {
        let name = self.path.display().to_string();
        if !self.bytes.starts_with(b"!<") {
            let path = (!self.is_searched).then(|| self.path.as_os_str().as_encoded_bytes());
            return Ok(vec![Part { name, bytes: &self.bytes, how: self.how, is_member: false, path }]);
        }
        let mut parts = Vec::new();
        for member in members(&self.bytes).map_err(|fault| text(&name, fault))? {
            // What `rustc` tells itself about a crate is nothing for a linker.
            if member.name == b"lib.rmeta" {
                continue;
            }
            let name = format!("{name}({})", String::from_utf8_lossy(member.name));
            let bytes = member.bytes.ok_or_else(|| text(&name, Fault::Unsupported("a thin archive")))?;
            parts.push(Part { name, bytes, how: self.how, is_member: true, path: None });
        }
        Ok(parts)
    }
}

impl<'a> Part<'a> {
    fn read(&self) -> Result<Input<'a>, Fault> {
        // `e_type` of a shared library is 3.
        let file = if !self.is_member && self.bytes.get(16) == Some(&3) {
            let mut library = Library::read(self.bytes)?;
            // The loader looks for a library without a name where the linker had it from.
            library.name = library.name.or(self.path);
            File::Library { library, as_needed: self.how.as_needed }
        } else {
            File::Object { object: Object::read(self.bytes)?, is_lazy: self.is_member && !self.how.is_whole }
        };
        Ok(Input { name: self.name.clone(), file })
    }
}

fn text(what: impl Display, why: impl Display) -> String {
    format!("{what}: {why}")
}

fn read_text(path: &str) -> Result<String, String> {
    std::fs::read_to_string(path).map_err(|error| text(path, error))
}

/// The words of a file with arguments. Quotation marks and backslashes keep spaces in a word.
fn split(text: &str) -> Vec<String> {
    let mut words = Vec::new();
    let mut word: Option<String> = None;
    let mut quote = None;
    let mut chars = text.chars();
    while let Some(c) = chars.next() {
        match c {
            '\\' => word.get_or_insert_default().extend(chars.next()),
            _ if quote == Some(c) => quote = None,
            _ if quote.is_some() => word.get_or_insert_default().push(c),
            '"' | '\'' => {
                quote = Some(c);
                word.get_or_insert_default();
            }
            _ if c.is_whitespace() => words.extend(word.take()),
            _ => word.get_or_insert_default().push(c),
        }
    }
    words.extend(word);
    words
}

#[cfg(test)]
mod tests {
    use super::*;

    fn parse(line: &str) -> Result<Arguments, String> {
        Arguments::parse(split(line))
    }

    #[test]
    fn arguments_mean_what_they_mean_to_other_linkers() {
        let line = "-plugin /x/liblto_plugin.so -plugin-opt=-pass-through=-lc --build-id --eh-frame-hdr -m elf_x86_64 \
            --hash-style=gnu --as-needed -dynamic-linker /lib64/ld.so -pie -z now -z relro -o 'a b' Scrt1.o \
            -L/usr/lib -L /lib --push-state -Bstatic --whole-archive x.rlib --pop-state -lc --gc-sections \
            --strip-debug -O1 -rpath /r --rpath=/s --threads=3";
        let parsed = parse(line).unwrap();
        assert_eq!(parsed.output, Path::new("a b"));
        assert_eq!((&*parsed.interpreter, &*parsed.run_path), ("/lib64/ld.so", "/r:/s"));
        assert!(!parsed.is_library && parsed.entry.is_none() && parsed.checks_libraries.is_none());
        assert_eq!(parsed.folders, [Path::new("/usr/lib"), Path::new("/lib")]);
        assert!(!parsed.keeps_all && parsed.has_identifier);
        assert_eq!((parsed.strip, parsed.workers), (Strip::Debug, Some(3)));
        let files = parsed.files.iter().map(|Request { name, how }| {
            let How { is_static, as_needed, is_whole } = *how;
            (&**name, is_static, as_needed, is_whole)
        });
        let wanted = [("Scrt1.o", false, true, false), ("x.rlib", true, true, true), ("-lc", false, true, false)];
        assert_eq!(files.collect::<Vec<_>>(), wanted);

        let parsed = parse("-shared -soname=libx.so --version-script=/x/list --no-undefined-version x.o").unwrap();
        assert!(parsed.is_library);
        assert_eq!((&*parsed.own_name, parsed.version_script.as_deref()), ("libx.so", Some("/x/list")));
        assert_eq!(parse("-shared -h liby.so").unwrap().own_name, "liby.so");
    }

    #[test]
    fn unknown_options_are_errors() {
        let start = "-pie -dynamic-linker /lib64/ld.so";
        assert!(parse(start).is_ok());
        for option in [
            "-shared",
            "--version-script=x",
            "--wrap=x",
            "-z execstack",
            "-T x",
            "-m elf_i386",
            "--hash-style=sysv",
            "-r",
            "-zlazy",
        ] {
            let error = parse(&format!("{start} {option}")).err().expect(option);
            assert!(error.contains("not supported yet"), "{option}: {error}");
        }
        for options in ["-shared -e start", "-shared --version-script=x --version-script=y", "-shared -Bsymbolic"] {
            let error = parse(options).err().expect(options);
            assert!(error.contains("not supported yet"), "{options}: {error}");
        }
        assert_eq!(parse(&format!("{start} -o")).err().unwrap(), "`-o` needs a value");
        assert!(parse("-dynamic-linker /lib64/ld.so a.o").err().unwrap().contains("-pie"));
        assert!(parse("-pie a.o").err().unwrap().contains("-dynamic-linker"));
    }

    #[test]
    fn files_with_arguments_have_quotation_marks() {
        assert_eq!(split("a  'b c'\n\"d\\\"e\" f\\ g '' "), ["a", "b c", "d\"e", "f g", ""]);
    }
}
