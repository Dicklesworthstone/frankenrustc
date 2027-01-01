//! Programs that were started, by Cargo and by us, and how to find out whether both started the same ones.

use crate::place::{Place, tools};
use frc_cargo::command::Command;
use frc_cargo::config::Environment;
use std::collections::{BTreeMap, HashMap};
use std::fs;
use std::path::{Path, PathBuf};
use std::process;

/// Stands in front of rustc and writes down each call, before rustc does it. A shell would lose variables whose names it does
/// not like, such as `CARGO_BIN_EXE_my-app`.
///
/// With the variable `STAND_IN` it compiles nothing. It makes the files that Cargo expects, and every program is this one
/// again. As a build script it writes down what it was started with, and has nothing to say.
const RECORDER: &str = r#"
    use std::env::{args, current_dir, current_exe, var, vars};
    use std::fs::{copy, hard_link, write};
    use std::os::unix::process::CommandExt;
    use std::path::{Path, PathBuf};
    use std::process::{Command, id};

    fn main() {
        let own = PathBuf::from(args().next().unwrap());
        let own = own.file_name().unwrap().to_str().unwrap();
        let arguments: Vec<String> = args().skip(1).collect();
        let is_script = own.starts_with("build_script_") || own.starts_with("build-script-");
        let mut parts = vec![current_dir().unwrap().display().to_string()];
        if !is_script {
            parts.push(arguments.len().to_string());
            parts.extend(arguments.iter().cloned());
        }
        parts.extend(vars().map(|(name, value)| format!("{name}={value}")));
        let record = if is_script { var("OUT_DIR").unwrap() + "/seen" } else { format!("{}/{}", var("RECORDS").unwrap(), id()) };
        write(record, parts.join("\0") + "\0").unwrap();
        if is_script {
            return;
        }
        let is_question = arguments.iter().any(|argument| argument == "-vV" || argument.starts_with("--print"));
        if var("STAND_IN").is_ok() && !is_question {
            stand_in(&arguments);
        } else {
            panic!("{}", Command::new(&arguments[0]).args(&arguments[1..]).exec());
        }
    }

    fn stand_in(arguments: &[String]) {
        let values = |name: &'static str| arguments.windows(2).filter(move |two| two[0] == name).map(|two| two[1].as_str());
        let folder = Path::new(values("--out-dir").next().unwrap());
        let extra = values("-C").find_map(|option| option.strip_prefix("extra-filename=")).unwrap_or_default();
        let name = values("--crate-name").next().unwrap().to_owned() + extra;
        let source = arguments.iter().find(|argument| argument.ends_with(".rs")).unwrap();
        write(folder.join(format!("{name}.d")), format!("{name}: {source}\n")).unwrap();
        let emit = arguments.iter().find_map(|argument| argument.strip_prefix("--emit=")).unwrap();
        if emit.contains("metadata") {
            write(folder.join(format!("lib{name}.rmeta")), "").unwrap();
        }
        if !emit.contains("link") {
            return;
        }
        let mut types: Vec<&str> = values("--crate-type").collect();
        if types.is_empty() {
            types.push("bin");
        }
        for kind in types {
            let end = match kind {
                "lib" | "rlib" => ".rlib",
                "staticlib" => ".a",
                "bin" => "",
                _ => std::env::consts::DLL_SUFFIX,
            };
            if kind == "bin" {
                let (from, to) = (current_exe().unwrap(), folder.join(&name));
                hard_link(&from, &to).or_else(|_| copy(&from, &to).map(drop)).unwrap();
            } else {
                write(folder.join(format!("lib{name}{end}")), "").unwrap();
            }
        }
    }
"#;

/// Makes the recorder.
pub fn recorder(place: &Place) -> PathBuf {
    place.write("recorder.rs", RECORDER);
    let recorder = place.folder.join("recorder");
    let mut rustc = process::Command::new(tools().1);
    rustc.args(["--edition=2024", "-Cstrip=debuginfo", "-o"]).arg(&recorder).arg(place.folder.join("recorder.rs"));
    assert!(rustc.status().expect("rustc starts").success(), "the recorder");
    recorder
}

/// Variables that only the recorder needs, those of Cargo's job server, which we do not have, and those with which Cargo
/// tells its own OpenSSL where the certificates of the system are.
const NOT_COMPARED: [&str; 6] =
    ["RECORDS", "STAND_IN", "RUSTC_WRAPPER", "CARGO_MAKEFLAGS", "SSL_CERT_DIR", "SSL_CERT_FILE"];

/// One program that was started.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Call {
    folder: String,
    arguments: Vec<String>,
    variables: BTreeMap<String, String>,
}

impl Call {
    /// Reads what the recorder wrote, or a build script.
    pub fn read(path: &Path, is_script: bool) -> Call {
        let text = fs::read_to_string(path).expect("a record");
        let mut parts = text.split_terminator('\0').map(str::to_owned);
        let folder = parts.next().expect("a folder");
        let count = if is_script { 0 } else { parts.next().and_then(|count| count.parse().ok()).expect("a number") };
        // The first one is the program.
        let arguments = parts.by_ref().take(count).skip(1).collect();
        let pair = |line: String| line.split_once('=').map(|(name, value)| (name.to_owned(), value.to_owned()));
        Call::new(folder, arguments, parts.map(|line| pair(line).expect("a variable")))
    }

    /// What one of our commands is when it starts.
    pub fn of(command: &Command, environment: &Environment) -> Call {
        let own = environment.iter().filter(|(name, _)| !command.without.contains(&name.as_str()));
        let variables = own.chain(&command.variables).map(|(name, value)| (name.clone(), value.clone()));
        Call::new(command.folder.display().to_string(), command.arguments.clone(), variables)
    }

    fn new(folder: String, arguments: Vec<String>, variables: impl Iterator<Item = (String, String)>) -> Call {
        let mut variables: BTreeMap<String, String> =
            variables.filter(|(name, _)| !NOT_COMPARED.contains(&name.as_str())).collect();
        // Cargo calls these as it was told, here without a folder. We always give build scripts their whole paths.
        for name in ["RUSTC", "RUSTDOC"] {
            if let Some(tool) = variables.get_mut(name) {
                *tool = tool.rsplit('/').next().unwrap_or_default().to_owned();
            }
        }
        Call { folder, arguments, variables }
    }

    /// The value of an option.
    pub fn value(&self, name: &str) -> Option<&str> {
        let at = self.arguments.iter().position(|argument| argument == name)?;
        self.arguments.get(at + 1).map(String::as_str)
    }

    /// What two calls have in common if they can be the same: the crate, or the package of a build script.
    fn key(&self) -> String {
        match self.value("--crate-name") {
            Some(name) => name.to_owned(),
            None => format!("the build script of {}", self.variables["CARGO_PKG_NAME"]),
        }
    }

    /// The same with other names for folders, and without the hashes.
    fn renamed(&self, rename: &mut dyn FnMut(&str) -> String) -> Call {
        let mut rename = |text: &str| without_hashes(&rename(text));
        let mut arguments: Vec<String> = self.arguments.iter().map(|argument| rename(argument)).collect();
        // Cargo sorts the folders of indirect crates by their names, and ours have other names. Nothing depends on this order:
        // rustc knows the whole file name of a crate that another one needs, with its hash.
        let is_folder = |argument: &String| argument.starts_with("dependency=");
        let mut folders: Vec<String> = arguments.iter().filter(|argument| is_folder(argument)).cloned().collect();
        folders.sort();
        arguments.iter_mut().filter(|argument| is_folder(argument)).zip(folders).for_each(|(old, new)| *old = new);
        Call {
            folder: rename(&self.folder),
            arguments,
            variables: self.variables.iter().map(|(name, value)| (name.clone(), rename(value))).collect(),
        }
    }

    /// What is different in another call.
    fn difference(&self, other: &Call) -> Vec<String> {
        let mut found = Vec::new();
        if self.folder != other.folder {
            found.push(format!("folder {} and {}", self.folder, other.folder));
        }
        if self.arguments != other.arguments {
            let only = |a: &Call, b: &Call| {
                a.arguments.iter().filter(|one| !b.arguments.contains(one)).cloned().collect::<Vec<_>>()
            };
            let (mine, theirs) = (only(self, other), only(other, self));
            let is_order = mine.is_empty() && theirs.is_empty();
            let order = || format!("the order of arguments:\n      {:?}\n      {:?}", self.arguments, other.arguments);
            found.push(if is_order { order() } else { format!("arguments {mine:?} and {theirs:?}") });
        }
        let names =
            self.variables.keys().chain(other.variables.keys().filter(|name| !self.variables.contains_key(*name)));
        for name in names.filter(|name| self.variables.get(*name) != other.variables.get(*name)) {
            found.push(format!("{name}: {:?} and {:?}", self.variables.get(name), other.variables.get(name)));
        }
        found
    }
}

/// All calls of a build by Cargo or by us.
///
/// Both have their own names for folders, so a call gets a number for everything else that it says, with such numbers in the
/// place of the folders of other calls. Then the same calls have the same number, whoever made them.
pub struct Calls {
    /// All results are below this folder.
    root: String,
    /// Each with the folder for its results.
    calls: Vec<(String, Call)>,
    /// What stands for a folder: a name, or the number of a call as soon as it has one.
    names: HashMap<String, String>,
    /// The calls without a number, by their folders.
    open: HashMap<String, usize>,
}

impl Calls {
    pub fn new(root: &Path) -> Calls {
        let root = root.display().to_string();
        Calls { root, calls: Vec::new(), names: HashMap::new(), open: HashMap::new() }
    }

    /// A name for a folder that is not the one of a call.
    pub fn name(&mut self, folder: &Path, name: &str) {
        self.names.insert(folder.display().to_string(), name.to_owned());
    }

    pub fn add(&mut self, folder: &Path, call: Call) {
        let folder = folder.display().to_string();
        assert!(self.open.insert(folder.clone(), self.calls.len()).is_none(), "two calls in one folder: {folder}");
        self.calls.push((folder, call));
    }

    /// The calls in their order, with their numbers, and as they are then. `numbers` has those that were given already.
    fn numbered(mut self, numbers: &mut HashMap<Call, usize>) -> Vec<(usize, Call)> {
        let mut numbered = vec![None; self.calls.len()];
        for n in 0..self.calls.len() {
            self.number(n, numbers, &mut numbered);
        }
        numbered.into_iter().map(|call| call.expect("each has got one")).collect()
    }

    fn number(&mut self, n: usize, numbers: &mut HashMap<Call, usize>, numbered: &mut [Option<(usize, Call)>]) {
        let (folder, call) = self.calls[n].clone();
        if self.open.remove(&folder).is_none() {
            return;
        }
        self.names.insert(folder.clone(), "<itself>".to_owned());
        let root = self.root.clone();
        let call = call.renamed(&mut |text| {
            rename(text, &root, &mut |path| {
                // What it needs comes first.
                if let Some(other) = self.open.get(path).copied() {
                    self.number(other, numbers, numbered);
                }
                self.names.get(path).cloned()
            })
        });
        let next = numbers.len();
        let number = *numbers.entry(call.clone()).or_insert(next);
        self.names.insert(folder, format!("<{number}>"));
        numbered[n] = Some((number, call));
    }
}

/// Puts names in the place of the folders below a root that have one.
fn rename(text: &str, root: &str, name_of: &mut dyn FnMut(&str) -> Option<String>) -> String {
    let (mut rest, mut found) = (text, String::new());
    while let Some(at) = rest.find(root) {
        found.push_str(&rest[..at]);
        rest = &rest[at..];
        let path = &rest[..rest.find([':', ';', ',', '"', ' ']).unwrap_or(rest.len())];
        // The longest part with a name, in whole steps.
        let steps = path.match_indices('/').map(|(at, _)| at).chain([path.len()]).filter(|at| *at >= root.len());
        let named = steps.rev().find_map(|end| Some((end, name_of(&path[..end])?)));
        let (end, name) = named.unwrap_or_else(|| (root.len(), root.to_owned()));
        found.push_str(&name);
        rest = &rest[end..];
    }
    found + rest
}

/// `libone-0123456789abcdef.rlib` is `libone-#.rlib`.
fn without_hashes(text: &str) -> String {
    let (mut rest, mut found) = (text, String::new());
    while let Some(at) = rest.find(['-', '=']) {
        found.push_str(&rest[..=at]);
        rest = &rest[at + 1..];
        let is_hash = rest.len() >= 16 && rest.bytes().take(16).all(|byte| matches!(byte, b'0'..=b'9' | b'a'..=b'f'));
        if is_hash {
            found.push('#');
            rest = &rest[16..];
        }
    }
    found + rest
}

/// Gives the number of calls if Cargo has made the same as we. Ours have to come after those that they need. Then an error
/// says what is different in the first one that is not the same, and not in one that only needs it.
pub fn compare(ours: Calls, theirs: Calls) -> Result<usize, String> {
    let mut numbers = HashMap::new();
    let (ours, theirs) = (ours.numbered(&mut numbers), theirs.numbered(&mut numbers));
    let mut open: BTreeMap<usize, Vec<&Call>> = BTreeMap::new();
    for (number, call) in &theirs {
        open.entry(*number).or_default().push(call);
    }
    let missing = ours.iter().filter(|(number, _)| open.get_mut(number).and_then(Vec::pop).is_none());
    let missing: Vec<&Call> = missing.map(|(_, call)| call).collect();
    let left: Vec<&Call> = open.into_values().flatten().collect();
    let Some(first) = missing.first() else {
        return if left.is_empty() { Ok(ours.len()) } else { Err(format!("only Cargo does this: {left:#?}")) };
    };
    let key = first.key();
    let differences = left.iter().filter(|call| call.key() == key).map(|call| first.difference(call));
    let nearest = differences.min_by_key(|difference| difference.iter().map(String::len).sum::<usize>());
    let nearest = nearest.map_or("there is no other run".to_owned(), |nearest| nearest.join("\n    "));
    Err(format!("{key}, ours and the nearest of Cargo's:\n    {nearest}"))
}

/// Adds the calls that Cargo has made. `records` is where the recorder writes, and `target` is Cargo's folder, in which the
/// build scripts have left their records.
pub fn add_cargo(calls: &mut Calls, records: &Path, target: &Path) {
    for entry in fs::read_dir(records).expect("records") {
        let call = Call::read(&entry.expect("a record").path(), false);
        // Cargo also asks rustc what it is.
        if call.value("--crate-name").is_some_and(|name| name != "___") {
            let folder = PathBuf::from(call.value("--out-dir").expect("a folder"));
            calls.add(&folder, call);
        }
    }
    find_all(target, "seen", &mut |path| calls.add(path.parent().expect("a folder"), Call::read(path, true)));
}

/// Calls something for each file with a name below a folder.
fn find_all(folder: &Path, name: &str, found: &mut dyn FnMut(&Path)) {
    for entry in fs::read_dir(folder).expect("a folder").flatten() {
        let path = entry.path();
        if entry.file_type().is_ok_and(|kind| kind.is_dir()) {
            find_all(&path, name, found);
        } else if path.file_name().is_some_and(|own| own == name) {
            found(&path);
        }
    }
}

#[test]
fn hashes_are_found() {
    assert_eq!(without_hashes("-C metadata=0123456789abcdef"), "-C metadata=#");
    assert_eq!(without_hashes("one=/a/libone-0123456789abcdef.rlib"), "one=/a/libone-#.rlib");
    assert_eq!(without_hashes("-L/a-b=c-0123"), "-L/a-b=c-0123");
}

#[test]
fn only_whole_steps_of_a_path_get_names() {
    let names = HashMap::from([("/t/a", "<a>"), ("/t/a/b", "<b>")]);
    for (text, renamed) in [
        ("x=/t/a/c:/t/a/b:/t/a/bc", "x=<a>/c:<b>:<a>/bc"),
        ("/t/ab /t /t/a", "/t/ab /t <a>"),
        ("nothing", "nothing"),
        ("/t2/a", "/t2/a"),
    ] {
        assert_eq!(rename(text, "/t", &mut |path| names.get(path).map(|name| (*name).to_owned())), renamed);
    }
}

#[test]
fn what_is_different_is_found() {
    let call = |name: &str, more: &[&str]| {
        let arguments = ["--crate-name", name].iter().chain(more).map(|one| (*one).to_owned()).collect();
        Call { folder: "/w".into(), arguments, variables: BTreeMap::new() }
    };
    let calls = |root: &str, calls: &[(&str, &str, &[&str])]| {
        let mut all = Calls::new(Path::new(root));
        for (folder, name, more) in calls {
            all.add(Path::new(folder), call(name, more));
        }
        all
    };
    let same = |theirs: &[(&str, &str, &[&str])]| {
        let ours = [("/o/1", "one", &["-g"][..]), ("/o/2", "one", &[]), ("/o/3", "two", &["/o/1/x"])];
        compare(calls("/o", &ours), calls("/t", theirs))
    };
    let (a, b, c) = (("/t/a", "one", &[][..]), ("/t/b", "one", &["-g"][..]), ("/t/c", "two", &["/t/b/x"][..]));
    // The one that needs another may come first.
    assert_eq!(same(&[a, b, c]), Ok(3));
    assert_eq!(same(&[c, b, a]), Ok(3));
    // It needs the other one, or something else from the right one.
    assert!(same(&[a, b, ("/t/c", "two", &["/t/a/x"])]).is_err_and(|why| why.starts_with("two")));
    assert!(same(&[a, b, ("/t/c", "two", &["/t/b/y"])]).is_err_and(|why| why.starts_with("two")));
    // What needs something that is different is different as well, but only the cause is named.
    assert!(same(&[a, ("/t/b", "one", &["-O"]), c]).is_err_and(|why| why.starts_with("one") && why.contains("-O")));
    assert!(same(&[a, b]).is_err_and(|why| why.contains("no other run")));
    assert!(same(&[a, b, c, ("/t/d", "three", &[])]).is_err_and(|why| why.contains("three")));
    assert!(same(&[a, b, c, ("/t/d", "one", &[])]).is_err_and(|why| why.contains("only Cargo")));
}
