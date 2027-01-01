//! What a build script says to Cargo on its standard output.
//!
//! The syntax, and which lines are errors, follows `src/compiler/custom_build.rs` of Cargo at commit
//! 09f5d233d6a3eca7f7eeae6b6d637bf81bc3c00d (MIT or Apache-2.0).

use crate::graph::{Kind, Mode, Target};
use crate::manifest::Package;
use std::path::{Path, PathBuf};

/// The instructions of a build script, each kind in the order in which they were printed.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Said {
    /// For `-L`, as printed, perhaps with a kind in front: `native=/folder`.
    pub library_folders: Vec<String>,
    /// For `-l`.
    pub libraries: Vec<String>,
    /// Arguments for the linker.
    pub link_args: Vec<(LinkFor, String)>,
    pub cfgs: Vec<String>,
    pub check_cfgs: Vec<String>,
    /// Variables for rustc.
    pub variables: Vec<(String, String)>,
    /// For the build scripts of packages that need this one.
    pub metadata: Vec<(String, String)>,
    /// When to run the script again.
    pub rerun_if_changed: Vec<PathBuf>,
    pub rerun_if_variable_changed: Vec<String>,
    pub warnings: Vec<String>,
    /// Not empty if the script wants the build to fail.
    pub errors: Vec<String>,
}

/// Which targets of the package get an argument for the linker.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LinkFor {
    All,
    /// Shared libraries for C, also those of packages that need this one.
    CLibraries,
    Programs,
    Program(String),
    Tests,
    Benches,
    Examples,
}

impl LinkFor {
    pub fn applies_to(&self, target: &Target, mode: Mode) -> bool {
        match self {
            LinkFor::All => true,
            LinkFor::CLibraries => !matches!(mode, Mode::Test | Mode::DocTest) && target.has_type("cdylib"),
            LinkFor::Programs => target.kind == Kind::Program,
            LinkFor::Program(name) => target.kind == Kind::Program && target.name == *name,
            LinkFor::Tests => target.kind == Kind::Test,
            LinkFor::Benches => target.kind == Kind::Bench,
            LinkFor::Examples => target.kind == Kind::Example && target.has_type("bin"),
        }
    }
}

/// Keys that mean the same with one colon and with two. All other keys with one colon are metadata.
const OLD_KEYS: [&str; 17] = [
    "rustc-flags",
    "rustc-link-lib",
    "rustc-link-search",
    "rustc-link-arg-cdylib",
    "rustc-cdylib-link-arg",
    "rustc-link-arg-bins",
    "rustc-link-arg-bin",
    "rustc-link-arg-tests",
    "rustc-link-arg-benches",
    "rustc-link-arg-examples",
    "rustc-link-arg",
    "rustc-cfg",
    "rustc-check-cfg",
    "rustc-env",
    "warning",
    "rerun-if-changed",
    "rerun-if-env-changed",
];

impl Said {
    /// Reads what the script of a package printed.
    pub fn read(output: &[u8], package: &Package) -> Result<Said, String> {
        let mut said = Said::default();
        for line in output.split(|byte| *byte == b'\n') {
            // Lines that are not UTF-8 cannot be for Cargo.
            let Ok(line) = std::str::from_utf8(line) else { continue };
            let line = line.trim();
            let wrong = |what: &str| format!("the build script of `{}` printed `{line}`: {what}", package.name);
            let split = |text: &str| -> Result<(String, String), String> {
                let (key, value) = text.split_once('=').ok_or_else(|| wrong("there is no `=`"))?;
                Ok((key.to_owned(), value.trim_end().to_owned()))
            };
            let (new, old) = ("cargo::", "cargo:");
            let (key, value) = if let Some(rest) = line.strip_prefix(new) {
                split(rest)?
            } else if let Some(rest) = line.strip_prefix(old) {
                let is_known = rest.split_once('=').is_some_and(|(key, _)| OLD_KEYS.contains(&key));
                if is_known { split(rest)? } else { ("metadata".to_owned(), rest.to_owned()) }
            } else {
                continue;
            };
            if matches!(key.as_str(), "rustc-link-arg-cdylib" | "rustc-cdylib-link-arg") && !package.has_c_library {
                let prefix = if line.starts_with(new) { new } else { old };
                said.warnings.push(format!(
                    "{prefix}{key} was specified in the build script of {}, but that package does not contain a cdylib \
                     target\n\nAllowing this was an unintended change in the 1.50 release, and may become an error in the \
                     future. For more information, see <https://github.com/rust-lang/cargo/issues/9562>.",
                    package.described()
                ));
            }
            said.add(&key, value, package, split)
                .map_err(|what| if what.contains(line) { what } else { wrong(&what) })?;
        }
        Ok(said)
    }

    fn add(
        &mut self,
        key: &str,
        value: String,
        package: &Package,
        split: impl Fn(&str) -> Result<(String, String), String>,
    ) -> Result<(), String> {
        let mut link_arg = |kind: Kind, end: LinkFor, value: String| {
            if package.names(kind).next().is_none() {
                return Err("the package has no such target".to_owned());
            }
            self.link_args.push((end, value));
            Ok(())
        };
        match key {
            "rustc-link-arg-bins" => link_arg(Kind::Program, LinkFor::Programs, value)?,
            "rustc-link-arg-tests" => link_arg(Kind::Test, LinkFor::Tests, value)?,
            "rustc-link-arg-benches" => link_arg(Kind::Bench, LinkFor::Benches, value)?,
            "rustc-link-arg-examples" => link_arg(Kind::Example, LinkFor::Examples, value)?,
            "rustc-link-arg-bin" => {
                let (name, value) = value.split_once('=').ok_or("no program is named")?;
                if !package.names(Kind::Program).any(|own| own == name) {
                    return Err(format!("the package has no program `{name}`"));
                }
                self.link_args.push((LinkFor::Program(name.to_owned()), value.to_owned()));
            }
            "rustc-link-arg-cdylib" | "rustc-cdylib-link-arg" => self.link_args.push((LinkFor::CLibraries, value)),
            "rustc-link-arg" => self.link_args.push((LinkFor::All, value)),
            "rustc-flags" => self.flags(&value)?,
            "rustc-link-lib" => self.libraries.push(value),
            "rustc-link-search" => self.library_folders.push(value),
            "rustc-cfg" => self.cfgs.push(value),
            "rustc-check-cfg" => self.check_cfgs.push(value),
            "rustc-env" => {
                let (name, value) = value.split_once('=').ok_or("the variable has no value")?;
                if name == "RUSTC_BOOTSTRAP" {
                    // With a stable rustc this is an error. We only know nightly ones.
                    self.warnings.push(format!(
                        "cannot set `RUSTC_BOOTSTRAP={value}` from build script of `{}`.\nnote: crates cannot set \
                         `RUSTC_BOOTSTRAP` themselves, as doing so would subvert the stability guarantees of Rust for your \
                         project.",
                        package.described()
                    ));
                } else {
                    self.variables.push((name.to_owned(), value.to_owned()));
                }
            }
            "warning" => self.warnings.push(value),
            "error" => self.errors.push(value),
            "rerun-if-changed" => self.rerun_if_changed.push(value.into()),
            "rerun-if-env-changed" => self.rerun_if_variable_changed.push(value),
            "metadata" => self.metadata.push(split(&value)?),
            _ => return Err(format!("the key `{key}` is not known")),
        }
        Ok(())
    }

    /// `-L folder -lname`, the only flags that are allowed.
    fn flags(&mut self, flags: &str) -> Result<(), String> {
        let mut words = flags.split_whitespace();
        while let Some(word) = words.next() {
            let (list, value) = if let Some(value) = word.strip_prefix("-l") {
                (&mut self.libraries, value)
            } else if let Some(value) = word.strip_prefix("-L") {
                (&mut self.library_folders, value)
            } else {
                return Err("only `-l` and `-L` are allowed".into());
            };
            let value = if value.is_empty() { words.next().ok_or("a flag has no value")? } else { value };
            list.push(value.to_owned());
        }
        Ok(())
    }
}

/// The folder in an argument for `-L`, without the kind that may stand in front of it.
pub fn folder_of(argument: &str) -> &Path {
    let kinds = ["dependency", "crate", "native", "framework", "all"];
    let folder =
        argument.split_once('=').filter(|(kind, _)| kinds.contains(kind)).map_or(argument, |(_, folder)| folder);
    Path::new(folder)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn package() -> Package {
        Package {
            name: "native-sys".into(),
            version: "1.0.0".into(),
            folder: "/p".into(),
            is_local: true,
            is_downloaded: false,
            variables: Vec::new(),
            lints: Vec::new(),
            features: Vec::new(),
            links: Some("native".into()),
            has_library: true,
            has_c_library: true,
            has_include: false,
            targets: vec![(Kind::Program, "tool".into())],
            without_harness: Vec::new(),
        }
    }

    fn pairs(list: &[(&str, &str)]) -> Vec<(String, String)> {
        list.iter().map(|(a, b)| ((*a).to_owned(), (*b).to_owned())).collect()
    }

    #[test]
    fn every_key_is_understood() {
        let output = b"\xFF not for Cargo\nhello\n  cargo:rustc-link-search=native=/usr/lib  \ncargo::rustc-link-lib=static=z\n\
            cargo:rustc-flags=-L /a -lb -L/c -l d\ncargo:rustc-cfg=fast\ncargo::rustc-cfg=level=\"2\"\n\
            cargo::rustc-check-cfg=cfg(fast)\ncargo:rustc-env=A=b=c\ncargo:include=/usr/include\ncargo::metadata=root=/usr\n\
            cargo:rustc-link-arg=-s\ncargo:rustc-link-arg-bin=tool=-x\ncargo:rustc-link-arg-bins=-y\n\
            cargo:rustc-cdylib-link-arg=-z\ncargo:rerun-if-changed=build.rs\ncargo:rerun-if-env-changed=CC\n\
            cargo:warning=careful\ncargo::error=no\ncargo:error=only metadata\ncargo:rustc-env=RUSTC_BOOTSTRAP=1";
        let said = Said::read(output, &package()).expect("valid");
        assert_eq!(said.library_folders, ["native=/usr/lib", "/a", "/c"]);
        assert_eq!(said.libraries, ["static=z", "b", "d"]);
        assert_eq!(said.cfgs, ["fast", "level=\"2\""]);
        assert_eq!(said.check_cfgs, ["cfg(fast)"]);
        assert_eq!(said.variables, pairs(&[("A", "b=c")]));
        assert_eq!(said.metadata, pairs(&[("include", "/usr/include"), ("root", "/usr"), ("error", "only metadata")]));
        let args: Vec<_> = said.link_args.iter().map(|(end, arg)| (end.clone(), arg.as_str())).collect();
        let tool = LinkFor::Program("tool".into());
        assert_eq!(args, [(LinkFor::All, "-s"), (tool, "-x"), (LinkFor::Programs, "-y"), (LinkFor::CLibraries, "-z")]);
        assert_eq!(said.rerun_if_changed, [Path::new("build.rs")]);
        assert_eq!(said.rerun_if_variable_changed, ["CC"]);
        assert_eq!((said.warnings.len(), said.errors.as_slice()), (2, &["no".to_owned()][..]));
    }

    #[test]
    fn arguments_for_a_library_that_is_not_there_are_a_warning() {
        let lines = b"cargo:rustc-cdylib-link-arg=-z\ncargo::rustc-link-arg-cdylib=-y\ncargo:rustc-link-arg=-s";
        assert_eq!(Said::read(lines, &package()).expect("valid").warnings, [""; 0]);
        let package = Package { has_c_library: false, ..package() };
        let said = Said::read(lines, &package).expect("valid");
        let [old, new] = &said.warnings[..] else { panic!("{:?}", said.warnings) };
        let place = "was specified in the build script of native-sys v1.0.0 (/p), but";
        assert!(old.starts_with(&format!("cargo:rustc-cdylib-link-arg {place}")), "{old}");
        assert!(new.starts_with(&format!("cargo::rustc-link-arg-cdylib {place}")), "{new}");
        assert_eq!(said.link_args.len(), 3, "the linker gets them all the same");
    }

    #[test]
    fn what_cargo_refuses_is_an_error() {
        for line in [
            "cargo::hello",
            "cargo::hello=1",
            "cargo:hello",
            "cargo::metadata=hello",
            "cargo:rustc-flags=-O",
            "cargo:rustc-flags=-L",
            "cargo:rustc-env=A",
            "cargo:rustc-link-arg-bin=x",
            "cargo:rustc-link-arg-bin=other=x",
            "cargo:rustc-link-arg-tests=x",
            "cargo:rustc-link-arg-benches=x",
            "cargo:rustc-link-arg-examples=x",
        ] {
            let why = Said::read(line.as_bytes(), &package()).expect_err(line);
            assert!(why.contains(line) && why.contains("native-sys"), "{why}");
        }
    }

    #[test]
    fn a_folder_may_have_a_kind() {
        assert_eq!(folder_of("native=/usr/lib"), Path::new("/usr/lib"));
        assert_eq!(folder_of("/a=b"), Path::new("/a=b"));
    }
}
