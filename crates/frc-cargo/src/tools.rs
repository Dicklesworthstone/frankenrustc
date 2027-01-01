//! What Cargo and rustc say when we ask them.
//!
//! The question to rustc about a platform, and how its answer is read, follow
//! `src/compiler/build_context/target_info.rs` of Cargo at commit 09f5d233d6a3eca7f7eeae6b6d637bf81bc3c00d (MIT or
//! Apache-2.0).

use crate::Problem;
use crate::arguments::{Arguments, Task};
use crate::config::{self, Cfg, Config, Environment};
use asupersync::cx::Cx;
use asupersync::process::{Command, Output};
use std::path::{Path, PathBuf};

/// A platform for which something is compiled.
#[derive(Clone, Debug, PartialEq)]
pub struct Platform {
    /// `x86_64-unknown-linux-gnu`
    pub triple: String,
    /// The flags that the user wants for it, from `RUSTFLAGS` or the configuration.
    pub flags: Vec<String>,
    /// The same for rustdoc.
    pub doc_flags: Vec<String>,
    pub cfg: Vec<Cfg>,
    /// What stands before and after the name of a crate in the name of the file, for each crate type that it can make.
    pub names: Vec<(String, String, String)>,
    /// The values of `-C split-debuginfo` that it has.
    pub splits: Vec<String>,
    /// The folder with the libraries of Rust's toolchain.
    pub libraries: PathBuf,
    pub linker: Option<String>,
    /// The program that has to start all programs and tests for it, if the user wants one.
    pub runner: Option<String>,
}

/// What is compiled for a platform.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Role {
    /// It is our own, and there is no other.
    Everything,
    /// It is our own, but the user named a platform, perhaps the same one. What runs while we build has no flags then.
    OnlyWhileBuilding,
    /// The user named it.
    Target,
}

const CRATE_TYPES: [&str; 6] = ["bin", "rlib", "dylib", "cdylib", "staticlib", "proc-macro"];

impl Platform {
    /// What stands before and after the name of a crate in the name of the file.
    pub fn name_of(&self, crate_type: &str) -> Result<(&str, &str), String> {
        let wanted = if crate_type == "lib" { "rlib" } else { crate_type };
        let name = self.names.iter().find(|(name, _, _)| name == wanted);
        let (_, before, after) = name.ok_or_else(|| format!("{} has no `{crate_type}`", self.triple))?;
        Ok((before, after))
    }

    /// Asks rustc about a platform.
    pub async fn ask(
        cx: &Cx,
        rustc: &Path,
        environment: &Environment,
        config: &Config<'_>,
        triple: &str,
        role: Role,
    ) -> Result<Platform, Problem> {
        let target = (role == Role::Target).then_some(triple);
        let flags = |cfg: Option<&[Cfg]>| {
            if role == Role::OnlyWhileBuilding { Vec::new() } else { config.flags("rustflags", triple, cfg) }
        };
        let mut environment = environment.clone();
        environment.extend(config.variables());
        environment.remove("RUSTC_LOG");
        let mut now = flags(None);
        let mut is_second = false;
        loop {
            let mut arguments: Vec<&str> = vec!["-", "--crate-name", "___", "--print=file-names"];
            arguments.extend(now.iter().map(String::as_str));
            arguments.extend(target.into_iter().flat_map(|target| ["--target", target]));
            arguments.extend(CRATE_TYPES.iter().flat_map(|name| ["--crate-type", name]));
            arguments.extend([
                "--print=sysroot",
                "--print=split-debuginfo",
                "--print=crate-name",
                "--print=cfg",
                "-Wwarnings",
            ]);
            let output = run(cx, rustc, &arguments, None, &environment).await.map_err(Problem::Failed)?;
            let (text, errors) = (String::from_utf8_lossy(&output.stdout), String::from_utf8_lossy(&output.stderr));
            if !output.status.success() {
                return Err(Problem::Unsupported(format!(
                    "rustc does not know the platform `{triple}`: {}",
                    errors.trim()
                )));
            }
            let read = Platform::read(triple, &text, &errors);
            let mut platform =
                read.ok_or_else(|| Problem::Unsupported(format!("rustc says about `{triple}`: {text}")))?;
            // Conditions in the configuration can depend on the flags, and the flags on them. Cargo asks twice at most.
            let next = flags(Some(&platform.cfg));
            if next != now && !is_second {
                is_second = true;
                now = next;
                continue;
            }
            platform.linker = config.linker(triple, &platform.cfg).map_err(Problem::Unsupported)?;
            platform.runner = config.runner(triple, &platform.cfg);
            platform.doc_flags = config.flags("rustdocflags", triple, Some(&platform.cfg));
            platform.flags = now;
            return Ok(platform);
        }
    }

    fn read(triple: &str, text: &str, errors: &str) -> Option<Platform> {
        let mut lines = text.lines();
        let mut names = Vec::new();
        for name in CRATE_TYPES {
            let named = format!("crate type `{name}`");
            let is_missing = |line: &str| {
                (line.contains("unsupported crate type") || line.contains("unknown crate type"))
                    && line.contains(&named)
            };
            if !errors.lines().any(is_missing) {
                let (before, after) = lines.next()?.trim().split_once("___")?;
                names.push((name.to_owned(), before.to_owned(), after.to_owned()));
            }
        }
        let libraries = Path::new(lines.next()?).join("lib/rustlib").join(triple).join("lib");
        let mut splits = Vec::new();
        loop {
            match lines.next()? {
                "___" => break,
                split => splits.push(split.to_owned()),
            }
        }
        let cfg = lines.filter(|line| *line != "proc_macro").map(config::cfg).collect();
        Some(Platform {
            triple: triple.to_owned(),
            flags: Vec::new(),
            doc_flags: Vec::new(),
            cfg,
            names,
            splits,
            libraries,
            linker: None,
            runner: None,
        })
    }
}

/// What `rustc -vV` says, and the name of our own platform in it.
pub async fn version(cx: &Cx, rustc: &Path, environment: &Environment) -> Result<(String, String), Problem> {
    let output = run(cx, rustc, &["-vV"], None, environment).await.map_err(Problem::Failed)?;
    let text = String::from_utf8_lossy(&output.stdout).into_owned();
    let host = text.lines().find_map(|line| line.strip_prefix("host: ")).map(str::to_owned);
    match host {
        Some(host) if output.status.success() => Ok((text, host)),
        _ => Err(Problem::Failed(format!("{} does not say which version it is", rustc.display()))),
    }
}

/// Asks Cargo for the unit graph. Gives what it printed: the graph, and what it had to say besides.
pub async fn graph(
    cx: &Cx,
    cargo: &Path,
    arguments: &Arguments,
    folder: &Path,
    environment: &Environment,
) -> Result<(String, String), Problem> {
    let mut all: Vec<&str> = arguments.of_units.iter().map(String::as_str).collect();
    all.extend(["--unit-graph", "-Zunstable-options"]);
    let output = run(cx, cargo, &all, Some(folder), environment).await.map_err(Problem::Failed)?;
    let mut messages = String::from_utf8_lossy(&output.stderr).into_owned();
    // After the graph, `cargo run` looks for the program that it has not built, and panics. If Cargo refuses something, it
    // does so before, and prints no graph.
    let is_answer = arguments.task == Task::Run && !output.stdout.is_empty();
    if is_answer && let Some(end) = messages.find("\nthread 'main'") {
        messages.truncate(end);
    }
    if !output.status.success() && !is_answer {
        // Cargo was ended by a signal if it has no code.
        return Err(Problem::Refused { code: output.status.code().unwrap_or(101), messages });
    }
    let text =
        String::from_utf8(output.stdout).map_err(|_| Problem::Unsupported("Cargo's answer is not UTF-8".into()))?;
    Ok((text, messages))
}

/// Asks a program something, and waits until it is gone. It ends at once if this is dropped, and on Linux also if we end in
/// any way: a Cargo that goes on alone keeps others from its folders.
pub async fn run(
    cx: &Cx,
    program: &Path,
    arguments: &[&str],
    folder: Option<&Path>,
    environment: &Environment,
) -> Result<Output, String> {
    let mut command = Command::new(program); // ubs:ignore - Cargo, rustc or Igor, as the caller names them
    command.args(arguments).env_clear().envs(environment).kill_on_drop(true);
    if let Some(folder) = folder {
        command.current_dir(folder);
    }
    if cfg!(target_os = "linux") {
        command.parent_death_signal(Some(TERMINATE));
    }
    command.output_async(cx).await.map_err(|error| format!("{}: {error}", program.display()))
}

/// SIGTERM, which has this number everywhere.
pub const TERMINATE: i32 = 15;

#[cfg(test)]
mod tests {
    use super::*;

    const ANSWER: &str = "___\nlib___.rlib\nlib___.so\nlib___.so\nlib___.a\nlib___.so\n/toolchain\noff\npacked\n___\n\
        debug_assertions\npanic=\"unwind\"\nproc_macro\ntarget_os=\"linux\"\nunix\n";

    #[test]
    fn the_answer_of_rustc_is_read() {
        let platform = Platform::read("x86_64-unknown-linux-gnu", ANSWER, "").expect("valid");
        assert_eq!(platform.name_of("bin"), Ok(("", "")));
        assert_eq!(platform.name_of("lib"), Ok(("lib", ".rlib")));
        assert_eq!(platform.name_of("proc-macro"), Ok(("lib", ".so")));
        assert_eq!(platform.splits, ["off", "packed"]);
        assert_eq!(platform.libraries, Path::new("/toolchain/lib/rustlib/x86_64-unknown-linux-gnu/lib"));
        assert!(platform.cfg.contains(&("target_os".into(), Some("linux".into()))));
        assert!(!platform.cfg.iter().any(|(name, _)| name == "proc_macro"));
    }

    #[test]
    fn a_platform_need_not_have_every_crate_type() {
        let text = "___.wasm\nlib___.rlib\n___.wasm\nlib___.a\n/toolchain\noff\n___\npanic=\"abort\"\n";
        let errors = "warning: dropping unsupported crate type `dylib` for target `wasm32-unknown-unknown`\n\n\
            warning: dropping unsupported crate type `proc-macro` for target `wasm32-unknown-unknown`\n";
        let platform = Platform::read("wasm32-unknown-unknown", text, errors).expect("valid");
        assert_eq!(platform.name_of("cdylib"), Ok(("", ".wasm")));
        assert_eq!(platform.name_of("staticlib"), Ok(("lib", ".a")));
        assert!(platform.name_of("dylib").is_err() && platform.name_of("proc-macro").is_err());
        assert_eq!(Platform::read("wasm32-unknown-unknown", text, ""), None);
    }
}
