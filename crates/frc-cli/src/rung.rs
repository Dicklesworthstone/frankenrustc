//! Who builds: Cargo (rung R0), or frc with rustc's front end and its own machine code and linker (rung R1).
//!
//! Each function here is a part of one table. A row that fits is the reason why Cargo has to build. Options that we do not
//! know are found before this, by [`frc_cargo::arguments`]. Nobody gets another program because of a wrong row, only a
//! slower build.
//!
//! For `check` nobody makes machine code of what the user asked for, only of build scripts and macros. So then it does not
//! matter what we have no machine code for, and [`of_tools`] only says who makes those.

use crate::tools::Tools;
use frc_cargo::arguments::Task;
use frc_cargo::graph::Graph;
use frc_cargo::{Build, Setting};

/// The only platform for which frc makes machine code.
pub const PLATFORM: &str = "x86_64-unknown-linux-gnu";

/// What the command alone says.
pub fn of_setting(setting: &Setting) -> Result<(), String> {
    let arguments = &setting.arguments;
    if let Some(format) = arguments.format.as_deref().filter(|format| *format != "human") {
        return Err(format!("`--message-format {format}` is not supported"));
    }
    match setting.profile.as_str() {
        name @ ("release" | "bench") if arguments.task != Task::Check => Err(optimized(name)),
        _ => Ok(()),
    }
}

/// What the project's toolchain and our own programs say.
pub fn of_tools(tools: &Tools) -> Result<(), String> {
    if tools.host() != PLATFORM {
        return Err(format!("frc makes no machine code for `{}` yet", tools.host()));
    }
    let igor = tools.igor.as_ref().map_err(String::clone)?;
    if igor.version != tools.version {
        let first = |text: &str| text.lines().next().unwrap_or_default().to_owned();
        return Err(format!(
            "the project uses `{}`, and {} is made for `{}`",
            first(&tools.version),
            igor.path.display(),
            first(&igor.version)
        ));
    }
    Ok(())
}

/// What the configuration says about programs and tests that start after the build.
pub fn of_start(build: &Build, task: Task) -> Result<(), String> {
    if let Task::Build | Task::Check = task {
        return Ok(());
    }
    let runner = build.graph.roots.iter().find_map(|root| build.platform(build.graph.unit(*root)).runner.as_ref());
    runner.map_or(Ok(()), |runner| Err(format!("the configuration names `{runner}` for starting programs")))
}

/// What the units of the build say.
pub fn of_graph(graph: &Graph, is_check: bool) -> Result<(), String> {
    if let Some((profile, name)) =
        graph.units.iter().find_map(|unit| Some((&unit.profile.name, unit.profile.codegen_backend.as_ref()?)))
    {
        return Err(format!("the profile `{profile}` wants machine code from `{name}`"));
    }
    if is_check {
        return Ok(());
    }
    if let Some(name) = graph.units.iter().filter_map(|unit| unit.platform.as_ref()).find(|name| *name != PLATFORM) {
        return Err(format!("frc makes no machine code for `{name}` yet"));
    }
    let root = graph.roots.iter().map(|root| &graph.unit(*root).profile).find(|profile| profile.opt_level != "0");
    root.map_or(Ok(()), |profile| Err(optimized(&profile.name)))
}

fn optimized(profile: &str) -> String {
    format!("the profile `{profile}` is optimized, and frc has no optimizer yet (CLI.11)")
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::tools::Igor;
    use frc_cargo::arguments::Arguments;
    use frc_cargo::json;
    use std::path::PathBuf;

    const VERSION: &str = "rustc 1.2.3-nightly (a 2026-01-01)\nbinary: rustc\nhost: x86_64-unknown-linux-gnu\n";

    fn setting(text: &str) -> Setting {
        let arguments: Vec<String> = text.split(' ').map(str::to_owned).collect();
        let arguments = Arguments::read(&arguments).expect("known");
        let profile = arguments.profile.clone().unwrap_or_else(|| "dev".to_owned());
        Setting { arguments, profile, target: PathBuf::new(), jobs: 1 }
    }

    fn tools(version: &str, igor: Result<&str, &str>) -> Tools {
        let igor = igor.map(|version| Igor {
            path: "/bin/frc-igor".into(),
            version: version.to_owned(),
            identity: String::new(),
        });
        Tools {
            sysroot: PathBuf::new(),
            cargo: PathBuf::new(),
            rustc: PathBuf::new(),
            version: version.to_owned(),
            igor: igor.map_err(str::to_owned),
        }
    }

    /// A library that is asked for and needs another one. `changes` are texts of the first graph and what to put there.
    fn graph(changes: &[(&str, &str)]) -> Graph {
        let unit = |name: &str, needs: &str| {
            format!(
                r#"{{"pkg_id": "path+file:///a#{name}@1.0.0", "target": {{"kind": ["lib"], "crate_types": ["lib"],
                "name": "{name}", "src_path": "/a/{name}.rs", "edition": "2024", "doc": true, "doctest": true, "test": true}},
                "profile": {{"name": "dev", "opt_level": "0-{name}", "lto": "false", "codegen_backend": null,
                "codegen_units": null, "debuginfo": 2, "split_debuginfo": null, "debug_assertions": true,
                "overflow_checks": true, "rpath": false, "incremental": true, "panic": "unwind",
                "strip": {{"resolved": "None"}}, "trim_paths": "none"}}, "platform": null, "mode": "build", "features": [],
                "dependencies": [{needs}]}}"#
            )
        };
        let need = r#"{"index": 1, "extern_crate_name": "b", "public": false, "noprelude": false, "nounused": false}"#;
        let mut text = format!(r#"{{"version": 1, "units": [{}, {}], "roots": [0]}}"#, unit("a", need), unit("b", ""));
        for (from, to) in changes.iter().copied().chain([("\"0-a\"", "\"0\""), ("\"0-b\"", "\"0\"")]) {
            text = text.replace(from, to);
        }
        Graph::read(&json::read(&text).expect("JSON")).expect("a graph")
    }

    #[test]
    fn what_frc_can_do_is_for_frc() {
        for text in [
            "build",
            "check",
            "build --message-format human --profile dev",
            "build --profile mine -j4",
            "check --release",
            "check --profile bench",
            "run -- --release",
            "test --no-run",
        ] {
            assert_eq!(of_setting(&setting(text)), Ok(()), "{text}");
        }
        assert_eq!(of_tools(&tools(VERSION, Ok(VERSION))), Ok(()));
        let ours = ("\"platform\": null", "\"platform\": \"x86_64-unknown-linux-gnu\"");
        // Only what was asked for has to be without optimization. The rest may come from LLVM.
        for changes in [&[][..], &[("\"0-b\"", "\"3\"")], &[ours]] {
            assert_eq!(of_graph(&graph(changes), false), Ok(()), "{changes:?}");
        }
        for change in [("\"0-a\"", "\"3\""), ("\"platform\": null", "\"platform\": \"wasm32-wasip1\"")] {
            assert_eq!(of_graph(&graph(&[change]), true), Ok(()), "{change:?}");
        }
    }

    #[test]
    fn what_it_cannot_do_is_for_cargo() {
        for (result, named) in [
            (of_setting(&setting("build --release")), "`release` is optimized"),
            (of_setting(&setting("build -r")), "`release` is optimized"),
            (of_setting(&setting("run --release")), "`release` is optimized"),
            (of_setting(&setting("test --message-format json")), "`--message-format json`"),
            (of_setting(&setting("check --message-format json")), "`--message-format json`"),
            (of_setting(&setting("build --profile bench")), "`bench` is optimized"),
            (of_setting(&setting("build --message-format=json")), "`--message-format json`"),
            (of_setting(&setting("build --message-format short")), "`--message-format short`"),
            (of_tools(&tools(VERSION, Err("there is no Igor"))), "there is no Igor"),
            (of_tools(&tools(&VERSION.replace("x86_64", "aarch64"), Ok(VERSION))), "`aarch64-unknown-linux-gnu`"),
            (of_tools(&tools(&VERSION.replace("1.2.3", "1.2.4"), Ok(VERSION))), "1.2.4"),
            (of_tools(&tools(VERSION, Ok(&VERSION.replace("1.2.3", "1.2.4")))), "made for `rustc 1.2.4"),
            (of_graph(&graph(&[("\"0-a\"", "\"1\"")]), false), "`dev` is optimized"),
            (of_graph(&graph(&[("\"platform\": null", "\"platform\": \"wasm32-wasip1\"")]), false), "`wasm32-wasip1`"),
            (of_graph(&graph(&[("\"codegen_backend\": null", "\"codegen_backend\": \"gcc\"")]), false), "from `gcc`"),
            (of_graph(&graph(&[("\"codegen_backend\": null", "\"codegen_backend\": \"gcc\"")]), true), "from `gcc`"),
        ] {
            let why = result.expect_err(named);
            assert!(why.contains(named), "{named}: {why}");
        }
    }
}
