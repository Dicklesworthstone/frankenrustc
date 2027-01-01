//! The arguments for Cargo. Cargo itself reads them too and refuses wrong ones, so here it is enough to find those that
//! matter to us, and those with which a build would not be what we make of it.

/// What somebody wants from Cargo.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Task {
    #[default]
    Build,
    /// Nobody makes machine code of what was asked for.
    Check,
    /// Build a program and start it.
    Run,
    /// Build tests and start them.
    Test,
}

/// What we have to know about `cargo build …`, `cargo check …`, `cargo run …` or `cargo test …`.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Arguments {
    pub task: Task,
    /// What Cargo has to get if somebody asks it for the units: everything except what the program or the tests get.
    pub of_units: Vec<String>,
    /// What the program or each of the tests gets.
    pub of_programs: Vec<String>,
    /// Whether tests are only built: `--no-run`.
    pub only_builds: bool,
    /// Whether all tests run even if one fails: `--no-fail-fast`.
    pub runs_all: bool,
    /// Whether packages are named, with `--package` or `--exclude`.
    pub has_packages: bool,
    /// Whether it is about the whole workspace.
    pub is_workspace: bool,
    /// The value of `--manifest-path`.
    pub manifest: Option<String>,
    /// Whether there is a `--target`.
    pub has_platform: bool,
    /// The value of `--target-dir`.
    pub target: Option<String>,
    /// The value of `--jobs`: a number, perhaps a negative one, or `default`.
    pub jobs: Option<String>,
    /// The value of `--profile`. For `--release` it is `release`.
    pub profile: Option<String>,
    /// The value of `--message-format`.
    pub format: Option<String>,
    /// The value of `--color`.
    pub color: Option<String>,
    pub is_quiet: bool,
    pub is_verbose: bool,
    /// Whether to go on with other crates after one that cannot be built.
    pub keeps_going: bool,
}

/// Options without a value.
#[rustfmt::skip]
const FLAGS: [&str; 21] = [
    "--all", "--all-features", "--all-targets", "--benches", "--bins", "--doc", "--examples", "--frozen",
    "--ignore-rust-version", "--keep-going", "--lib", "--locked", "--no-default-features", "--no-fail-fast", "--no-run",
    "--offline", "--quiet", "--release", "--tests", "--verbose", "--workspace",
];

/// Options with a value.
#[rustfmt::skip]
const SETTINGS: [&str; 17] = [
    "--bench", "--bin", "--color", "--example", "--exclude", "--features", "--jobs", "--manifest-path", "--message-format",
    "--package", "--profile", "--target", "--target-dir", "--test", "-F", "-j", "-p",
];

/// With these `cargo check` checks tests too. The unit graph does not say which of its units are tests then.
const TESTS: [&str; 5] = ["--all-targets", "--bench", "--benches", "--test", "--tests"];

impl Arguments {
    /// Reads what stands behind `cargo`. An error says what we do not know.
    pub fn read(arguments: &[String]) -> Result<Arguments, String> {
        let mut found = Arguments::default();
        let mut command = None;
        let mut of_tests = None;
        let mut verbose = 0;
        let mut rest = arguments.iter().map(String::as_str).peekable();
        while let Some(argument) = rest.next() {
            if !argument.starts_with('-') {
                let task = match (command, argument) {
                    (None, "build") => Task::Build,
                    (None, "check") => Task::Check,
                    (None, "run") => Task::Run,
                    (None, "test") => Task::Test,
                    // The first word that is no option and no value is for the program, and so is all that follows.
                    (Some(Task::Run), _) => {
                        found.of_programs.push(argument.to_owned());
                        break;
                    }
                    // Cargo builds less if tests are named, no matter how. So one answer fits for all names.
                    (Some(Task::Test), _) if found.of_programs.is_empty() => {
                        found.of_units.push("NAME".into());
                        found.of_programs.push(argument.to_owned());
                        continue;
                    }
                    _ => return Err(format!("`{argument}` is not supported")),
                };
                command = Some(task);
                found.of_units.push(argument.to_owned());
                continue;
            }
            if argument == "--" && matches!(command, Some(Task::Run | Task::Test)) {
                break;
            }
            found.of_units.push(argument.to_owned());
            if let Some(letters) = letters(argument) {
                verbose += letters.matches('v').count();
                found.is_quiet |= letters.contains('q');
                if letters.contains('r') {
                    found.profile = Some("release".into());
                }
                continue;
            }
            let (name, value) = split(argument);
            let is_flag = FLAGS.contains(&name) && value.is_none();
            if !is_flag && !SETTINGS.contains(&name) {
                return Err(format!("the option `{argument}` is not supported"));
            }
            // Some can stand without a value. Then Cargo lists what there is.
            let is_value = |next: &&str| !next.starts_with('-') || matches!(name, "-j" | "--jobs") && is_number(next);
            let next = if is_flag || value.is_some() { None } else { rest.next_if(is_value) };
            found.of_units.extend(next.map(str::to_owned));
            let value = value.or(next).unwrap_or_default();
            if TESTS.contains(&name) || name == "--profile" && value == "test" {
                of_tests = Some(name);
            }
            let text = || Some(value.to_owned());
            match name {
                "--manifest-path" => found.manifest = text(),
                "--target" => found.has_platform = true,
                "--target-dir" => found.target = text(),
                "--jobs" | "-j" => found.jobs = text(),
                "--profile" => found.profile = text(),
                "--release" => found.profile = Some("release".into()),
                "--message-format" => found.format = text(),
                "--color" => found.color = text(),
                "--quiet" => found.is_quiet = true,
                "--verbose" => verbose += 1,
                "--keep-going" => found.keeps_going = true,
                "--no-run" => found.only_builds = true,
                "--no-fail-fast" => found.runs_all = true,
                "--package" | "-p" | "--exclude" => found.has_packages = true,
                "--workspace" | "--all" => found.is_workspace = true,
                _ => {}
            }
        }
        found.of_programs.extend(rest.map(str::to_owned));
        found.is_verbose = verbose > 0;
        found.task = command.unwrap_or_default();
        match (command, of_tests) {
            (None, _) => Err("there is no command".into()),
            (Some(Task::Check), Some(name)) => Err(format!("`check` with `{name}` is not supported")),
            // Then the warnings about crates of others count too.
            _ if verbose > 1 => Err("`-vv` is not supported".into()),
            _ => Ok(found),
        }
    }
}

/// The letters of `-v`, `-q`, `-r` and of several together, as in `-vq`.
fn letters(argument: &str) -> Option<&str> {
    let letters = argument.strip_prefix('-')?;
    (!letters.is_empty() && letters.bytes().all(|letter| b"qrv".contains(&letter))).then_some(letters)
}

fn is_number(text: &str) -> bool {
    text.parse::<i32>().is_ok()
}

/// An option and the value that is written together with it: `--bin=name`, `-pname`, `-p=name`.
fn split(argument: &str) -> (&str, Option<&str>) {
    if argument.starts_with("--") {
        return argument.split_once('=').map_or((argument, None), |(name, value)| (name, Some(value)));
    }
    match argument.split_at_checked(2) {
        Some((name, value)) if !value.is_empty() && SETTINGS.contains(&name) => {
            (name, Some(value.strip_prefix('=').unwrap_or(value)))
        }
        _ => (argument, None),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn read(text: &str) -> Result<Arguments, String> {
        Arguments::read(&text.split(' ').map(str::to_owned).collect::<Vec<_>>())
    }

    #[test]
    fn what_matters_is_found() {
        let none = Arguments::default;
        let check = || Arguments { task: Task::Check, ..none() };
        let text = |text: &str| Some(text.to_owned());
        for (line, found) in [
            ("build", none()),
            (
                "build --workspace --exclude a -p b -pc -p=d",
                Arguments { is_workspace: true, has_packages: true, ..none() },
            ),
            ("build --all", Arguments { is_workspace: true, ..none() }),
            ("build -pc", Arguments { has_packages: true, ..none() }),
            ("check --package=a", Arguments { has_packages: true, ..check() }),
            ("-q check", Arguments { is_quiet: true, ..check() }),
            ("build --verbose", Arguments { is_verbose: true, ..none() }),
            ("build -rv", Arguments { is_verbose: true, profile: text("release"), ..none() }),
            ("build --all-targets --bin --locked", none()),
            ("build --target x86_64-unknown-linux-musl", Arguments { has_platform: true, ..none() }),
            ("build --target=x86_64-unknown-linux-musl", Arguments { has_platform: true, ..none() }),
            ("build --manifest-path a/Cargo.toml", Arguments { manifest: text("a/Cargo.toml"), ..none() }),
            (
                "check --manifest-path=a/Cargo.toml --target wasm32-wasip1",
                Arguments { manifest: text("a/Cargo.toml"), has_platform: true, ..check() },
            ),
            ("build --target-dir a --color never", Arguments { target: text("a"), color: text("never"), ..none() }),
            ("build --target-dir=a --keep-going", Arguments { target: text("a"), keeps_going: true, ..none() }),
            ("build --profile test", Arguments { profile: text("test"), ..none() }),
            ("--locked build --release", Arguments { profile: text("release"), ..none() }),
            ("build -r", Arguments { profile: text("release"), ..none() }),
            ("build -qr", Arguments { profile: text("release"), is_quiet: true, ..none() }),
            ("build --bin --release", Arguments { profile: text("release"), ..none() }),
            ("build -j4 --quiet", Arguments { jobs: text("4"), is_quiet: true, ..none() }),
            ("build -j -2 -q", Arguments { jobs: text("-2"), is_quiet: true, ..none() }),
            ("build --jobs default", Arguments { jobs: text("default"), ..none() }),
            ("build --message-format short", Arguments { format: text("short"), ..none() }),
        ] {
            let of_units = line.split(' ').map(str::to_owned).collect();
            assert_eq!(read(line), Ok(Arguments { of_units, ..found }), "{line}");
        }
    }

    #[test]
    fn programs_and_tests_have_arguments_of_their_own() {
        for (line, of_units, of_programs) in [
            ("run", "run", ""),
            ("run --", "run", ""),
            ("run -- a --b", "run", "a --b"),
            ("run a --b", "run", "a --b"),
            ("run -q a -q", "run -q", "a -q"),
            ("run --bin a b --bin c", "run --bin a", "b --bin c"),
            ("run -p a -- -p b --", "run -p a", "-p b --"),
            ("run a -- b", "run", "a -- b"),
            ("run --example=a -j 4 5", "run --example=a -j 4", "5"),
            ("test", "test", ""),
            ("test --doc --no-fail-fast", "test --doc --no-fail-fast", ""),
            ("test a", "test NAME", "a"),
            ("test a -p a --lib", "test NAME -p a --lib", "a"),
            ("test -p a a", "test -p a NAME", "a"),
            ("test --no-run a -- b --c", "test --no-run NAME", "a b --c"),
            ("test -- --nocapture a", "test", "--nocapture a"),
            ("test -- a -- b", "test", "a -- b"),
        ] {
            let found = read(line).expect(line);
            assert_eq!((found.of_units.join(" "), found.of_programs.join(" ")), (of_units.into(), of_programs.into()));
            assert_eq!(found.task, if line.starts_with("run") { Task::Run } else { Task::Test });
            assert_eq!(found.only_builds, line.contains("--no-run"), "{line}");
            assert_eq!(found.runs_all, line.contains("--no-fail-fast"), "{line}");
            assert_eq!(found.is_quiet, line == "run -q a -q", "{line}");
        }
    }

    #[test]
    fn what_we_do_not_know_is_an_error() {
        for (text, named) in [
            ("bench", "bench"),
            ("b", "`b`"),
            ("test a b", "`b`"),
            ("test --nocapture", "--nocapture"),
            ("run --affected", "--affected"),
            ("+nightly build", "+nightly"),
            ("build -Zbuild-std", "-Zbuild-std"),
            ("build --config a.toml", "--config"),
            ("build --unit-graph", "--unit-graph"),
            ("build --artifact-dir x", "--artifact-dir"),
            ("build --timings", "--timings"),
            ("build --release=yes", "--release=yes"),
            ("build -C x", "-C"),
            ("build -vx", "-vx"),
            ("build -é", "-é"),
            ("build -", "`-`"),
            ("build -- x", "`--`"),
            ("build x", "`x`"),
            ("-v", "no command"),
            ("check --all-targets", "--all-targets"),
            ("check --test=x", "--test"),
            ("check --profile test", "--profile"),
            ("check --profile=test", "--profile"),
            ("build -vv", "-vv"),
            ("build -v --verbose", "-vv"),
            ("build -vqv", "-vv"),
        ] {
            let why = read(text).expect_err(text);
            assert!(why.contains(named), "{text}: {why}");
        }
    }
}
