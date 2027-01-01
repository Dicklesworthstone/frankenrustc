//! The arguments for Cargo. Cargo itself reads them too and refuses wrong ones, so here it is enough to find those that
//! matter to us, and those with which a build would not be what we make of it.

/// What we have to know about `cargo build …` or `cargo check …`.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Arguments {
    /// The value of `--manifest-path`.
    pub manifest: Option<String>,
    /// Whether there is a `--target`.
    pub has_platform: bool,
}

/// Options without a value.
#[rustfmt::skip]
const FLAGS: [&str; 21] = [
    "--all", "--all-features", "--all-targets", "--benches", "--bins", "--examples", "--frozen", "--ignore-rust-version",
    "--keep-going", "--lib", "--locked", "--no-default-features", "--offline", "--quiet", "--release", "--tests", "--verbose",
    "--workspace", "-q", "-r", "-v",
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
        let mut rest = arguments.iter().map(String::as_str).peekable();
        while let Some(argument) = rest.next() {
            if !argument.starts_with('-') {
                if command.is_some() || !matches!(argument, "build" | "check") {
                    return Err(format!("`{argument}` is not supported"));
                }
                command = Some(argument);
                continue;
            }
            let (name, value) = split(argument);
            let is_flag = FLAGS.contains(&name) && value.is_none();
            if !is_flag && !SETTINGS.contains(&name) {
                return Err(format!("the option `{argument}` is not supported"));
            }
            // Some can stand without a value. Then Cargo lists what there is.
            let next = if is_flag || value.is_some() { None } else { rest.next_if(|next| !next.starts_with('-')) };
            let value = value.or(next).unwrap_or_default();
            if TESTS.contains(&name) || name == "--profile" && value == "test" {
                of_tests = Some(name);
            }
            match name {
                "--manifest-path" => found.manifest = Some(value.to_owned()),
                "--target" => found.has_platform = true,
                _ => {}
            }
        }
        match (command, of_tests) {
            (None, _) => Err("there is no command".into()),
            (Some("check"), Some(name)) => Err(format!("`check` with `{name}` is not supported")),
            _ => Ok(found),
        }
    }
}

/// An option and the value that is written together with it: `--bin=name`, `-pname`, `-p=name`. `-vvq` is `-v`.
fn split(argument: &str) -> (&str, Option<&str>) {
    if argument.starts_with("--") {
        return argument.split_once('=').map_or((argument, None), |(name, value)| (name, Some(value)));
    }
    match argument.split_at_checked(2) {
        Some((name, value)) if !value.is_empty() && SETTINGS.contains(&name) => {
            (name, Some(value.strip_prefix('=').unwrap_or(value)))
        }
        Some((name, more)) if more.bytes().all(|letter| b"qrv".contains(&letter)) => (name, None),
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
        let none = Arguments::default();
        let with =
            |manifest: Option<&str>, has_platform| Arguments { manifest: manifest.map(str::to_owned), has_platform };
        for (text, found) in [
            ("build", none.clone()),
            ("check --workspace --exclude a -p b -pc -p=d -vvq -j4", none.clone()),
            ("build --all-targets --profile test", none.clone()),
            ("--locked build --release", none.clone()),
            ("build --bin --release", none),
            ("build --target x86_64-unknown-linux-musl", with(None, true)),
            ("build --target=x86_64-unknown-linux-musl", with(None, true)),
            ("build --manifest-path a/Cargo.toml", with(Some("a/Cargo.toml"), false)),
            ("check --manifest-path=a/Cargo.toml --target wasm32-wasip1", with(Some("a/Cargo.toml"), true)),
        ] {
            assert_eq!(read(text), Ok(found), "{text}");
        }
    }

    #[test]
    fn what_we_do_not_know_is_an_error() {
        for (text, named) in [
            ("run", "run"),
            ("b", "`b`"),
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
            ("build -- x", "`--`"),
            ("build x", "`x`"),
            ("-v", "no command"),
            ("check --all-targets", "--all-targets"),
            ("check --test=x", "--test"),
            ("check --profile test", "--profile"),
            ("check --profile=test", "--profile"),
        ] {
            let why = read(text).expect_err(text);
            assert!(why.contains(named), "{text}: {why}");
        }
    }
}
