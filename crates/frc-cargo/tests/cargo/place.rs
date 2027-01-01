//! A workspace with everything that changes command lines, in a folder of its own, and ways to ask Cargo and us about it.

use asupersync::runtime::RuntimeBuilder;
use asupersync::types::Budget;
use frc_cargo::config::Environment;
use frc_cargo::{Build, Problem, Request, Setting};
use std::fs;
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};

/// The folder of one test. It starts empty, so nothing is there that an earlier run has made.
pub struct Place {
    pub folder: PathBuf,
    /// All that Cargo gets to see. Nothing of the machine has a say, except its programs.
    pub environment: Environment,
}

/// The Cargo that runs this test, and the rustc beside it.
pub fn tools() -> (PathBuf, PathBuf) {
    let cargo = PathBuf::from(std::env::var_os("CARGO").expect("cargo runs the tests"));
    let cargo = cargo.canonicalize().expect("cargo is there");
    let rustc = cargo.with_file_name("rustc");
    (cargo, rustc)
}

impl Place {
    pub fn new(name: &str) -> Place {
        let folder = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("{name}-{}", std::process::id()));
        fs::create_dir_all(&folder).expect("a folder");
        let folder = folder.canonicalize().expect("a real folder");
        let home = folder.join("home").display().to_string();
        // Cargo looks for rustc there, and has to find the one that belongs to it.
        let bin = tools().0.parent().expect("a folder").display().to_string();
        let path = bin + ":" + &std::env::var("PATH").expect("a PATH");
        let environment = [("PATH", path), ("HOME", home.clone()), ("CARGO_HOME", home + "/cargo")];
        let environment = environment.into_iter().map(|(name, value)| (name.to_owned(), value)).collect();
        fs::create_dir_all(folder.join("home/cargo")).expect("a folder");
        Place { folder, environment }
    }

    /// The workspace below, in `work`.
    pub fn with_workspace(name: &str) -> Place {
        Place::with(name, FILES)
    }

    pub fn with(name: &str, files: &[(&str, &str)]) -> Place {
        let place = Place::new(name);
        for (path, text) in files {
            place.write(&format!("work/{path}"), text);
        }
        place
    }

    pub fn write(&self, path: &str, text: &str) {
        let path = self.folder.join(path);
        fs::create_dir_all(path.parent().expect("a folder")).expect("a folder");
        fs::write(&path, text).unwrap_or_else(|error| panic!("{}: {error}", path.display())); // ubs:ignore - the test fails
    }

    /// Writes a program that can run at once. What a test itself has open for writing is open in each program that another
    /// test starts at the same time, for a moment, and until then the system runs no such file. So a shell writes it.
    pub fn program(&self, path: &str, text: &[u8]) -> PathBuf {
        let path = self.folder.join(path);
        fs::create_dir_all(path.parent().expect("a folder")).expect("a folder");
        let write = "rm -f \"$1\" && cat > \"$1\" && chmod 755 \"$1\"";
        let mut shell = Command::new("/bin/sh");
        let mut shell = shell.args(["-c", write, "sh"]).arg(&path).stdin(Stdio::piped()).spawn().expect("a shell");
        shell.stdin.take().expect("a pipe").write_all(text).expect("the shell reads it");
        assert!(shell.wait().expect("it ends").success(), "{}", path.display());
        path
    }

    /// Changes one part of a file that is there.
    pub fn change(&self, path: &str, from: &str, to: &str) {
        let text = fs::read_to_string(self.folder.join(path)).expect("a file");
        assert!(text.contains(from), "{path} has no {from}");
        self.write(path, &text.replace(from, to));
    }

    pub fn work(&self) -> PathBuf {
        self.folder.join("work")
    }

    /// Starts Cargo in a folder.
    pub fn cargo(&self, folder: &Path, arguments: &[&str], more: &[(&str, &str)]) -> Output {
        let mut cargo = Command::new(tools().0);
        cargo.args(arguments).current_dir(folder).env_clear().envs(&self.environment).envs(more.iter().copied());
        cargo.output().expect("cargo starts")
    }

    /// What we make of arguments and the configuration without asking Cargo.
    pub fn setting(&self, folder: &Path, arguments: &[&str]) -> Result<Setting, String> {
        let arguments: Vec<String> = arguments.iter().map(|argument| (*argument).to_owned()).collect();
        Setting::read(folder, &arguments, &self.environment)
    }

    /// Asks us. `store` is a folder for answers.
    pub fn find(&self, folder: &Path, arguments: &[&str], store: Option<&Path>) -> Result<Build, Problem> {
        self.find_with(&tools().0, folder, arguments, store)
    }

    /// Asks us, with another Cargo.
    pub fn find_with(
        &self,
        cargo: &Path,
        folder: &Path,
        arguments: &[&str],
        store: Option<&Path>,
    ) -> Result<Build, Problem> {
        let rustc = tools().1;
        let arguments: Vec<String> = arguments.iter().map(|argument| (*argument).to_owned()).collect();
        let environment = &self.environment;
        let request = Request { cargo, rustc: &rustc, folder, arguments: &arguments, environment, store };
        let runtime = RuntimeBuilder::new().worker_threads(1).build().expect("a runtime");
        let cx = runtime.handle().request_cx_with_budget(Budget::INFINITE);
        runtime.block_on(Build::find(&cx, &request))
    }
}

/// Writes down what it was started with, in the folder that `OUT_DIR` names, and then says things to Cargo.
macro_rules! script {
    ($says:literal) => {
        concat!(
            r#"fn main() {
    let out = std::env::var("OUT_DIR").unwrap();
    let mut text = format!("{}\0", std::env::current_dir().unwrap().display());
    for (name, value) in std::env::vars() {
        text.push_str(&format!("{name}={value}\0"));
    }
    std::fs::write(format!("{out}/seen"), text).unwrap();
"#,
            $says,
            "\n}\n"
        )
    };
}

/// A library with a build script that names another folder than the one it got.
pub const OWN_FOLDER: &[(&str, &str)] = &[
    ("Cargo.toml", "[package]\nname = \"one\"\nedition = \"2024\"\n"),
    ("build.rs", script!("println!(\"cargo::rustc-env=OUT_DIR=own\");")),
    ("src/lib.rs", "//! ```\n//! assert_eq!(env!(\"OUT_DIR\"), \"own\");\n//! ```\n"),
];

/// A program and its build script that both need a shared library of Rust, and another library once with a feature and once
/// without. Nothing else is different between these two.
pub const SHARED: &[(&str, &str)] = &[
    (
        "Cargo.toml",
        "[package]\nname = \"uses\"\nversion = \"0.1.0\"\nedition = \"2024\"\n[workspace]\n\
         [dependencies]\nshared = { path = \"shared\" }\ntwice = { path = \"twice\" }\n\
         [build-dependencies]\nshared = { path = \"shared\" }\ntwice = { path = \"twice\", features = [\"more\"] }\n\
         [profile.dev]\ndebug = 0\ncodegen-units = 4\n[profile.dev.build-override]\ncodegen-units = 4\n",
    ),
    ("build.rs", script!("println!(\"cargo::rustc-env=SHARED={} {}\", shared::shared(), twice::MORE);")),
    ("src/main.rs", "fn main() { println!(\"{} {} {}\", env!(\"SHARED\"), shared::shared(), twice::MORE); }"),
    (
        "twice/Cargo.toml",
        "[package]\nname = \"twice\"\nversion = \"0.1.0\"\nedition = \"2024\"\n[features]\nmore = []\n",
    ),
    ("twice/src/lib.rs", "pub const MORE: bool = cfg!(feature = \"more\");"),
    (
        "shared/Cargo.toml",
        "[package]\nname = \"shared\"\nversion = \"0.1.0\"\nedition = \"2024\"\n[lib]\ncrate-type = [\"dylib\"]\n",
    ),
    ("shared/src/lib.rs", "pub fn shared() -> u32 { 5 }"),
];

/// A workspace without anything from a network. What comes from a registry lies in `vendor`.
const FILES: &[(&str, &str)] = &[
    (
        ".cargo/config.toml",
        r#"
        [source.crates-io]
        replace-with = "here"
        [source.here]
        directory = "vendor"
        "#,
    ),
    ("LICENSE", "Do what you like."),
    ("READ.md", "# Read"),
    (
        "Cargo.toml",
        r#"
        [workspace]
        members = ["app", "crates/*"]
        # `far` would be a member too, because one of them needs it.
        exclude = ["crates/outside", "far"]
        resolver = "2"

        [workspace.package]
        version = "1.2.3-beta.4+build.5"
        edition = "2021"
        authors = ["A <a@example.org>", "B"]
        description = "with \"quotes\" and é"
        homepage = "https://example.org"
        repository = "https://example.org/r"
        license-file = "LICENSE"
        readme = "READ.md"
        rust-version = "1.85"

        [workspace.dependencies]
        helper = { path = "crates/helper" }
        one = "1"

        [workspace.lints.rust]
        unused = { level = "warn", priority = -1 }
        dead_code = "allow"
        unused_mut = "allow"
        unexpected_cfgs = { level = "warn", check-cfg = ["cfg(fast)", 'cfg(level, values("2"))'] }
        [workspace.lints.clippy]
        all = "warn"

        [patch.crates-io]
        two = { path = "patched/two" }

        [profile.dev]
        # The programs of a test run would need several times as much room with what std has for debuggers.
        strip = "debuginfo"
        [profile.dev.package.one]
        opt-level = 2
        [profile.dev.build-override]
        opt-level = 1
        codegen-units = 3
        [profile.release]
        lto = "thin"
        codegen-units = 2
        panic = "abort"
        debug = "line-tables-only"
        [profile.fast]
        inherits = "release"
        lto = true
        opt-level = "s"
        strip = "symbols"
        rpath = true
        overflow-checks = true
        [profile.plain]
        inherits = "dev"
        debug = 1
        strip = "none"
        split-debuginfo = "off"
        debug-assertions = false
        lto = "off"
        incremental = false
        "#,
    ),
    (
        "app/Cargo.toml",
        r#"
        [package]
        name = "my-app"
        version.workspace = true
        edition.workspace = true
        authors.workspace = true
        description.workspace = true
        homepage.workspace = true
        repository.workspace = true
        license-file.workspace = true
        readme.workspace = true
        rust-version.workspace = true

        [lints]
        workspace = true

        [features]
        default = ["color"]
        color = ["dep:three"]
        extra = ["lib-a/more", "renamed"]

        [dependencies]
        lib-a = { path = "../crates/lib-a" }
        renamed = { package = "lib-b", path = "../crates/lib-b", optional = true }
        one.workspace = true
        two = "1"
        three = { version = "1", optional = true }
        macros = { path = "../crates/macros" }
        [target.'cfg(unix)'.dependencies]
        for-unix = { path = "../crates/for-unix" }
        [target.'cfg(windows)'.dependencies]
        four = "1"
        far = { path = "../far" }
        [build-dependencies]
        helper.workspace = true
        [dev-dependencies]
        for-tests = { path = "../crates/for-tests" }

        [[bin]]
        name = "second-tool"
        path = "src/second.rs"
        required-features = ["extra"]
        [[test]]
        name = "own"
        path = "tests/own/start.rs"
        harness = false
        [[bench]]
        name = "speed"
        harness = false
        "#,
    ),
    (
        "app/build.rs",
        script!(
            r#"
    println!("not for Cargo");
    println!("cargo:rustc-cfg=fast");
    println!("cargo::rustc-check-cfg=cfg(made)");
    println!("cargo::rustc-env=MADE={}", helper::help());
    println!("cargo::rustc-link-search=native={out}");
    println!("cargo::rustc-link-search=/usr/lib");
    println!("cargo::rustc-link-lib=m");
    println!("cargo::rustc-link-arg-bin=my-app=-L/one");
    println!("cargo::rustc-link-arg-bins=-L/programs");
    println!("cargo::rustc-link-arg-tests=-L/tests");
    println!("cargo::rustc-link-arg-benches=-L/benches");
    println!("cargo::rustc-link-arg-examples=-L/examples");
    println!("cargo::rustc-link-arg=-L/all");
    println!("cargo::rerun-if-changed=build.rs");
    assert_eq!(std::env::var("DEP_NATIVE_A_ROOT").as_deref(), Ok("/some where"));
"#
        ),
    ),
    (
        "app/src/lib.rs",
        r#"
        /// ```
        /// assert!(my_app::all().contains(one::one().to_string().as_str()) && for_tests::check("it"));
        /// ```
        pub fn all() -> String {
            let mut all = format!("{} {} {} {}", lib_a::a(), one::one(), two::two(), for_unix::name());
            #[cfg(feature = "color")]
            all.push_str(three::THREE);
            #[cfg(feature = "renamed")]
            all.push_str(renamed::B);
            if cfg!(fast) { all.push_str(" fast"); }
            all + macros::text!() + " " + env!("MADE") + " " + env!("CARGO_PKG_DESCRIPTION")
        }
        #[test]
        fn all_is_there() { assert!(for_tests::check(&all())); }
        "#,
    ),
    ("app/src/main.rs", "fn main() { println!(\"{} {}\", env!(\"CARGO_BIN_NAME\"), my_app::all()); }"),
    ("app/src/second.rs", "fn main() { println!(\"{} {}\", env!(\"CARGO_BIN_NAME\"), my_app::all()); }"),
    ("app/src/bin/third.rs", "fn main() { println!(\"{}\", env!(\"CARGO_CRATE_NAME\")); }"),
    ("app/src/bin/fourth/main.rs", "fn main() {}"),
    ("app/examples/show.rs", "fn main() { println!(\"{}\", my_app::all()); }"),
    (
        "app/tests/it.rs",
        "#[test] fn it() { assert!(for_tests::check(env!(\"CARGO_BIN_EXE_my-app\"))); let _ = env!(\"CARGO_TARGET_TMPDIR\"); }",
    ),
    ("app/tests/own/start.rs", "fn main() { assert!(cfg!(test)); println!(\"{}\", my_app::all()); }"),
    ("app/benches/speed.rs", "fn main() { println!(\"{}\", my_app::all()); }"),
    (
        "crates/lib-a/Cargo.toml",
        r#"
        [package]
        name = "lib-a"
        version = "0.1.0"
        edition = "2024"
        links = "native-a"
        readme = false
        [features]
        more = []
        other = []
        [dependencies]
        deep = { path = "../deep" }
        [lints.rust]
        unused = "deny"
        "#,
    ),
    (
        "crates/lib-a/build.rs",
        script!(
            r#"
    println!("cargo:root=/some where");
    println!("cargo::metadata=key=value");
    println!("cargo::rustc-link-search=native={out}/made");
    println!("cargo::rustc-flags=-L /opt/none");
    println!("cargo::rustc-link-lib=dylib=c");
    println!("cargo::rustc-cdylib-link-arg=-L/shared");
    println!("cargo::rustc-link-arg=-L/only/for/itself");
"#
        ),
    ),
    ("crates/lib-a/src/lib.rs", "pub fn a() -> u32 { deep::DEEP + if cfg!(feature = \"more\") { 10 } else { 0 } }"),
    ("far/Cargo.toml", "[package]\nname = \"far\"\nversion = \"1.0.0\"\nedition = \"2021\"\n"),
    ("far/src/lib.rs", ""),
    // In the edition of 2015 a list of programs is complete. So there is no `unlisted`, also not for the test.
    (
        "crates/lib-b/Cargo.toml",
        "[package]\nname = \"lib-b\"\nversion = \"0.2.0\"\n[lib]\nname = \"bee\"\n[[bin]]\nname = \"listed\"\npath = \"src/listed.rs\"\n",
    ),
    ("crates/lib-b/src/lib.rs", "pub const B: &'static str = \" b\";"),
    ("crates/lib-b/src/listed.rs", "fn main() {}"),
    ("crates/lib-b/src/bin/unlisted.rs", "fn main() {}"),
    ("crates/lib-b/tests/old.rs", "#[test] fn old() { assert!(!env!(\"CARGO_BIN_EXE_listed\").is_empty()); }"),
    (
        "crates/deep/Cargo.toml",
        "[package]\nname = \"deep\"\nversion = \"0.0.0\"\nedition = \"2018\"\ndescription = \"two\\nlines\"\n",
    ),
    ("crates/deep/README.txt", "Deep"),
    ("crates/deep/src/lib.rs", "pub const DEEP: u32 = 7;"),
    (
        "crates/helper/Cargo.toml",
        "[package]\nname = \"helper\"\nversion = \"0.3.0\"\nedition = \"2021\"\n[dependencies]\none = \"1\"\n",
    ),
    ("crates/helper/src/lib.rs", "pub fn help() -> u32 { one::one() + 1 }"),
    (
        "crates/macros/Cargo.toml",
        "[package]\nname = \"macros\"\nversion = \"0.4.0\"\nedition = \"2021\"\n[lib]\nproc-macro = true\n[dependencies]\nhelper.workspace = true\n",
    ),
    (
        "crates/macros/src/lib.rs",
        "/// ```\n/// assert_eq!(macros::text!(), \" 2\");\n/// ```\n#[proc_macro] pub fn text(_: proc_macro::TokenStream) -> proc_macro::TokenStream { format!(\"\\\" {}\\\"\", helper::help()).parse().unwrap() }",
    ),
    (
        "crates/for-unix/Cargo.toml",
        "[package]\nname = \"for-unix\"\nversion = \"0.5.0\"\nedition = \"2021\"\nlicense = \"MIT\"\n",
    ),
    ("crates/for-unix/src/lib.rs", "pub fn name() -> &'static str { \"unix\" }"),
    ("crates/for-tests/Cargo.toml", "[package]\nname = \"for-tests\"\nversion = \"0.6.0\"\nedition = \"2021\"\n"),
    ("crates/for-tests/src/lib.rs", "pub fn check(text: &str) -> bool { !text.is_empty() }"),
    (
        "crates/shared/Cargo.toml",
        "[package]\nname = \"shared-one\"\nversion = \"0.7.0\"\nedition = \"2021\"\n[lib]\ncrate-type = [\"lib\", \"cdylib\"]\n[dependencies]\nlib-a = { path = \"../lib-a\" }\n",
    ),
    ("crates/shared/src/lib.rs", "#[no_mangle] pub extern \"C\" fn shared_one() -> u32 { lib_a::a() }"),
    (
        "crates/archive/Cargo.toml",
        "[package]\nname = \"archive\"\nversion = \"0.8.0\"\nedition = \"2021\"\n[lib]\ncrate-type = [\"staticlib\"]\n[dependencies]\ndeep = { path = \"../deep\" }\n",
    ),
    ("crates/archive/src/lib.rs", "#[no_mangle] pub extern \"C\" fn archived() -> u32 { deep::DEEP }"),
    // Nobody may look in here: it does not belong to the workspace.
    ("crates/outside/Cargo.toml", "[package]\nname = \"outside\"\nversion = \"0.0.0\"\n[workspace]\n"),
    ("crates/outside/src/lib.rs", ""),
    ("patched/two/Cargo.toml", "[package]\nname = \"two\"\nversion = \"1.5.0\"\nedition = \"2021\"\n"),
    ("patched/two/src/lib.rs", "pub fn two() -> u32 { 22 }"),
    // What it denies to itself is nobody else's business, neither for rustc nor for Cargo.
    (
        "vendor/one/Cargo.toml",
        "[package]\nname = \"one\"\nversion = \"1.0.1\"\nedition = \"2018\"\nauthors = [\"Somebody\"]\nlicense = \"MIT\"\n[features]\ndefault = [\"std\"]\nstd = []\n[lints.rust]\nunused = \"deny\"\n[lints.cargo]\nunused_dependencies = \"deny\"\n",
    ),
    ("vendor/one/build.rs", script!("println!(\"cargo:rustc-cfg=vendored\\ncargo::rustc-link-search=/opt/of-one\");")),
    ("vendor/one/src/lib.rs", "pub fn one() -> u32 { let unused = 1; if cfg!(vendored) { 1 } else { 0 } }"),
    ("vendor/one/.cargo-checksum.json", r#"{"files":{}}"#),
    ("vendor/two/Cargo.toml", "[package]\nname = \"two\"\nversion = \"1.0.0\"\n"),
    ("vendor/two/src/lib.rs", "compile_error!(\"this one is patched\");"),
    ("vendor/two/.cargo-checksum.json", r#"{"files":{}}"#),
    (
        "vendor/three/Cargo.toml",
        "[package]\nname = \"three\"\nversion = \"1.3.0\"\nedition = \"2015\"\n[dependencies]\none = \"1\"\n[[bin]]\nname = \"not-built\"\npath = \"src/bin/x.rs\"\n",
    ),
    ("vendor/three/src/lib.rs", "extern crate one; pub const THREE: &'static str = \" three\";"),
    ("vendor/three/src/bin/x.rs", "compile_error!(\"nobody asked for this\");"),
    ("vendor/three/.cargo-checksum.json", r#"{"files":{}}"#),
    ("vendor/four/Cargo.toml", "[package]\nname = \"four\"\nversion = \"1.0.0\"\n"),
    ("vendor/four/src/lib.rs", ""),
    ("vendor/four/.cargo-checksum.json", r#"{"files":{}}"#),
];
