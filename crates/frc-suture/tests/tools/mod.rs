//! The tools of the pinned toolchain, which never see our code.

use std::ffi::OsStr;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::LazyLock;
use std::{env, fs};

/// What a tool prints. It must succeed.
pub fn run(tool: &Path, args: &[&OsStr]) -> String {
    let out = Command::new(tool).args(args).output(); // ubs:ignore[rust.security.command-executable]
    let out = out.unwrap_or_else(|error| panic!("{}: {error}", tool.display()));
    assert!(out.status.success(), "{}: {}", tool.display(), String::from_utf8_lossy(&out.stderr));
    String::from_utf8_lossy(&out.stdout).into_owned()
}

pub fn rustc() -> PathBuf {
    env::var_os("RUSTC").unwrap_or_else(|| "rustc".into()).into()
}

pub fn sysroot() -> PathBuf {
    run(&rustc(), &["--print".as_ref(), "sysroot".as_ref()]).trim().into()
}

/// A tool of the toolchain. Without it nothing has been checked, so the test fails.
pub fn tool(name: &str) -> PathBuf {
    static TOOLS: LazyLock<PathBuf> = LazyLock::new(|| {
        let version = run(&rustc(), &["-vV".as_ref()]);
        let host = version.lines().find_map(|line| line.strip_prefix("host: ")).unwrap();
        sysroot().join("lib/rustlib").join(host).join("bin")
    });
    let tool = TOOLS.join(name);
    assert!(tool.exists(), "no {}: rustup component add llvm-tools", tool.display());
    tool
}

/// A folder for one test. It may have files of an earlier run, so a test writes whatever it reads.
pub fn folder(name: &str) -> PathBuf {
    let folder = Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
    fs::create_dir_all(&folder).unwrap();
    folder
}
