//! Records which compiler Igor is built against, and where its libraries are.

use std::process::Command;

fn main() -> Result<(), String> {
    println!("cargo::rerun-if-changed=build.rs");
    println!("cargo::rerun-if-env-changed=RUSTC");
    let rustc = std::env::var("RUSTC").expect("Cargo sets RUSTC");
    let ask = |args: &[&str]| {
        let output = Command::new(&rustc).args(args).output().expect("rustc runs");
        assert!(output.status.success(), "{rustc} {args:?} failed");
        String::from_utf8(output.stdout).expect("rustc prints UTF-8")
    };
    let version = ask(&["-vV"]);
    let field = |name: &str| {
        let line = version.lines().find_map(|line| line.strip_prefix(name));
        line.map(str::trim).ok_or(format!("rustc -vV has no line {name:?}"))
    };
    println!("cargo::rustc-env=IGOR_BUILT_AGAINST={} ({})", field("release:")?, field("commit-hash:")?);
    println!("cargo::rustc-link-arg=-Wl,-rpath,{}/lib", ask(&["--print", "sysroot"]).trim());
    Ok(())
}
