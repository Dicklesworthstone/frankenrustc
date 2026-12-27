//! Generates the encoders from the tables. A mistake in a table stops the build and names its line.

mod a64;
mod table;
mod x64;

use std::path::Path;
use std::{env, fs, process};

type Generate = fn(&str) -> Result<String, table::TableError>;

fn main() {
    println!("cargo::rerun-if-changed=build");
    let out = env::var("OUT_DIR").expect("cargo sets OUT_DIR");
    for (name, generate) in [("x86_64", x64::generate as Generate), ("aarch64", a64::generate as Generate)] {
        let path = format!("tables/{name}.isa");
        println!("cargo::rerun-if-changed={path}");
        let text = fs::read_to_string(&path).unwrap_or_else(|e| panic!("{path}: {e}"));
        match generate(&text) {
            Ok(code) => fs::write(Path::new(&out).join(format!("{name}.rs")), code).expect("OUT_DIR is writable"),
            Err(e) => {
                println!("cargo::error={path}:{}: {}", e.line, e.message);
                process::exit(1);
            }
        }
    }
}
