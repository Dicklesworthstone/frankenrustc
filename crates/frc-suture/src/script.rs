//! The few commands of linker scripts that stand in for a library, as in the `libc.so` of glibc, and the scripts with
//! which `rustc` says what a shared library shows to others.

use crate::object::Fault;

/// A file that a script names.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Named {
    /// A path, a file name, or `-l` and the name of a library.
    pub name: String,
    /// Whether the program should ask for the library only if it uses it.
    pub as_needed: bool,
}

/// The files that a script names, in their order.
pub fn read(script: &[u8]) -> Result<Vec<Named>, Fault> {
    use Fault::{Broken, Unsupported};
    let text = str::from_utf8(script).map_err(|_| Unsupported("not a file that a linker reads"))?;
    let words = words(text)?;
    let mut words = words.into_iter().peekable();
    let mut files = Vec::new();
    while let Some(command) = words.next() {
        if !matches!(command, "GROUP" | "INPUT" | "OUTPUT_FORMAT") {
            return Err(Unsupported("a linker script with other commands"));
        }
        if words.next() != Some("(") {
            return Err(Broken("a command of a linker script without its list"));
        }
        // The lists in lists are those of `AS_NEEDED`.
        let mut as_needed = false;
        loop {
            match words.next().ok_or(Broken("a linker script ends inside of a list"))? {
                ")" if as_needed => as_needed = false,
                ")" => break,
                "AS_NEEDED" if !as_needed && words.next_if_eq(&"(").is_some() => as_needed = true,
                "," => {}
                "(" => return Err(Broken("a list in a list")),
                "elf64-x86-64" | "elf64-littleaarch64" if command == "OUTPUT_FORMAT" => {}
                _ if command == "OUTPUT_FORMAT" => return Err(Unsupported("a linker script for another processor")),
                name => files.push(Named { name: name.trim_matches('"').to_owned(), as_needed }),
            }
        }
        words.next_if_eq(&";");
    }
    Ok(files)
}

/// The names in a version script that has no versions: a list of names for everybody, while all others are local.
pub fn exports(script: &[u8]) -> Result<Vec<String>, Fault> {
    let other = Fault::Unsupported("a version script with more than a list of names");
    let mut words = words(str::from_utf8(script).map_err(|_| other)?)?.into_iter().peekable();
    let mut names = Vec::new();
    if words.next() != Some("{") {
        return Err(other);
    }
    if words.next_if_eq(&"global:").is_some() {
        while let Some(name) = words.next_if(|word| *word != "local:") {
            // Others could be patterns.
            let is_plain = |byte: u8| byte.is_ascii_alphanumeric() || matches!(byte, b'_' | b'.' | b'$');
            if !name.bytes().all(is_plain) || words.next() != Some(";") {
                return Err(other);
            }
            names.push(name.to_owned());
        }
    }
    if words.collect::<Vec<_>>() != ["local:", "*", ";", "}", ";"] {
        return Err(other);
    }
    Ok(names)
}

/// The words of a script, without comments.
fn words(mut text: &str) -> Result<Vec<&str>, Fault> {
    let mut words = Vec::new();
    loop {
        text = text.trim_start();
        let Some(first) = text.chars().next() else { return Ok(words) };
        let len = if let Some(comment) = text.strip_prefix("/*") {
            let end = comment.find("*/").ok_or(Fault::Broken("a comment without an end"))?;
            text = &comment[end + 2..];
            continue;
        } else if let Some(quoted) = text.strip_prefix('"') {
            quoted.find('"').ok_or(Fault::Broken("a quotation mark without the other one"))? + 2
        } else if matches!(first, '(' | ')' | ',' | ';') {
            1
        } else {
            text.find(|c: char| c.is_whitespace() || matches!(c, '(' | ')' | ',' | ';' | '"')).unwrap_or(text.len())
        };
        let (word, rest) = text.split_at(len);
        words.push(word);
        text = rest;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn named(name: &str, as_needed: bool) -> Named {
        Named { name: name.into(), as_needed }
    }

    #[test]
    fn the_script_of_glibc_names_its_files() {
        let script =
            b"/* GNU ld script\n   Use the shared library, but some functions are only in\n   the static library. */
OUTPUT_FORMAT(elf64-x86-64)
GROUP ( /lib/x86_64-linux-gnu/libc.so.6 /usr/lib/libc_nonshared.a  AS_NEEDED ( /lib64/ld-linux-x86-64.so.2 ) )\n";
        let wanted = [
            named("/lib/x86_64-linux-gnu/libc.so.6", false),
            named("/usr/lib/libc_nonshared.a", false),
            named("/lib64/ld-linux-x86-64.so.2", true),
        ];
        assert_eq!(read(script).unwrap(), wanted);
        // As ncurses and libgcc_s have it.
        let script = b"INPUT(libncurses.so.6 -ltinfo);GROUP(\"a b.so\",AS_NEEDED(c.so)d.a)";
        let wanted =
            [("libncurses.so.6", false), ("-ltinfo", false), ("a b.so", false), ("c.so", true), ("d.a", false)];
        assert_eq!(read(script).unwrap(), wanted.map(|(name, as_needed)| named(name, as_needed)));
        assert_eq!(read(b" /* nothing */ "), Ok(vec![]));
    }

    #[test]
    fn other_scripts_are_not_guessed() {
        use Fault::{Broken, Unsupported};
        assert_eq!(read(b"SECTIONS { }"), Err(Unsupported("a linker script with other commands")));
        assert_eq!(read(b"OUTPUT_FORMAT(elf32-i386)"), Err(Unsupported("a linker script for another processor")));
        assert_eq!(read(b"\xff\xfe"), Err(Unsupported("not a file that a linker reads")));
        assert_eq!(read(b"GROUP ( a"), Err(Broken("a linker script ends inside of a list")));
        assert_eq!(read(b"GROUP ( a ( b ) )"), Err(Broken("a list in a list")));
        assert_eq!(read(b"GROUP a"), Err(Broken("a command of a linker script without its list")));
        assert_eq!(read(b"/* GROUP(a)"), Err(Broken("a comment without an end")));
        assert_eq!(read(b"GROUP(\"a)"), Err(Broken("a quotation mark without the other one")));
    }

    #[test]
    fn version_scripts_of_rustc_are_lists() {
        // As in `export_symbols` of `rustc_codegen_ssa`, with and without names.
        assert_eq!(
            exports(b"{\n  global:\n    a$b.c;\n    _RN1;\n\n  local:\n    *;\n};\n").unwrap(),
            ["a$b.c", "_RN1"]
        );
        assert_eq!(exports(b"{\n\n  local:\n    *;\n};\n").unwrap(), [""; 0]);
        let other = Err(Fault::Unsupported("a version script with more than a list of names"));
        for script in [
            &b"V1 { global: a; local: *; };"[..],
            b"{ global: a*; local: *; };",
            b"{ global: extern \"C++\" { a; }; local: *; };",
            b"{ global: a; };",
            b"{ global: a; local: b; };",
            b"{ global: a; local: *; } V1;",
            b"{ global: a; local: *; }; V2 { global: b; };",
            b"{ global: a local: *; };",
            b"",
            b"\xff",
        ] {
            assert_eq!(exports(script), other, "{}", String::from_utf8_lossy(script));
        }
    }
}
