//! What rustc and Igor say about a crate on their standard error output.

use frc_cargo::json;
use frc_cargo::value::Value;

/// Something that rustc wants to tell the user.
#[derive(Clone, Debug, PartialEq)]
pub struct Diagnostic {
    /// `error`, `warning` or something else, such as `failure-note`.
    pub level: String,
    /// What the user reads, with colors, without the end of the line.
    pub text: String,
    /// Whether `cargo fix` can follow a suggestion in it.
    pub can_fix: bool,
}

/// Everything that was said about a crate.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct Report {
    pub diagnostics: Vec<Diagnostic>,
    /// Lines that are not for a program to read. A procedural macro can print them, for example.
    pub others: Vec<String>,
    pub code: Option<Code>,
    /// The first error that can come from what we made, and not only from the program of the user.
    pub doubt: Option<String>,
}

/// Who made the machine code of a crate.
#[derive(Clone, Debug, PartialEq)]
pub enum Code {
    /// The number of functions that our generator made, and for each one that it left to LLVM why it did.
    Ours { count: u64, left: Vec<String> },
    /// Everything comes from LLVM. Here is why.
    Llvm(String),
}

/// What these errors are about was made by us: a file for the linker, or the code of a procedural macro. With Cargo it may
/// work, so they are no verdict. The texts are those of rustc.
const DOUBTS: [&str; 6] = [
    "linking with ",
    "linker ",
    "could not exec the linker",
    "proc macro panicked",
    "proc-macro derive panicked",
    "custom attribute panicked",
];

impl Report {
    /// Takes in a line. True if it says that others can now read what they have to know about the crate.
    pub fn add(&mut self, line: &[u8]) -> bool {
        let line = String::from_utf8_lossy(line);
        let Some(message) = line.starts_with('{').then(|| json::read(&line).ok()).flatten() else {
            self.add_text(&line);
            return false;
        };
        let text = |name: &str| message.at(&[name]).and_then(Value::text);
        if let Some(rendered) = text("rendered") {
            let (about, level) = (text("message").unwrap_or_default(), text("level").unwrap_or_default());
            if level == "error" && self.doubt.is_none() && DOUBTS.iter().any(|start| about.starts_with(start)) {
                self.doubt = about.lines().next().map(str::to_owned);
            }
            // rustc counts what it has said at the end. Cargo does this too, and for all crates in the same way.
            let is_count = about.starts_with("aborting due to")
                || about.ends_with("warning emitted")
                || about.ends_with("warnings emitted");
            if !is_count {
                let text = rendered.strip_suffix('\n').unwrap_or(rendered).to_owned();
                let can_fix = list(&message, "children").iter().any(|child| list(child, "spans").iter().any(is_sure));
                self.diagnostics.push(Diagnostic { level: level.to_owned(), text, can_fix });
            }
        }
        text("emit") == Some("metadata")
    }

    fn add_text(&mut self, line: &str) {
        // `igor: NAME reflex 12 functions 34 us, llvm 1` and then a line `    SYMBOL: WHY` for each that LLVM makes, or
        // `igor: NAME llvm because of WHY`.
        if let Some((_, rest)) = line.strip_prefix("igor: ").and_then(|rest| rest.split_once(' ')) {
            if let Some(why) = rest.strip_prefix("llvm because of ") {
                self.code = Some(Code::Llvm(why.to_owned()));
                return;
            }
            let count = rest.strip_prefix("reflex ").and_then(|rest| rest.split_once(" functions ")?.0.parse().ok());
            if let Some(count) = count {
                self.code = Some(Code::Ours { count, left: Vec::new() });
                return;
            }
        }
        if let (Some(Code::Ours { left, .. }), Some((_, why))) =
            (&mut self.code, line.strip_prefix("    ").and_then(|line| line.split_once(": ")))
        {
            left.push(why.to_owned());
            return;
        }
        self.others.push(line.to_owned());
    }

    pub fn count(&self, level: &str) -> usize {
        self.diagnostics.iter().filter(|diagnostic| diagnostic.level == level).count()
    }
}

fn list<'m, 'v>(value: &'m Value<'v>, name: &str) -> &'m [Value<'v>] {
    value.at(&[name]).and_then(Value::list).unwrap_or_default()
}

/// Whether rustc is sure about what to write at a place instead.
fn is_sure(span: &Value<'_>) -> bool {
    span.at(&["suggestion_applicability"]).and_then(Value::text) == Some("MachineApplicable")
}

/// A text without colors and links.
pub fn plain(text: &str) -> String {
    let mut plain = String::with_capacity(text.len());
    let mut rest = text;
    while let Some((before, after)) = rest.split_once('\u{1b}') {
        plain.push_str(before);
        rest = if let Some(color) = after.strip_prefix('[') {
            // `ESC [ 1 ; 31 m`: a letter ends it.
            color.find(|letter: char| ('@'..='~').contains(&letter)).map_or("", |end| &color[end + 1..])
        } else if let Some(link) = after.strip_prefix(']') {
            // `ESC ] 8 ; ; ADDRESS ESC \`
            link.split_once("\u{1b}\\").map_or("", |(_, rest)| rest)
        } else {
            after
        };
    }
    plain + rest
}

#[cfg(test)]
mod tests {
    use super::*;

    fn read(lines: &[&str]) -> Report {
        let mut report = Report::default();
        lines.iter().for_each(|line| assert!(!report.add(line.as_bytes()), "{line}"));
        report
    }

    #[test]
    fn metadata_is_announced() {
        let line = |emit: &str| {
            format!(r#"{{"$message_type":"artifact","artifact":"/out/liba-1.{emit}","emit":"{emit}"}}"#).into_bytes()
        };
        assert!(Report::default().add(&line("metadata")));
        assert!(!Report::default().add(&line("link")));
    }

    #[test]
    fn diagnostics_are_those_that_cargo_shows() {
        let line = |message: &str, level: &str| {
            format!(
                r#"{{"message":"{message}","level":"{level}","rendered":"\u001b[1m{level}\u001b[0m: {message}\n"}}"#
            )
        };
        let report = read(&[
            &line("unused variable: `x`", "warning"),
            &line("mismatched types", "error"),
            &line("aborting due to 1 previous error; 1 warning emitted", "error"),
            &line("1 warning emitted", "warning"),
            "a line from a macro",
        ]);
        let texts: Vec<String> = report.diagnostics.iter().map(|diagnostic| plain(&diagnostic.text)).collect();
        assert_eq!(texts, ["warning: unused variable: `x`", "error: mismatched types"]);
        assert_eq!((report.count("error"), report.count("warning")), (1, 1));
        assert_eq!(report.others, ["a line from a macro"]);
        assert_eq!(report.doubt, None);
    }

    #[test]
    fn suggestions_count_if_rustc_is_sure() {
        let can_fix = |how: &str| {
            let span = format!(r#"{{"suggestion_applicability":{how}}}"#);
            let line =
                format!(r#"{{"message":"m","level":"warning","rendered":"m","children":[{{"spans":[{span}]}}]}}"#);
            read(&[&line]).diagnostics[0].can_fix
        };
        assert!(can_fix("\"MachineApplicable\""));
        assert!(!can_fix("\"MaybeIncorrect\"") && !can_fix("null"));
    }

    #[test]
    fn errors_about_what_we_made_are_no_verdict() {
        let error = |message: &str| {
            read(&[&format!(r#"{{"message":"{message}","level":"error","rendered":"error: {message}"}}"#)]).doubt
        };
        for message in ["linking with `cc` failed: exit status: 1", "proc macro panicked", "proc-macro derive panicked"]
        {
            assert_eq!(error(message).as_deref(), Some(message));
        }
        assert_eq!(error("cannot find value `linker` in this scope"), None);
    }

    #[test]
    fn igor_says_who_made_the_code() {
        let report = read(&[
            "igor: app reflex 12 functions 345 us, llvm 2, debug information without variables and types",
            "    _RNv3app4main: a label in inline assembly",
            "    _RNv3app5other: a float of 16 or 128 bits",
        ]);
        let left = ["a label in inline assembly", "a float of 16 or 128 bits"].map(str::to_owned).to_vec();
        assert_eq!(report.code, Some(Code::Ours { count: 12, left }));
        assert_eq!(report.others, Vec::<String>::new());
        let report = read(&["igor: similar llvm because of optimization"]);
        assert_eq!(report.code, Some(Code::Llvm("optimization".into())));
    }

    #[test]
    fn colors_and_links_can_be_left_out() {
        let text = "\u{1b}[1m\u{1b}[38;5;9merror\u{1b}[0m: \u{1b}]8;;https://a.b/c\u{1b}\\E0308\u{1b}]8;;\u{1b}\\ here";
        assert_eq!(plain(text), "error: E0308 here");
        assert_eq!(plain("nothing"), "nothing");
    }
}
