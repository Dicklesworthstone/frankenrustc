//! Uses the macro of `answers.rs`. The exit code is 42.

fn main() {
    std::process::exit(answers::answer!());
}
