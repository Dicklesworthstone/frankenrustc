//! A whole program: it is linked with the standard library, allocates, and has another name than its file.
#![crate_name = "renamed"]

fn main() {
    let words: Vec<String> = std::env::args().map(|word| word + "!").collect();
    println!("{}", words.join(" "));
}
