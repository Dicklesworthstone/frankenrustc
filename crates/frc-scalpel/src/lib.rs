//! Scalpel, which reads source text (plan §9): here the tokens of a file, its items without their bodies, and its syntax
//! tree.
//!
//! [`lex::lex`] finds the tokens and links every bracket with its partner. [`item::items`] finds the items and skips each
//! body in one step. [`parse::file`] makes the [`tree`]. [`macros`] makes tokens of tokens. [`names`] finds out which macro a
//! call means, and what the names in the modules of a crate stand for. None of them reports errors to users. A file with a
//! [`token::Fault`] or a [`parse::Stop`] goes to rustc, and so does a crate with a [`names::Fault`]. rustc has the last word,
//! so a fault that it does not share costs time and nothing else.

pub mod config;
pub mod crew;
pub mod expand;
pub mod files;
pub mod format;
pub mod hygiene;
pub mod item;
pub mod lex;
pub mod literal;
pub mod macros;
pub mod names;
pub mod parse;
pub mod piece;
pub mod print;
pub mod text;
pub mod token;
pub mod tree;
