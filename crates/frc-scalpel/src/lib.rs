//! Scalpel, which reads source text (plan §9): here the tokens of a file, its items without their bodies, and its syntax
//! tree.
//!
//! [`lex::lex`] finds the tokens and links every bracket with its partner. [`item::items`] finds the items and skips each
//! body in one step. [`parse::file`] makes the [`tree`]. [`macros`] makes tokens of tokens. None of them reports errors to
//! users. A file with a [`token::Fault`] or a [`parse::Stop`] goes to rustc, which has the last word on it, so a fault that
//! rustc does not share costs time and nothing else.

pub mod hygiene;
pub mod item;
pub mod lex;
pub mod macros;
pub mod parse;
pub mod text;
pub mod token;
pub mod tree;
