//! Scalpel, which reads source text (plan §9): here the tokens of a file, and its items without their bodies.
//!
//! [`lex::lex`] finds the tokens and links every bracket with its partner. [`item::items`] finds the items and skips each
//! body in one step. Neither reports errors to users. A file with a [`token::Fault`] goes to rustc, which has the last word
//! on it, so a fault that rustc does not share costs time and nothing else.

pub mod item;
pub mod lex;
pub mod text;
pub mod token;
