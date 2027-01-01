//! What we make of a build against what Cargo makes of it, for a workspace with everything that changes command lines, and
//! for real ones.

mod calls;
mod commands;
mod kept;
#[cfg(unix)]
mod listing;
mod place;
mod real;
