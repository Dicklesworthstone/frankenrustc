//! What rustc demands of a left side, so that a macro takes the same calls when the language grows. After `check_lhs` in
//! `rustc_expand/src/mbe/macro_rules.rs` at 6f5af70d5 (MIT or Apache-2.0).

use super::define::{Part, Reader};
use super::{Often, Takes};
use crate::parse::{Parsed, begins_type};
use crate::token::{Fragment, Kind, Word};

/// Something that a list of parts can start with.
#[derive(Clone, Copy)]
enum First {
    Token(u32),
    Crate,
    Variable(Takes),
}

struct Firsts {
    all: Vec<First>,
    /// Whether there can be nothing at all.
    can_be_empty: bool,
}

pub(super) fn check(reader: &Reader, left: &[Part]) -> Parsed {
    no_empty_repeat(reader, left)?;
    follows(reader, left, &Firsts { all: Vec::new(), can_be_empty: true })
}

/// A repetition that takes nothing would never end.
fn no_empty_repeat(reader: &Reader, parts: &[Part]) -> Parsed {
    for part in parts {
        match part {
            Part::Group { inner, .. } => no_empty_repeat(reader, inner)?,
            Part::Repeat { inner, separator, .. } => {
                let is_nothing = |part: &Part| match part {
                    Part::Declared { takes, .. } => *takes == Takes::Fragment(Fragment::Vis),
                    Part::Token(at) => reader.token(*at).kind.is_doc(),
                    Part::Repeat { often, .. } => *often != Often::Some,
                    _ => false,
                };
                if separator.is_none() && inner.iter().all(is_nothing) {
                    return reader.wrong(0);
                }
                no_empty_repeat(reader, inner)?;
            }
            _ => {}
        }
    }
    Ok(())
}

fn firsts(parts: &[Part]) -> Firsts {
    let mut all = Vec::new();
    for part in parts {
        all.push(match part {
            Part::Token(at) | Part::Group { open: at, .. } => First::Token(*at),
            Part::Declared { takes, .. } => First::Variable(*takes),
            Part::Repeat { inner, separator, often } => {
                let inner = firsts(inner);
                if inner.can_be_empty {
                    all.extend(separator.map(First::Token));
                }
                all.extend(inner.all);
                if inner.can_be_empty || *often != Often::Some {
                    continue;
                }
                return Firsts { all, can_be_empty: false };
            }
            // Left sides have none of the last three.
            Part::Crate(_) | Part::Used(_) | Part::Run(..) | Part::Special { .. } => First::Crate,
        });
        return Firsts { all, can_be_empty: false };
    }
    Firsts { all, can_be_empty: true }
}

/// Checks what stands behind each variable. `after` is what can follow all of the parts.
fn follows(reader: &Reader, parts: &[Part], after: &Firsts) -> Parsed {
    for (at, part) in parts.iter().enumerate() {
        let next = || {
            let mut next = firsts(&parts[at + 1..]);
            if next.can_be_empty {
                next.all.extend_from_slice(&after.all);
                next.can_be_empty = after.can_be_empty;
            }
            next
        };
        match part {
            Part::Group { open, inner } => {
                let close = First::Token(reader.tokens.partner(*open));
                follows(reader, inner, &Firsts { all: vec![close], can_be_empty: false })?;
            }
            Part::Repeat { inner, separator, .. } => {
                let mut next = next();
                next.all.extend(separator.map(First::Token));
                follows(reader, inner, &next)?;
            }
            Part::Declared { name, takes: Takes::Fragment(fragment) }
                if !can_stand_before_all(*fragment)
                    && !next().all.iter().all(|&next| can_follow(reader, next, *fragment)) =>
            {
                return reader.wrong(*name);
            }
            _ => {}
        }
    }
    Ok(())
}

fn can_stand_before_all(fragment: Fragment) -> bool {
    matches!(fragment, Fragment::Item | Fragment::Block | Fragment::Literal | Fragment::Meta)
}

fn can_follow(reader: &Reader, next: First, fragment: Fragment) -> bool {
    let (token, at) = match next {
        First::Token(at) if reader.token(at).is_close() => return true,
        First::Token(at) => (reader.token(at), at),
        // `$crate` is a name.
        First::Crate => return fragment == Fragment::Vis,
        First::Variable(takes) => {
            return match fragment {
                Fragment::PatParam | Fragment::PatInferred | Fragment::Pat => takes == Takes::Fragment(Fragment::Guard),
                Fragment::Path | Fragment::Ty => takes == Takes::Fragment(Fragment::Block),
                Fragment::Vis => {
                    matches!(takes, Takes::Ident | Takes::Fragment(Fragment::Ty | Fragment::Path))
                }
                _ => false,
            };
        }
    };
    // A name that a macro got as `$x` is no keyword here.
    let word = if reader.is_fragment(at) { Word::None } else { token.word() };
    match fragment {
        Fragment::Item | Fragment::Block | Fragment::Literal | Fragment::Meta => true,
        Fragment::Stmt | Fragment::Expr | Fragment::Expr2021 | Fragment::ExprInferred => {
            matches!(token.kind, Kind::FatArrow | Kind::Comma | Kind::Semi)
        }
        Fragment::PatParam | Fragment::PatInferred | Fragment::Pat => {
            matches!(token.kind, Kind::FatArrow | Kind::Comma | Kind::Eq)
                || matches!(word, Word::If | Word::In)
                || token.kind == Kind::Or && fragment != Fragment::Pat
        }
        Fragment::Guard => matches!(token.kind, Kind::FatArrow | Kind::Comma | Kind::OpenBrace),
        Fragment::Path | Fragment::Ty => {
            matches!(
                token.kind,
                Kind::OpenBrace
                    | Kind::OpenBracket
                    | Kind::Comma
                    | Kind::FatArrow
                    | Kind::Colon
                    | Kind::Eq
                    | Kind::Gt
                    | Kind::Shr
                    | Kind::Semi
                    | Kind::Or
            ) || matches!(word, Word::As | Word::Where)
        }
        Fragment::Vis => {
            let is_name = matches!(token.kind, Kind::Ident | Kind::RawIdent) && !reader.is_fragment(at);
            token.kind == Kind::Comma || is_name && word != Word::Priv || begins_type(token, reader.edition(at))
        }
    }
}
