//! The types of patterns, with the references that patterns look through.
//!
//! This follows `rustc_hir_typeck/src/pat.rs` at 6f5af70d5 (MIT or Apache-2.0).

use frc_base::Term;

use crate::check::{Checker, Expected};
use crate::facts::Loader;
use crate::infer::{Checks, Stop};
use crate::tree::{Binding, Body, End, Literal, Pat, PatId, Path};
use crate::types::Kind;

/// How names are bound that do not say it: by value, or by reference if the pattern looked through one.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Mode {
    Move,
    Ref { mutable: bool },
}

impl<'w, L: Loader> Checker<'w, '_, L> {
    /// Checks a whole pattern against the type of what it takes apart.
    pub(crate) fn parameter(&mut self, body: &'w Body, id: PatId, ty: Term) -> Checks<()> {
        self.pat(body, id, ty, Mode::Move)
    }

    /// Whether a name in the pattern is bound with `ref`.
    pub(crate) fn binds_by_ref(&self, body: &Body, id: PatId) -> bool {
        let any = |all: &[PatId]| all.iter().any(|&id| self.binds_by_ref(body, id));
        match &body.tree.pats[id.index()] {
            Pat::Bind { mode: Binding::Ref | Binding::RefMut, .. } => true,
            Pat::Bind { inner: Some(inner), .. } | Pat::Ref(inner, _) => self.binds_by_ref(body, *inner),
            Pat::Fields(_, all) => all.iter().any(|&(_, id)| self.binds_by_ref(body, id)),
            Pat::Tuple { parts, .. } | Pat::Or(parts) => any(parts),
            Pat::Slice { before, middle, after } => {
                any(before) || middle.flatten().is_some_and(|id| self.binds_by_ref(body, id)) || any(after)
            }
            _ => false,
        }
    }

    fn pat(&mut self, body: &'w Body, id: PatId, expected: Term, mode: Mode) -> Checks<()> {
        let pat = &body.tree.pats[id.index()];
        let looks_through = match pat {
            Pat::Fields(..) | Pat::Tuple { .. } | Pat::Range(_) | Pat::Slice { .. } | Pat::Never => true,
            Pat::Path(path) => matches!(path, Path::Unit(_)),
            Pat::Literal(literal) => !matches!(literal, Literal::Str | Literal::Bytes(_) | Literal::CStr),
            Pat::Wild | Pat::Bind { .. } | Pat::Ref(..) | Pat::Or(_) => false,
        };
        let (mut expected, mut mode) = (expected, mode);
        if looks_through {
            expected = self.infer.known(expected)?;
            while self.infer.types.kind(expected) == Kind::Ref {
                let mutable = self.infer.types.data(expected) == 1 && mode != Mode::Ref { mutable: false };
                mode = Mode::Ref { mutable };
                expected = self.infer.known(self.infer.types.arg(expected, 0))?;
            }
        }
        let ty = self.pat_of(body, pat, expected, mode)?;
        self.out.pats[id.index()] = Some(ty);
        Ok(())
    }

    fn pat_of(&mut self, body: &'w Body, pat: &'w Pat, expected: Term, mode: Mode) -> Checks<Term> {
        match pat {
            Pat::Wild | Pat::Never => Ok(expected),
            Pat::Bind { local, mode: written, inner } => {
                let by_ref = match (written, mode) {
                    (Binding::Ref, _) | (Binding::Move, Mode::Ref { mutable: false }) => Some(false),
                    (Binding::RefMut, _) | (Binding::Move, Mode::Ref { mutable: true }) => Some(true),
                    (Binding::MoveMut, _) | (Binding::Move, Mode::Move) => None,
                };
                let ty = by_ref.map_or(expected, |mutable| self.infer.types.reference(expected, mutable));
                match self.locals[local.index()] {
                    Some(known) => self.infer.unify(known, ty)?,
                    None => self.locals[local.index()] = Some(ty),
                }
                if let Some(inner) = *inner {
                    self.pat(body, inner, expected, mode)?;
                }
                Ok(ty)
            }
            Pat::Fields(shape, fields) => {
                let (ty, types) = self.shape(*shape, |this, ty| this.infer.unify(expected, ty))?;
                for &(n, field) in fields {
                    self.pat(body, field, types[n as usize], mode)?;
                }
                Ok(ty)
            }
            Pat::Path(path) => {
                let (ty, _) = self.path(body, path)?;
                self.infer.unify(expected, ty)?;
                Ok(ty)
            }
            Pat::Tuple { parts, gap } => {
                let expected = if gap.is_some() { self.infer.demand(expected)? } else { self.infer.shallow(expected) };
                let ty = if self.infer.types.kind(expected) == Kind::Tuple {
                    expected
                } else {
                    let types: Vec<_> = parts.iter().map(|_| self.infer.variable()).collect();
                    let ty = self.infer.types.tuple(&types);
                    self.infer.unify(expected, ty)?;
                    ty
                };
                let types = self.infer.types.args(ty);
                let skipped = match types.len().checked_sub(parts.len()) {
                    Some(0) => 0,
                    Some(more) if gap.is_some() => more,
                    _ => return Err(Stop::Mismatch("a tuple of another length")),
                };
                for (n, &part) in parts.iter().enumerate() {
                    let at = if gap.is_some_and(|gap| n >= gap) { n + skipped } else { n };
                    self.pat(body, part, types[at], mode)?;
                }
                Ok(ty)
            }
            Pat::Ref(inner, mutable) => {
                let expected = self.infer.known(expected)?;
                let types = &self.infer.types;
                let ty = if types.kind(expected) == Kind::Ref && types.data(expected) == u32::from(*mutable) {
                    expected
                } else {
                    let to = self.infer.variable();
                    let ty = self.infer.types.reference(to, *mutable);
                    self.infer.unify(expected, ty)?;
                    ty
                };
                self.pat(body, *inner, self.infer.types.arg(ty, 0), Mode::Move)?;
                Ok(ty)
            }
            Pat::Literal(literal) => {
                let mut ty = self.literal(*literal, Expected::Nothing)?;
                if let Literal::Bytes(_) = literal {
                    let expected = self.infer.demand(expected)?;
                    if self.infer.types.kind(expected) == Kind::Ref {
                        let to = self.infer.known(self.infer.types.arg(expected, 0))?;
                        if self.infer.types.kind(to) == Kind::Slice {
                            let bytes = self.infer.types.slice(self.infer.types.common.u8);
                            ty = self.infer.types.reference(bytes, false);
                        }
                    }
                }
                self.infer.unify(expected, ty)?;
                Ok(ty)
            }
            Pat::Range(ends) => {
                for end in ends.iter().flatten() {
                    let ty = match *end {
                        End::Literal(literal) => self.literal(literal, Expected::Nothing)?,
                        End::Path(ref path) => self.path(body, path)?.0,
                    };
                    self.infer.unify(expected, ty)?;
                }
                self.infer.demand(expected)
            }
            Pat::Slice { before, middle, after } => {
                let known = self.infer.known(expected)?;
                if self.infer.types.kind(known) == Kind::Var && middle.is_none() {
                    // `let [a, b] = all.try_into()?;` can only be about an array.
                    let element = self.infer.variable();
                    let count = self.infer.types.length(before.len());
                    let array = self.infer.types.make(Kind::Array, 0, &[element, count]);
                    self.infer.unify(known, array)?;
                }
                let ty = self.infer.demand(expected)?;
                let element = match self.infer.types.kind(ty) {
                    Kind::Slice | Kind::Array => self.infer.types.arg(ty, 0),
                    _ => return Err(Stop::Mismatch("not a slice")),
                };
                for &part in before {
                    self.pat(body, part, element, mode)?;
                }
                let mut rest = ty;
                if self.infer.types.kind(ty) == Kind::Array {
                    let count = self.infer.shallow(self.infer.types.arg(ty, 1));
                    let named = before.len() + after.len();
                    if middle.is_none() {
                        let named = self.infer.types.length(named);
                        self.infer.unify(count, named)?;
                    } else if let Some(Some(_)) = middle {
                        let known = self.infer.types.known_length(count);
                        let left = known.ok_or(Stop::Unsupported("the rest of an array of unknown length"))?;
                        let left = left.checked_sub(named).ok_or(Stop::Mismatch("more elements than the array has"))?;
                        let left = self.infer.types.length(left);
                        rest = self.infer.types.make(Kind::Array, 0, &[element, left]);
                    }
                }
                if let Some(Some(middle)) = *middle {
                    self.pat(body, middle, rest, mode)?;
                }
                for &part in after {
                    self.pat(body, part, element, mode)?;
                }
                Ok(ty)
            }
            Pat::Or(all) => {
                for &one in all {
                    self.pat(body, one, expected, mode)?;
                }
                Ok(expected)
            }
        }
    }
}
