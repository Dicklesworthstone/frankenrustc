//! Puts the bodies that Cortex reads off Scalpel's tree in the place of those from rustc's HIR, if both are the same
//! (`CTX.04`). What is then checked and compared comes from the files of the crate alone.

use frc_base::{Interner, Term, Terms};
use frc_cortex::facts::World;
use frc_cortex::read::bodies::Found;
use frc_cortex::tree::{End, Expr, Literal, Pat, Path, Shape, Statement, Tree};
use frc_cortex::types::{Kind, Types};
use rustc_hir::HirId;
use rustc_hir::def_id::LocalDefId;

use crate::facts::Items;
use crate::read;
use crate::resolve::Kept;
use crate::tree::Converted;

/// So many bodies were read off the tree, and what that took in nanoseconds.
pub struct Own {
    pub count: usize,
    pub time: u64,
}

pub fn replace(
    world: &World<Items<'_, '_>>,
    terms: &Terms,
    kept: &Kept,
    bodies: &mut [(LocalDefId, Converted)],
    is_spoiled: bool,
    leave_out: &mut impl FnMut(String, String),
) -> Own {
    let items = &world.loader;
    let tcx = items.tcx;
    let types = Types::new(Interner::new(terms));
    let (mut read, time) = read::bodies(world, terms, kept);
    let mut count = 0;
    for (def, converted) in bodies {
        let mut found = match read.remove(def).unwrap_or(Err("it is not in the tree")) {
            Ok(found) => found,
            Err(why) => {
                leave_out(format!("read from rustc: {why}"), tcx.def_path_str(*def));
                continue;
            }
        };
        if is_spoiled {
            spoil(&mut found.tree);
        }
        match difference(&types, &found, converted) {
            None => {
                count += 1;
                converted.body.tree = found.tree;
            }
            Some(Difference { place, what, terms }) => {
                let place = tcx.sess.source_map().span_to_diagnostic_string(tcx.hir_span(place));
                let terms = terms.map(|terms| terms.map(|term| items.show(&types, term)));
                let what = terms.map_or(what, |[ours, theirs]| format!("{ours} and not {theirs}"));
                let what: String = what.chars().take(400).collect();
                leave_out("another body".into(), format!("{}: {what} at {place}", tcx.def_path_str(*def)));
            }
        }
    }
    Own { count, time }
}

/// The control that has to be noticed: the first borrow is of the other kind.
fn spoil(tree: &mut Tree) {
    let borrows = tree.exprs.iter_mut().filter_map(|expr| match expr {
        Expr::Borrow(_, is_mut) => Some(is_mut),
        _ => None,
    });
    borrows.take(1).for_each(|is_mut| *is_mut = !*is_mut);
}

struct Difference {
    place: HirId,
    what: String,
    /// The two types, if only these differ.
    terms: Option<[Term; 2]>,
}

/// The first difference between two bodies. Their types may differ in the numbers of holes, and ours may say `T::Item` where
/// rustc has put what that is. The checker does this for ours, and its results are compared later.
fn difference(types: &Types<'_>, ours: &Found, converted: &Converted) -> Option<Difference> {
    let Converted { body, exprs, pats } = converted;
    let (mut left, mut right) = (ours.tree.clone(), body.tree.clone());
    let take = |tree: &mut Tree| {
        let same = types.common.erased;
        terms(tree).into_iter().map(|term| std::mem::replace(term, same)).collect::<Vec<_>>()
    };
    let (our_terms, their_terms) = (take(&mut left), take(&mut right));
    let differ = |place, what| Some(Difference { place, what, terms: None });
    if let Some((n, what)) = first(&left.exprs, &right.exprs) {
        return differ(exprs[n.min(exprs.len() - 1)], format!("expression {n}: {what}"));
    }
    let whole = exprs[body.value.index()];
    if let Some((n, what)) = first(&left.pats, &right.pats) {
        return differ(*pats.get(n).unwrap_or(&whole), format!("pattern {n}: {what}"));
    }
    if let Some((n, what)) = first(&left.blocks, &right.blocks) {
        return differ(whole, format!("block {n}: {what}"));
    }
    let params: Vec<_> = body.params.iter().map(|&(pat, _)| pat).collect();
    if (left.locals, left.targets, ours.value, &ours.params) != (right.locals, right.targets, body.value, &params) {
        return differ(whole, "other numbers".into());
    }
    // Now each has the same place in both.
    let pairs = our_terms.into_iter().zip(their_terms);
    let other = pairs.map(<[Term; 2]>::from).find(|&[ours, theirs]| !alike(types, ours, theirs))?;
    Some(Difference { place: whole, what: String::new(), terms: Some(other) })
}

fn first<T: PartialEq + std::fmt::Debug>(ours: &[T], theirs: &[T]) -> Option<(usize, String)> {
    let n = (0..ours.len().max(theirs.len())).find(|&n| ours.get(n) != theirs.get(n))?;
    Some((n, format!("{:?} and not {:?}", ours.get(n), theirs.get(n))))
}

fn alike(types: &Types<'_>, ours: Term, theirs: Term) -> bool {
    if ours == theirs {
        return true;
    }
    let (ours, theirs) = (types.view(ours), types.view(theirs));
    match (Kind::of(&ours), Kind::of(&theirs)) {
        (Kind::Hole, Kind::Hole) | (Kind::Alias, _) => true,
        (one, other) => {
            let args = || ours.args().zip(theirs.args()).all(|(ours, theirs)| alike(types, ours, theirs));
            one == other && ours.data() == theirs.data() && ours.len() == theirs.len() && args()
        }
    }
}

/// All types and constants in a body.
fn terms(tree: &mut Tree) -> Vec<&mut Term> {
    let mut all = Vec::new();
    for expr in &mut tree.exprs {
        match expr {
            Expr::Literal(literal) => of_literal(literal, &mut all),
            Expr::Path(path) => of_path(path, &mut all),
            Expr::Method { args, .. } => all.extend(args),
            Expr::Repeat(_, one)
            | Expr::Cast(_, one)
            | Expr::Let(_, _, Some(one))
            | Expr::Struct { shape: Shape { ty: one, .. }, .. }
            | Expr::OffsetOf(one, _) => all.push(one),
            Expr::Closure(closure) => {
                all.extend(closure.params.iter_mut().map(|(_, ty)| ty));
                all.push(&mut closure.output);
            }
            _ => {}
        }
    }
    for pat in &mut tree.pats {
        match pat {
            Pat::Fields { shape, .. } => all.push(&mut shape.ty),
            Pat::Path(path) => of_path(path, &mut all),
            Pat::Literal(literal, _) => of_literal(literal, &mut all),
            Pat::Range(ends) => {
                for end in ends.iter_mut().flatten() {
                    match end {
                        End::Literal(literal, _) => of_literal(literal, &mut all),
                        End::Path(path) => of_path(path, &mut all),
                    }
                }
            }
            _ => {}
        }
    }
    for statement in tree.blocks.iter_mut().flat_map(|block| &mut block.statements) {
        if let Statement::Let { ty: Some(ty), .. } = statement {
            all.push(ty);
        }
    }
    all
}

fn of_literal<'a>(literal: &'a mut Literal, all: &mut Vec<&'a mut Term>) {
    if let Literal::Bytes(one) | Literal::Int(Some(one)) | Literal::Float(Some(one)) = literal {
        all.push(one);
    }
}

fn of_path<'a>(path: &'a mut Path, all: &mut Vec<&'a mut Term>) {
    match path {
        Path::Function(named) | Path::Value(named) => all.extend(&mut named.args),
        Path::Param(one) | Path::Unit(one) => all.push(one),
        Path::Member { of, args, .. } => {
            all.push(of);
            all.extend(args);
        }
        Path::Local(_) | Path::Static(_) => {}
    }
}
