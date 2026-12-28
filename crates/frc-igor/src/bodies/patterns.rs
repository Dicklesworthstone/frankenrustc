//! What rustc's own analysis says about the patterns of a body, in the words of Custody.
//!
//! `check_match` only tells whether there was an error, and writes everything else for people. So this goes through THIR
//! once more, as `compiler/rustc_mir_build/src/thir/pattern/check_match.rs` of Rust commit
//! 6f5af70d544a37fcfaffeca6e18b7dd13ba9deaf (MIT or Apache-2.0) does, and gives the same questions to the same
//! `analyze_match`. That does not tell about ranges, conflicts between borrows and names of variants. For those, a test
//! compares what Custody finds with the messages of rustc.

use frc_custody::build::tree::{PatId, Tree};
use frc_custody::patterns::Finding;
use rustc_arena::{DroplessArena, TypedArena};
use rustc_hir::def_id::LocalDefId;
use rustc_hir::{HirId, MatchSource};
use rustc_middle::thir::visit::{self, Visitor};
use rustc_middle::thir::{self, Arm, Expr, ExprId, ExprKind, LogicalOp, PatKind, Stmt, StmtKind, Thir};
use rustc_middle::ty::{self, Ty, TyCtxt};
use rustc_pattern_analysis::rustc::{DeconstructedPat, MatchArm, RustcPatCtxt, Usefulness, analyze_match};
use rustc_span::Span;

use super::convert::Origins;

/// What [`theirs`] can say something about.
pub fn is_comparable(finding: &Finding) -> bool {
    use Finding::*;
    matches!(finding, LeftOver(_) | MayFail(_) | NotNever(_) | TooLong | NotReached(_) | AlwaysFits(_))
}

/// The findings of rustc, in order, and each once.
pub fn theirs<'tcx>(
    tcx: TyCtxt<'tcx>,
    def: LocalDefId,
    (thir, value): (&Thir<'tcx>, ExprId),
    origins: &Origins<'tcx>,
) -> Vec<Finding> {
    let (arena, dropless) = (TypedArena::default(), DroplessArena::default());
    let at = tcx.local_def_id_to_hir_id(def);
    let (arena, dropless) = (&arena, &dropless);
    let mut analysis = Analysis { tcx, def, thir, origins, arena, dropless, at, findings: Vec::new() };
    analysis.visit_expr(&thir[value]);
    for pat in thir.params.iter().filter_map(|parameter| parameter.pat.as_deref()) {
        analysis.plain(pat, None);
    }
    analysis.findings.sort_unstable();
    analysis.findings.dedup();
    analysis.findings
}

struct Analysis<'p, 'tcx> {
    tcx: TyCtxt<'tcx>,
    def: LocalDefId,
    thir: &'p Thir<'tcx>,
    origins: &'p Origins<'tcx>,
    arena: &'p TypedArena<DeconstructedPat<'p, 'tcx>>,
    dropless: &'p DroplessArena,
    /// Where lints can be allowed.
    at: HirId,
    findings: Vec<Finding>,
}

/// Whether every value fits. Nothing if that is not known because of an error.
type Fits = Option<bool>;

impl<'p, 'tcx> Analysis<'p, 'tcx> {
    fn within(&mut self, at: HirId, act: impl FnOnce(&mut Self)) {
        let outer = std::mem::replace(&mut self.at, at);
        act(self);
        self.at = outer;
    }

    fn pat(&self, pat: &thir::Pat<'tcx>) -> PatId {
        self.origins.pats[&std::ptr::from_ref(pat)]
    }

    fn context(&self, value: Option<&'p Expr<'tcx>>, refutable: bool, span: Span) -> RustcPatCtxt<'p, 'tcx> {
        RustcPatCtxt {
            tcx: self.tcx,
            typeck_results: self.tcx.typeck(self.def),
            typing_env: ty::TypingEnv::post_typeck_through_borrowck_for_mir_build(self.tcx, self.def),
            module: self.tcx.parent_module(self.at),
            dropless_arena: self.dropless,
            match_lint_level: self.at,
            whole_match_span: None,
            scrut_span: span,
            refutable,
            known_valid_scrutinee: value.is_none_or(|value| self.is_valid(value)),
            internal_state: Default::default(),
        }
    }

    /// `is_known_valid_scrutinee`.
    fn is_valid(&self, value: &'p Expr<'tcx>) -> bool {
        match value.kind {
            ExprKind::Deref { .. } => false,
            ExprKind::Field { lhs, .. } => !self.thir[lhs].ty.is_union() && self.is_valid(&self.thir[lhs]),
            ExprKind::Index { lhs, .. } => self.is_valid(&self.thir[lhs]),
            ExprKind::Scope { value, .. } => self.is_valid(&self.thir[value]),
            ExprKind::NeverToAny { source }
            | ExprKind::Cast { source }
            | ExprKind::ValueExpr { source }
            | ExprKind::PointerCoercion { source, .. }
            | ExprKind::PlaceTypeAscription { source, .. }
            | ExprKind::ValueTypeAscription { source, .. } => self.is_valid(&self.thir[source]),
            _ => true,
        }
    }

    /// Asks rustc about some arms, each with whether it has a guard. Arms that nothing reaches count only if `tells_arms`.
    fn arms(
        &mut self,
        context: &RustcPatCtxt<'p, 'tcx>,
        arms: impl Iterator<Item = (&'p thir::Pat<'tcx>, bool)>,
        ty: Ty<'tcx>,
        tells_arms: bool,
    ) -> Fits {
        let mut all = Vec::new();
        for (pat, has_guard) in arms {
            let mut wrong = Vec::new();
            pat.walk_always(|inner| {
                if matches!(inner.kind, PatKind::Never) && !context.is_uninhabited(inner.ty) {
                    wrong.push(Finding::NotNever(self.pat(inner)));
                }
            });
            if !wrong.is_empty() {
                self.findings.extend(wrong);
                return None;
            }
            all.push(MatchArm { pat: self.arena.alloc(context.lower_pat(pat)), arm_data: self.at, has_guard });
        }
        let Ok(report) = analyze_match(context, &all, ty) else {
            self.findings.push(Finding::TooLong);
            return None;
        };
        let mut unused = Vec::new();
        for (arm, usefulness) in &report.arm_usefulness {
            match usefulness {
                Usefulness::Useful(inside) => unused.extend(inside.iter().map(|(inner, _)| *inner)),
                Usefulness::Redundant(_) if tells_arms => unused.push(arm.pat),
                Usefulness::Redundant(_) => {}
            }
        }
        let unused: Vec<_> = unused.into_iter().map(|pat| Finding::NotReached(self.pat(pat.data()))).collect();
        self.findings.extend(unused);
        Some(report.non_exhaustiveness_witnesses.is_empty())
    }

    fn one(&mut self, pat: &'p thir::Pat<'tcx>, value: Option<&'p Expr<'tcx>>, is_condition: bool) -> Fits {
        let context = self.context(value, is_condition, pat.span);
        self.arms(&context, [(pat, false)].into_iter(), pat.ty, is_condition)
    }

    /// `check_binding_is_irrefutable`.
    fn plain(&mut self, pat: &'p thir::Pat<'tcx>, value: Option<&'p Expr<'tcx>>) {
        if self.one(pat, value, false) == Some(false) {
            self.findings.push(Finding::MayFail(self.pat(pat)));
        }
    }

    fn condition(&mut self, pat: &'p thir::Pat<'tcx>, value: Option<&'p Expr<'tcx>>) {
        if self.one(pat, value, true) == Some(true) {
            self.findings.push(Finding::AlwaysFits(self.pat(pat)));
        }
    }

    /// `visit_land`: a `let` between `&&` may always hold.
    fn chain(&mut self, expr: &'p Expr<'tcx>) {
        match expr.kind {
            ExprKind::Scope { value, hir_id, .. } => self.within(hir_id, |this| this.chain(&this.thir[value])),
            ExprKind::LogicalOp { op: LogicalOp::And, lhs, rhs } => {
                self.chain(&self.thir[lhs]);
                self.chain(&self.thir[rhs]);
            }
            ExprKind::Let { ref pat, expr } => {
                self.visit_expr(&self.thir[expr]);
                self.one(pat, Some(&self.thir[expr]), true);
            }
            _ => self.visit_expr(expr),
        }
    }
}

impl<'p, 'tcx> Visitor<'p, 'tcx> for Analysis<'p, 'tcx> {
    fn thir(&self) -> &'p Thir<'tcx> {
        self.thir
    }

    fn visit_arm(&mut self, arm: &'p Arm<'tcx>) {
        self.within(arm.hir_id, |this| visit::walk_arm(this, arm));
    }

    fn visit_expr(&mut self, expr: &'p Expr<'tcx>) {
        match expr.kind {
            ExprKind::Scope { value, hir_id, .. } => {
                return self.within(hir_id, |this| this.visit_expr(&this.thir[value]));
            }
            ExprKind::Match { scrutinee, ref arms, match_source } => {
                let value = &self.thir[scrutinee];
                // With the same place, so that rustc prints an error about too many steps only once.
                let whole_match_span = Some(expr.span);
                let context = RustcPatCtxt { whole_match_span, ..self.context(Some(value), true, value.span) };
                let tells_arms = match match_source {
                    MatchSource::ForLoopDesugar => arms.len() != 1,
                    MatchSource::AwaitDesugar | MatchSource::TryDesugar(_) => false,
                    MatchSource::Normal | MatchSource::Postfix | MatchSource::FormatArgs => true,
                };
                let thir = self.thir;
                let all = arms.iter().map(|&arm| (&*thir.arms[arm].pattern, thir.arms[arm].guard.is_some()));
                if self.arms(&context, all, value.ty, tells_arms) == Some(false) {
                    let place = std::ptr::from_ref(expr);
                    let id = thir.exprs.iter_enumerated().find(|(_, one)| std::ptr::eq(*one, place));
                    let (id, _) = id.expect("it is one of them");
                    self.findings.push(Finding::LeftOver(self.origins.matches[&id].0));
                }
            }
            ExprKind::Let { ref pat, expr } => self.condition(pat, Some(&self.thir[expr])),
            // Outside of a condition there is no `let` in it.
            ExprKind::LogicalOp { op: LogicalOp::And, .. } => return self.chain(expr),
            _ => {}
        }
        visit::walk_expr(self, expr);
    }

    fn visit_stmt(&mut self, stmt: &'p Stmt<'tcx>) {
        if let StmtKind::Let { ref pattern, initializer, else_block, hir_id, .. } = stmt.kind {
            self.within(hir_id, |this| {
                let value = initializer.map(|value| &this.thir[value]);
                if else_block.is_some() {
                    this.condition(pattern, value)
                } else {
                    this.plain(pattern, value)
                }
                visit::walk_stmt(this, stmt);
            });
        } else {
            visit::walk_stmt(self, stmt);
        }
    }
}

/// What a finding is called in rustc: its lint, or the code of the error if it has one.
fn name(finding: Finding) -> &'static str {
    match finding {
        Finding::LeftOver(_) => "E0004",
        Finding::MayFail(_) => "E0005",
        Finding::NotNever(_) => "mismatched never pattern",
        Finding::Conflict(_) => "borrow conflict",
        Finding::TooLong => "pattern complexity limit",
        Finding::LikeVariant(_) => "bindings_with_variant_name",
        Finding::NotReached(_) => "unreachable_patterns",
        Finding::AlwaysFits(_) => "irrefutable_let_patterns",
        Finding::SharesEnd(_) => "overlapping_range_endpoints",
        Finding::LeavesGap(_) => "non_contiguous_range_endpoints",
    }
}

/// The name of a finding and its place, as rustc's message has them.
pub fn describe(tcx: TyCtxt<'_>, finding: Finding, origins: &Origins<'_>, tree: &Tree) -> String {
    let mut name = name(finding);
    let span = match finding {
        Finding::LeftOver(id) => origins.matches.values().find(|(own, ..)| *own == id).map(|&(_, code, span)| {
            name = code;
            span
        }),
        Finding::AlwaysFits(pat) => origins.lets.get(&pat).copied(),
        Finding::MayFail(pat)
        | Finding::NotNever(pat)
        | Finding::Conflict(pat)
        | Finding::LikeVariant(pat)
        | Finding::NotReached(pat)
        | Finding::SharesEnd(pat)
        | Finding::LeavesGap(pat) => {
            debug_assert_eq!(origins.places.len(), tree.pats.len());
            Some(origins.places[pat.index()])
        }
        Finding::TooLong => None,
    };
    let place = span.map_or(String::new(), |span| {
        let at = tcx.sess.source_map().lookup_char_pos(span.lo());
        format!("{}:{}:{}", at.file.name.prefer_local_unconditionally(), at.line, at.col.0 + 1)
    });
    format!("{name}\t{place}")
}
