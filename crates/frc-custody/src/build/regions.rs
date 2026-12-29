//! Where temporaries and variables end.
//!
//! Ported from `compiler/rustc_hir_analysis/src/check/region.rs` of Rust commit
//! 6f5af70d544a37fcfaffeca6e18b7dd13ba9deaf (MIT or Apache-2.0). `rustc` records the parent of every scope and walks up from
//! an expression to find out where its temporary ends. Here the answer comes down with the walk through the tree.

use super::tree::{ArmId, BlockId, ExprId, Kind, PatId, PatKind, Statement, StatementId, Tree};

/// Something at whose end variables and temporaries end.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Scope(u32);

const KINDS: u32 = 8;

impl Scope {
    /// What belongs to it never ends.
    pub const FOREVER: Scope = Scope(u32::MAX);
    /// The whole function, with its parameters.
    pub const CALL: Scope = Scope(7);
    pub const ARGUMENTS: Scope = Scope(7 + KINDS);
    const UNKNOWN: Scope = Scope(u32::MAX - 1);

    #[inline]
    pub fn expr(id: ExprId) -> Scope {
        Scope(id.0 * KINDS)
    }

    #[inline]
    pub fn statement(id: StatementId) -> Scope {
        Scope(id.0 * KINDS + 1)
    }

    /// Everything in a block behind the beginning of this `let`.
    #[inline]
    pub fn rest(id: StatementId) -> Scope {
        Scope(id.0 * KINDS + 2)
    }

    #[inline]
    pub fn arm(id: ArmId) -> Scope {
        Scope(id.0 * KINDS + 3)
    }

    #[inline]
    pub fn guard(id: ArmId) -> Scope {
        Scope(id.0 * KINDS + 4)
    }

    /// The condition of an `if` and what happens if it holds.
    #[inline]
    pub fn then(id: ExprId) -> Scope {
        Scope(id.0 * KINDS + 5)
    }

    #[inline]
    pub fn block(id: BlockId) -> Scope {
        Scope(id.0 * KINDS + 6)
    }
}

#[derive(Default)]
pub struct Regions {
    /// Where the temporary of each expression ends. For [`Kind::Let`], where the variables of the pattern end.
    pub exprs: Vec<Scope>,
    /// Where the variables of each `let` end.
    pub lets: Vec<Scope>,
}

#[derive(Clone, Copy)]
struct Context {
    /// Where a temporary ends that nothing extends.
    temporaries: Scope,
    /// Where a temporary ends that is borrowed right here, if this extends its life.
    extended: Option<Scope>,
    /// Where variables end that are declared right here.
    variables: Scope,
}

impl Regions {
    pub fn find(&mut self, tree: &Tree) {
        self.exprs.clear();
        self.exprs.resize(tree.exprs.len(), Scope::UNKNOWN);
        self.lets.clear();
        self.lets.resize(tree.statements.len(), Scope::UNKNOWN);
        let context = Context { temporaries: Scope::ARGUMENTS, extended: None, variables: Scope::ARGUMENTS };
        let mut walk = Walk { tree, found: self };
        if tree.is_function {
            walk.expr(tree.value, context, true, false);
        } else {
            let context = Context { temporaries: Scope::expr(tree.value), extended: Some(Scope::FOREVER), ..context };
            walk.expr(tree.value, context, false, true);
        }
    }
}

struct Walk<'t> {
    tree: &'t Tree,
    found: &'t mut Regions,
}

impl Walk<'_> {
    /// `ends`: temporaries end with the expression. `extends`: `&` in it can make something live longer, if it can outside.
    fn expr(&mut self, id: ExprId, mut context: Context, ends: bool, extends: bool) {
        let tree = self.tree;
        if ends {
            context.temporaries = Scope::expr(id);
        }
        if !extends {
            context.extended = None;
        }
        let known = &mut self.found.exprs[id.index()];
        if *known == Scope::UNKNOWN {
            *known = context.temporaries;
        }
        match tree.expr(id).kind {
            Kind::Constant(..) | Kind::Static(..) | Kind::ThreadLocal(_) | Kind::Variable(_) | Kind::Continue(_) => {}
            Kind::Closure { .. } => {}
            Kind::Borrow(_, on) | Kind::RawBorrow(_, on) => {
                if let Some(scope) = context.extended {
                    self.extend(on, scope);
                }
                self.expr(on, context, false, true);
            }
            Kind::Logical { left, right, .. } => {
                self.expr(left, context, !self.continues(left), false);
                self.expr(right, context, !matches!(tree.expr(right).kind, Kind::Let(..)), false);
            }
            Kind::AssignOperator(_, left, right)
            | Kind::Assign(left, right)
            | Kind::Binary(_, left, right)
            | Kind::AddOffsets(left, right) => {
                self.expr(left, context, false, false);
                self.expr(right, context, false, false);
            }
            Kind::Index(left, right) => {
                self.expr(left, context, false, false);
                self.expr(right, context, false, false);
            }
            Kind::Struct { fields, base, extends, .. } => {
                fields.of(&tree.fields).iter().for_each(|&(_, field)| self.expr(field, context, false, extends));
                if let Some(base) = base {
                    self.expr(base, context, false, false);
                }
            }
            Kind::Tuple(values) | Kind::Array(values) => {
                values.of(&tree.values).iter().for_each(|&value| self.expr(value, context, false, true));
            }
            Kind::Call(callee, arguments) => {
                if let super::tree::Callee::Value(callee) = callee {
                    self.expr(callee, context, false, false);
                }
                arguments.of(&tree.values).iter().for_each(|&value| self.expr(value, context, false, false));
            }
            Kind::CallValue { on, arguments, .. } => {
                self.expr(on, context, false, false);
                arguments.of(&tree.values).iter().for_each(|&value| self.expr(value, context, false, false));
            }
            Kind::Overloaded { arguments, .. } => {
                arguments.of(&tree.values).iter().for_each(|&value| self.expr(value, context, false, false));
            }
            Kind::Write { pointer, value, .. } => {
                self.expr(pointer, context, false, false);
                self.expr(value, context, false, false);
            }
            Kind::Cast(_, on, _) => self.expr(on, context, false, true),
            Kind::Block(block) => self.block(block, context, false, true),
            Kind::If { condition, then, otherwise, ends_early } => {
                let mut inner = Context { variables: Scope::then(then), ..context };
                if ends_early {
                    inner.temporaries = Scope::then(then);
                }
                self.condition(condition, inner);
                self.expr(then, inner, true, true);
                if let Some(otherwise) = otherwise {
                    self.expr(otherwise, context, true, true);
                }
            }
            Kind::Loop(body) => self.block(body, context, true, false),
            Kind::Group(on) => self.expr(on, context, true, false),
            Kind::Match { value, arms, .. } => {
                self.expr(value, context, false, false);
                arms.numbers().for_each(|arm| self.arm(ArmId(arm), context));
            }
            Kind::Let(_, value) => {
                self.found.exprs[id.index()] = context.variables;
                self.expr(value, context, false, false);
            }
            Kind::Repeat { value: on, .. }
            | Kind::Unary(_, on)
            | Kind::Deref(on)
            | Kind::Field(on, _)
            | Kind::Yield(on) => self.expr(on, context, false, false),
            Kind::Break(_, value) | Kind::Return(value) => {
                if let Some(value) = value {
                    self.expr(value, context, false, false);
                }
            }
        }
    }

    /// Whether temporaries of an operand of `&&` or of a condition live on in what follows it.
    fn continues(&self, id: ExprId) -> bool {
        matches!(self.tree.expr(id).kind, Kind::Let(..) | Kind::Logical { .. })
    }

    fn condition(&mut self, id: ExprId, context: Context) {
        self.expr(id, context, !self.continues(id), false);
    }

    fn arm(&mut self, id: ArmId, mut context: Context) {
        let arm = self.tree.arms[id.index()];
        context.temporaries = Scope::arm(id);
        context.variables = Scope::arm(id);
        if let Some(guard) = arm.guard {
            // `rustc` leaves what follows inside of this, so temporaries of the arm end here too.
            context.temporaries = Scope::guard(id);
            context.variables = Scope::guard(id);
            self.condition(guard, context);
        }
        self.expr(arm.body, context, false, true);
    }

    fn block(&mut self, id: BlockId, mut context: Context, ends: bool, extends: bool) {
        let tree = self.tree;
        let block = tree.blocks[id.index()];
        if ends {
            context.temporaries = Scope::block(id);
        }
        if !extends {
            context.extended = None;
        }
        context.variables = Scope::block(id);
        for (number, statement) in
            block.statements.numbers().map(StatementId).zip(block.statements.of(&tree.statements))
        {
            let mut inner = Context { temporaries: Scope::statement(number), extended: None, ..context };
            match *statement {
                Statement::Expr(value) => self.expr(value, inner, false, false),
                Statement::Let { pat, value, otherwise, is_super } => {
                    if let Some(otherwise) = otherwise {
                        self.block(otherwise, context, true, false);
                    }
                    context.variables = Scope::rest(number);
                    let mut variables = context.variables;
                    if is_super {
                        variables = context.extended.unwrap_or(context.temporaries);
                        inner = context;
                    } else {
                        inner.extended = Some(variables);
                    }
                    inner.variables = variables;
                    self.found.lets[number.index()] = variables;
                    if let Some(value) = value {
                        if self.borrows(pat) && !(is_super && context.extended.is_none()) {
                            self.extend(value, variables);
                        }
                        self.expr(value, inner, false, true);
                    }
                }
            }
        }
        if let Some(value) = block.value {
            self.expr(value, context, block.ends_early, true);
        }
    }

    /// Whether a pattern borrows what it matches, except below `&`.
    fn borrows(&self, id: PatId) -> bool {
        let tree = self.tree;
        match tree.pat(id).kind {
            PatKind::Bind { is_written_by_reference, .. } => is_written_by_reference,
            PatKind::Variant(_, fields) | PatKind::Fields(fields) => {
                fields.of(&tree.pat_fields).iter().any(|&(_, field)| self.borrows(field))
            }
            PatKind::Slice { before, middle, after, .. } => {
                let mut ends = before.of(&tree.pat_list).iter().chain(after.of(&tree.pat_list));
                ends.any(|&pat| self.borrows(pat)) || middle.flatten().is_some_and(|pat| self.borrows(pat))
            }
            PatKind::Or(pats) => pats.of(&tree.pat_list).iter().any(|&pat| self.borrows(pat)),
            PatKind::Deref { inner, is_written } => !is_written && self.borrows(inner),
            PatKind::Wild | PatKind::Never | PatKind::Constant(..) | PatKind::Range(..) => false,
        }
    }

    /// What is borrowed here lives longer, and so does everything that it is a part of.
    fn extend(&mut self, mut id: ExprId, scope: Scope) {
        loop {
            self.found.exprs[id.index()] = scope;
            id = match self.tree.expr(id).kind {
                Kind::Borrow(_, on) | Kind::RawBorrow(_, on) | Kind::Deref(on) => on,
                Kind::Field(on, _) | Kind::Index(on, _) => on,
                Kind::Overloaded { arguments, .. } => arguments.of(&self.tree.values)[0],
                _ => return,
            };
        }
    }
}
