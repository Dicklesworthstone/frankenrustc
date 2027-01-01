//! Patterns, and what stands on the left of `=`.
//!
//! After `rustc_ast_lowering/src/pat.rs`, and for `(a, b) = c` after `rustc_ast_lowering/src/expr.rs`, at 6f5af70d5 (MIT or
//! Apache-2.0).

use super::*;
use crate::tree::End;

/// Patterns in a row, and the place of `..` among them.
struct Row {
    parts: Vec<PatId>,
    gap: Option<usize>,
}

/// A place on the left of `=` that gets its value from a variable.
type Places<'a> = Vec<(At<'a>, Variable)>;

impl<'a, O: Library, A: Abroad, L: Loader> Bodies<'a, '_, '_, O, A, L> {
    /// The pattern of a parameter.
    pub(super) fn input(&mut self, at: At<'a>) -> Reads<PatId> {
        if at.kind() == NodeKind::SelfParam {
            // Behind `&`, `mut` belongs to the type.
            let is_mut = at.has(tree::MUT) && !at.has(tree::REF);
            let local = self.declare(at.number()).local;
            let mode = if is_mut { Binding::MoveMut } else { Binding::Move };
            return Ok(self.add_pat(Pat::Bind { local, mode, inner: None }));
        }
        if !at.has(tree::NAMED) {
            return Ok(self.add_pat(Pat::Wild));
        }
        let [pat] = self.parts(at)?;
        self.pat(pat)
    }

    /// Whether a parameter is a variable that gets the value itself.
    pub(super) fn is_plain(&self, at: At<'a>) -> bool {
        let name = |mut at: At<'a>| {
            loop {
                let There::Node(node) = self.there(at).ok()? else { return None };
                let inner = if node.kind() == NodeKind::ParenPat { self.parts(node).ok() } else { None };
                let Some([inner]) = inner else { return Some(node) };
                at = inner;
            }
        };
        at.kind() == NodeKind::SelfParam
            || at.has(tree::NAMED)
                && self.parts(at).ok().and_then(|[pat]| name(pat)).is_some_and(|pat| {
                    let found = self.of.all.meaning(pat.number());
                    pat.kind() == NodeKind::IdentPat
                        && !pat.has(tree::REF | tree::REF_MUT)
                        && found.is_some_and(|found| found.def.kind == DefKind::Local)
                })
    }

    /// The variable that a node declares. If several alternatives do so, the first one counts.
    fn declare(&mut self, node: u32) -> Variable {
        if let Some(&known) = self.locals.get(&node) {
            return known;
        }
        let new = self.new_local();
        self.locals.insert(node, new);
        new
    }

    pub(super) fn pat(&mut self, at: At<'a>) -> Reads<PatId> {
        let there = self.there(at)?;
        self.pat_there(there)
    }

    fn pats(&mut self, all: Vec<There<'a>>) -> Reads<Vec<PatId>> {
        all.into_iter().map(|there| self.pat_there(there)).collect()
    }

    fn pat_there(&mut self, there: There<'a>) -> Reads<PatId> {
        let at = match there {
            There::Node(at) => at,
            There::Value(value) => {
                let value = self.value(value)?;
                return Ok(self.add_pat(Pat::Literal(value, false)));
            }
            _ => return Err("another pattern"),
        };
        let new = match at.kind() {
            NodeKind::ParenPat => {
                let [inner] = self.parts(at)?;
                return self.pat(inner);
            }
            NodeKind::OrPat => {
                // `| a` is one too.
                let all = self.inside(at, 0);
                Pat::Or(self.pats(all)?)
            }
            NodeKind::WildPat => Pat::Wild,
            NodeKind::NeverPat => Pat::Never,
            NodeKind::IdentPat => {
                let inner = self.inside(at, 0).pop();
                self.binding(at, inner)?
            }
            NodeKind::Path | NodeKind::QPath => Pat::Path(self.path(at)?),
            NodeKind::StructPat => {
                let [path] = self.parts(at)?;
                let shape = self.shape(path)?;
                let mut fields = Vec::new();
                for field in self.inside(at, 1) {
                    let There::Node(field) = field else { return Err("another pattern") };
                    let number = self.field_number(shape, field.field())?;
                    let pat = if field.has(tree::SHORT) {
                        let pat = self.binding(field, None)?;
                        self.add_pat(pat)
                    } else {
                        let [pat] = self.parts(field)?;
                        self.pat(pat)?
                    };
                    fields.push((number, pat));
                }
                Pat::Fields { shape, fields, is_open: at.has(tree::REST) }
            }
            NodeKind::TupleStructPat => {
                let [path] = self.parts(at)?;
                let shape = self.shape(path)?;
                let row = self.row(self.inside(at, 1))?;
                self.fields(shape, row)?
            }
            NodeKind::TuplePat => {
                let Row { parts, gap } = self.row(self.inside(at, 0))?;
                Pat::Tuple { parts, gap }
            }
            NodeKind::SlicePat => self.slice(self.inside(at, 0))?,
            NodeKind::RefPat if at.has(tree::PIN) => return Err("another pattern"),
            NodeKind::RefPat => {
                let [inner] = self.parts(at)?;
                Pat::Ref(self.pat(inner)?, at.has(tree::MUT))
            }
            NodeKind::RangePat => {
                let mut parts = self.inside(at, 0).into_iter();
                let mut ends = [None, None];
                for (end, flag) in ends.iter_mut().zip([tree::LOW, tree::HIGH]) {
                    if at.has(flag) {
                        *end = Some(self.end(parts.next().ok_or("a part is missing")?)?);
                    }
                }
                Pat::Range(ends)
            }
            NodeKind::Literal => Pat::Literal(self.literal(at)?, false),
            NodeKind::Neg => Pat::Literal(self.negated(at)?, true),
            _ => return Err("another pattern"),
        };
        Ok(self.add_pat(new))
    }

    /// A name alone. It can be that of a constant.
    fn binding(&mut self, at: At<'a>, inner: Option<There<'a>>) -> Reads<Pat> {
        let found = self.of.all.meaning(at.number()).ok_or("a path without a meaning")?;
        if found.def.kind != DefKind::Local {
            return Ok(Pat::Path(self.path(at)?));
        }
        if at.has(tree::PIN) {
            return Err("another pattern");
        }
        let mode = match (at.has(tree::REF), at.has(tree::REF_MUT), at.has(tree::MUT)) {
            (false, false, false) => Binding::Move,
            (false, false, true) => Binding::MoveMut,
            (_, _, true) => return Err("another pattern"),
            (_, true, _) => Binding::RefMut,
            (true, ..) => Binding::Ref,
        };
        let local = self.declare(found.def.number).local;
        let inner = match inner {
            Some(There::Node(rest)) if rest.kind() == NodeKind::RestPat => Some(self.add_pat(Pat::Wild)),
            Some(inner) => Some(self.pat_there(inner)?),
            None => None,
        };
        Ok(Pat::Bind { local, mode, inner })
    }

    fn negated(&mut self, at: At<'a>) -> Reads<Literal> {
        let [value] = self.parts(at)?;
        match self.there(value)? {
            There::Node(value) if value.kind() == NodeKind::Literal => self.literal(value),
            There::Value(value) => self.value(value),
            _ => Err("another pattern"),
        }
    }

    /// One end of a range.
    fn end(&mut self, there: There<'a>) -> Reads<End> {
        Ok(match there {
            There::Node(at) => match at.kind() {
                NodeKind::Literal => End::Literal(self.literal(at)?, false),
                NodeKind::Neg => End::Literal(self.negated(at)?, true),
                NodeKind::Path | NodeKind::QPath => End::Path(self.path(at)?),
                _ => return Err("another pattern"),
            },
            There::Value(value) => End::Literal(self.value(value)?, false),
            _ => return Err("another pattern"),
        })
    }

    fn row(&mut self, all: Vec<There<'a>>) -> Reads<Row> {
        let mut row = Row { parts: Vec::with_capacity(all.len()), gap: None };
        for there in all {
            if is_rest(&there) {
                if row.gap.replace(row.parts.len()).is_some() {
                    return Err("`..` twice");
                }
                continue;
            }
            if let There::Node(at) = &there
                && at.kind() == NodeKind::IdentPat
                && self.inside(*at, 0).iter().any(is_rest)
            {
                return Err("a name for `..`");
            }
            row.parts.push(self.pat_there(there)?);
        }
        Ok(row)
    }

    /// The fields of a tuple struct by their numbers.
    fn fields(&mut self, shape: Shape, Row { parts, gap }: Row) -> Reads<Pat> {
        let of = self.to.types.def(shape.ty);
        let count = self.world.adt(of).variants[shape.variant as usize].fields.len();
        let skipped = count.checked_sub(parts.len()).ok_or("wrong number of fields")?;
        let at = |n: usize| if gap.is_some_and(|gap| n >= gap) { n + skipped } else { n } as u32;
        let fields = parts.into_iter().enumerate().map(|(n, part)| (at(n), part)).collect();
        Ok(Pat::Fields { shape, fields, is_open: gap.is_some() })
    }

    fn slice(&mut self, mut before: Vec<There<'a>>) -> Reads<Pat> {
        let of_rest = |this: &Self, there: &There<'a>| match there {
            There::Node(at) if at.kind() == NodeKind::IdentPat => this.inside(*at, 0).iter().any(is_rest),
            there => is_rest(there),
        };
        let Some(place) = before.iter().position(|there| of_rest(self, there)) else {
            return Ok(Pat::Slice { before: self.pats(before)?, middle: None, after: Vec::new() });
        };
        let after = before.split_off(place + 1);
        if after.iter().any(|there| of_rest(self, there)) {
            return Err("`..` twice");
        }
        let middle = before.pop().filter(|there| !is_rest(there));
        let middle = Some(middle.map(|middle| self.pat_there(middle)).transpose()?);
        Ok(Pat::Slice { before: self.pats(before)?, middle, after: self.pats(after)? })
    }

    // Assignments.

    pub(super) fn assign(&mut self, to: At<'a>, value: At<'a>) -> Reads<ExprId> {
        if self.is_ordinary(to)? {
            let (to, value) = (self.expr(to)?, self.expr(value)?);
            return Ok(self.add(Expr::Assign(to, value)));
        }
        // `(a, b) = c` is `{ let (x, y) = c; a = x; b = y; }`.
        let value = self.expr(value)?;
        let mut places = Vec::new();
        let to = self.there(to)?;
        let pat = self.destructured(to, &mut places)?;
        let first = Statement::Let { pat, ty: None, value: Some(value), otherwise: None, is_assignment: true };
        let mut statements = vec![first];
        for (place, variable) in places {
            let (place, value) = (self.node(place)?, self.mention(variable));
            statements.push(Statement::Unit(self.add(Expr::Assign(place, value))));
        }
        Ok(self.add_block(Block { statements, value: None }))
    }

    fn is_ordinary(&self, at: At<'a>) -> Reads<bool> {
        let There::Node(node) = self.there(at)? else { return Ok(true) };
        if node.kind() == NodeKind::Paren {
            let [inner] = self.parts(node)?;
            return if self.is_gap(&self.there(inner)?) { Ok(false) } else { self.is_ordinary(inner) };
        }
        Ok(self.as_pattern(node)?.is_none())
    }

    fn is_gap(&self, there: &There<'a>) -> bool {
        matches!(there, There::Node(at)
            if at.kind() == NodeKind::Range && !at.has(tree::LOW | tree::HIGH | tree::CLOSED))
    }

    /// How an expression is read if it can also be a pattern: `a(b)` gives the path `a`, and the others themselves.
    fn as_pattern(&self, at: At<'a>) -> Reads<Option<At<'a>>> {
        // What is still to be found by its type counts too.
        let is_constructor = |at: At<'a>, kind| {
            matches!(at.kind(), NodeKind::Path | NodeKind::QPath)
                && self.of.all.meaning(at.number()).is_some_and(|found| {
                    found.left > 0 || found.def.kind == kind || found.def.kind == DefKind::SelfConstructor
                })
        };
        Ok(match at.kind() {
            NodeKind::Underscore | NodeKind::Array | NodeKind::Tuple | NodeKind::StructLiteral => Some(at),
            NodeKind::Path | NodeKind::QPath => is_constructor(at, DefKind::UnitConstructor).then_some(at),
            NodeKind::Call => {
                let [callee] = self.parts(at)?;
                let There::Node(callee) = self.there(callee)? else { return Ok(None) };
                is_constructor(callee, DefKind::TupleConstructor).then_some(callee)
            }
            _ => None,
        })
    }

    fn destructured(&mut self, there: There<'a>, places: &mut Places<'a>) -> Reads<PatId> {
        let There::Node(mut at) = there else { return Err("an assignment to a value") };
        while at.kind() == NodeKind::Paren {
            let [inner] = self.parts(at)?;
            let inner = self.there(inner)?;
            if self.is_gap(&inner) {
                return Ok(self.add_pat(Pat::Tuple { parts: Vec::new(), gap: Some(0) }));
            }
            let There::Node(inner) = inner else { return Err("an assignment to a value") };
            at = inner;
        }
        let Some(path) = self.as_pattern(at)? else {
            let (pat, variable) = self.new_binding(Binding::Move);
            places.push((at, variable));
            return Ok(pat);
        };
        let new = match at.kind() {
            NodeKind::Underscore => Pat::Wild,
            NodeKind::Array => {
                let Row { mut parts, gap } = self.assigned(self.inside(at, 0), places)?;
                let after = gap.map_or_else(Vec::new, |gap| parts.split_off(gap));
                Pat::Slice { before: parts, middle: gap.map(|_| None), after }
            }
            NodeKind::Tuple => {
                let Row { parts, gap } = self.assigned(self.inside(at, 0), places)?;
                Pat::Tuple { parts, gap }
            }
            NodeKind::Call => {
                let shape = self.shape(path)?;
                let row = self.assigned(self.inside(at, 1), places)?;
                self.fields(shape, row)?
            }
            NodeKind::StructLiteral => {
                if at.has(tree::BASE) {
                    return Err("an assignment with `..base`");
                }
                let [path] = self.parts(at)?;
                let shape = self.shape(path)?;
                let mut fields = Vec::new();
                for field in self.inside(at, 1) {
                    let There::Node(field) = field else { return Err("another pattern") };
                    let number = self.field_number(shape, field.field())?;
                    let pat = if field.has(tree::SHORT) {
                        let (pat, variable) = self.new_binding(Binding::Move);
                        places.push((field, variable));
                        pat
                    } else {
                        let [value] = self.parts(field)?;
                        let value = self.there(value)?;
                        self.destructured(value, places)?
                    };
                    fields.push((number, pat));
                }
                Pat::Fields { shape, fields, is_open: at.has(tree::REST) }
            }
            _ => Pat::Path(self.path(path)?),
        };
        Ok(self.add_pat(new))
    }

    fn assigned(&mut self, all: Vec<There<'a>>, places: &mut Places<'a>) -> Reads<Row> {
        let mut row = Row { parts: Vec::with_capacity(all.len()), gap: None };
        for there in all {
            if !self.is_gap(&there) {
                row.parts.push(self.destructured(there, places)?);
            } else if row.gap.replace(row.parts.len()).is_some() {
                return Err("`..` twice");
            }
        }
        Ok(row)
    }
}

fn is_rest(there: &There<'_>) -> bool {
    matches!(there, There::Node(at) if at.kind() == NodeKind::RestPat)
}
