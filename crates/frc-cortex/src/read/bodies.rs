//! Reads the bodies of functions and constants off Scalpel's tree, for [`crate::check`] (plan §11.10).
//!
//! `for`, `?`, `.await` and some others become here what they stand for. That is as in `rustc_ast_lowering/src/expr.rs`,
//! `rustc_ast_lowering/src/block.rs` and `rustc_ast_lowering/src/item.rs` at 6f5af70d5 (MIT or Apache-2.0), also in their
//! order. What is not handled yet says why, and the body goes to rustc.

mod formats;
mod patterns;

use std::collections::HashMap;

use frc_base::{Flags, Interner, Term, Terms};
use frc_scalpel::expand::{At, Expanded, Item, There};
use frc_scalpel::lex::Edition;
use frc_scalpel::literal::{self, Meaning};
use frc_scalpel::names::{self, DefKind, Resolved};
use frc_scalpel::piece::{Hint, Value};
use frc_scalpel::token::Kind as Sign;
use frc_scalpel::tree::{self, NodeKind};

use super::{Declared, Outside, Reader, Reads, find, others};
use crate::collect::{Abroad, Collector};
use crate::facts::{Clause, Fast, Loader, Lookup, ParamKind, Skips, World};
use crate::infer::Infer;
use crate::tree::{
    Arm, Binary, Binding, Block, BlockId, Closure, ClosureKind, Expr, ExprId, Literal, Local, Named, Pat, PatId, Path,
    Shape, Statement, Target, Tree, Unary,
};
use crate::types::{Def, Kind, Name};
use crate::written::{Arg, Args, Ty, Written};

/// What the tree does not say about what a body uses.
pub trait Library: Outside {
    /// The item that is marked with `#[lang = "name"]`.
    fn lang(&self, name: &str) -> Option<Def>;
    /// The type that such a variant belongs to, and its number.
    fn lang_variant(&self, name: &str) -> Option<(Def, u32)>;
    /// The same for a variant or a constructor.
    fn variant(&self, def: names::Def) -> (Def, u32);
    fn variant_named(&self, of: Def, name: &str) -> Option<u32>;
    fn constructor(&self, of: Def, variant: u32) -> Constructor;
    /// The trait or `impl` that a function or constant is in.
    fn parent(&self, of: Def) -> Def;
    /// What holds in the bodies of an item.
    fn environment(&self, of: Def) -> Vec<Clause>;
    /// The items with this name in these traits.
    fn lookup(&self, name: &str, traits: &[names::Def]) -> Lookup;
    /// What the body of an `async` function makes. The number is that of the node of the function.
    fn coroutine(&self, function: u32) -> Option<Def>;
    /// Which arguments of a function have to be constants.
    fn constant_inputs(&self, function: Def) -> Vec<u32>;
    /// The size of a file that `include_bytes!` names.
    fn size_of(&self, file: &std::path::Path) -> Option<usize>;
}

/// What the name of a struct or variant is as a value.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Constructor {
    Function(Def),
    Unit,
    None,
}

/// A body without what comes from its item.
#[derive(Debug)]
pub struct Found {
    pub tree: Tree,
    /// Those of the parameters.
    pub params: Vec<PatId>,
    pub value: ExprId,
}

/// A variable, with the number of closures around its declaration.
#[derive(Clone, Copy)]
struct Variable {
    local: Local,
    depth: usize,
}

/// Where `break`, `?` and `.await` lead.
#[derive(Clone, Copy, Default)]
struct Scope {
    innermost: Option<Target>,
    block: Option<Target>,
    /// What an `async` block gets when it goes on.
    context: Option<Variable>,
}

/// Each worker has its own.
pub struct Bodies<'a, 'w, 's, O, A, L> {
    of: Reader<'a, O>,
    to: Collector<'w, 's, A>,
    world: &'w World<L>,
    terms: &'s Terms,
    /// Where the body is.
    item: Def,
    tree: Tree,
    /// By the number of its node.
    locals: HashMap<u32, Variable, Fast>,
    targets: HashMap<u32, Target, Fast>,
    scope: Scope,
    /// For each closure around: whether it mentions a variable from outside.
    closures: Vec<bool>,
    /// The arguments of the function that is read next, if they stand elsewhere.
    given: Option<Args>,
}

impl<'a, 'w, 's, O: Library, A: Abroad, L: Loader> Bodies<'a, 'w, 's, O, A, L> {
    /// `declared` comes from [`read`](super::read), and `to` has what it read.
    pub fn new(
        all: &'a Expanded,
        outside: &'a O,
        declared: &'a Declared,
        to: Collector<'w, 's, A>,
        world: &'w World<L>,
        terms: &'s Terms,
    ) -> Self {
        Bodies {
            of: Reader {
                all,
                whole: all.whole(),
                outside,
                written: Written::of_bodies(),
                declared: std::borrow::Cow::Borrowed(declared),
                members: Vec::new(),
                inside: Vec::new(),
                in_impl_trait: None,
                is_open: false,
            },
            to,
            world,
            terms,
            item: Def(0),
            tree: Tree::default(),
            locals: HashMap::default(),
            targets: HashMap::default(),
            scope: Scope::default(),
            closures: Vec::new(),
            given: None,
        }
    }

    /// The value of a constant that is no item, from [`Meanings::unnamed`](frc_scalpel::expand::Meanings::unnamed) or
    /// [`Meanings::later`](frc_scalpel::expand::Meanings::later). `None` if that is something else.
    pub fn constant(&mut self, item: &Item) -> Option<Reads<Found>> {
        let at = self.of.whole.item(item);
        let is_constant = match at.kind() {
            NodeKind::ImplType | NodeKind::Closure => false,
            NodeKind::Block => !at.has(tree::ASYNC | tree::GEN),
            _ => true,
        };
        is_constant.then(|| {
            self.start(item.parent.ok_or("a constant of a pattern type")?)?;
            let value = self.expr(at)?;
            Ok(Found { tree: std::mem::take(&mut self.tree), params: Vec::new(), value })
        })
    }

    /// Forgets the body before.
    fn start(&mut self, place: u32) -> Reads<()> {
        let id = self.of.declared.items[place as usize].ok_or("an item that was not read")?;
        self.item = self.to.enter(id)?;
        self.of.written.clear_types();
        self.tree = Tree::default();
        self.locals.clear();
        self.targets.clear();
        self.scope = Scope::default();
        self.closures.clear();
        self.given = None;
        Ok(())
    }

    /// The body of an item, by its place in [`Meanings::items`](frc_scalpel::expand::Meanings::items).
    pub fn body(&mut self, place: u32) -> Reads<Found> {
        let at = self.of.whole.item(&self.of.all.meanings.items[place as usize]);
        self.start(place)?;
        let (params, value) = match at.kind() {
            NodeKind::Fn => self.function(at)?,
            NodeKind::Static | NodeKind::Const => {
                let is_seen = |part: &At<'a>| !matches!(part.kind(), NodeKind::Visibility | NodeKind::Restriction);
                let parts: Vec<_> = self.of.whole.written(&at).filter(is_seen).collect();
                // The type comes first.
                let value = others(&parts).nth(1).ok_or("no body")?;
                (Vec::new(), self.expr(value)?)
            }
            _ => return Err("another kind of body"),
        };
        Ok(Found { tree: std::mem::take(&mut self.tree), params, value })
    }

    fn function(&mut self, at: At<'a>) -> Reads<(Vec<PatId>, ExprId)> {
        let parts = self.of.whole.list(&at);
        let body = find(&parts, NodeKind::Block).ok_or("no body")?;
        let inputs: Vec<_> = parts.iter().filter(|part| super::is_param(part)).copied().collect();
        let is_variadic = |input: &At<'a>| {
            input.has(tree::TYPED)
                && self.of.whole.list(input).last().is_some_and(|ty| ty.kind() == NodeKind::VariadicType)
        };
        if inputs.iter().any(is_variadic) {
            return Err("variadic function");
        }
        if at.has(tree::GEN) {
            return Err("another coroutine");
        }
        if !at.has(tree::ASYNC) {
            let params = inputs.into_iter().map(|input| self.input(input)).collect::<Reads<Vec<_>>>()?;
            let mut value = self.block_expr(body)?;
            if self.of.all.hints(&at).any(|hint| *hint == Hint::InBlock) {
                let block = self.push_block(Block { statements: Vec::new(), value: Some(value) });
                value = self.add(Expr::Block(block, None));
            }
            return Ok((params, value));
        }
        // The parameters have to live as long as the coroutine, and so it takes all of them.
        let (mut params, mut outer) = (Vec::with_capacity(inputs.len()), Vec::with_capacity(inputs.len()));
        for _ in &inputs {
            let (pat, variable) = self.new_binding(Binding::Move);
            params.push(pat);
            outer.push(variable);
        }
        let def = self.of.outside.coroutine(at.number()).ok_or("another coroutine")?;
        let value = self.coroutine(def, ClosureKind::AsyncFunction, |this| {
            let mut statements = Vec::with_capacity(inputs.len());
            for (input, outer) in inputs.into_iter().zip(outer) {
                let value = this.mention(outer);
                if this.is_plain(input) {
                    let pat = this.input(input)?;
                    statements.push(Statement::new(pat, value));
                    continue;
                }
                let (pat, moved) = this.new_binding(Binding::MoveMut);
                statements.push(Statement::new(pat, value));
                let value = this.mention(moved);
                let pat = this.input(input)?;
                statements.push(Statement::new(pat, value));
            }
            let value = this.block_expr(body)?;
            let value = Some(this.add(Expr::Group(value)));
            Ok(this.add_block(Block { statements, value }))
        })?;
        Ok((params, value))
    }

    // Parts of the tree.

    fn add(&mut self, expr: Expr) -> ExprId {
        self.tree.exprs.push(expr);
        ExprId(self.tree.exprs.len() as u32 - 1)
    }

    fn add_pat(&mut self, pat: Pat) -> PatId {
        self.tree.pats.push(pat);
        PatId(self.tree.pats.len() as u32 - 1)
    }

    fn push_block(&mut self, block: Block) -> BlockId {
        self.tree.blocks.push(block);
        BlockId(self.tree.blocks.len() as u32 - 1)
    }

    fn add_block(&mut self, block: Block) -> ExprId {
        let block = self.push_block(block);
        self.add(Expr::Block(block, None))
    }

    fn new_local(&mut self) -> Variable {
        self.tree.locals += 1;
        Variable { local: Local(self.tree.locals - 1), depth: self.closures.len() }
    }

    /// A pattern that binds a variable which nobody wrote.
    fn new_binding(&mut self, mode: Binding) -> (PatId, Variable) {
        let variable = self.new_local();
        (self.add_pat(Pat::Bind { local: variable.local, mode, inner: None }), variable)
    }

    fn mentioned(&mut self, Variable { local, depth }: Variable) -> Path {
        self.closures[depth..].fill(true);
        Path::Local(local)
    }

    fn mention(&mut self, variable: Variable) -> ExprId {
        let path = self.mentioned(variable);
        self.add(Expr::Path(path))
    }

    fn new_target(&mut self) -> Target {
        self.tree.targets += 1;
        Target(self.tree.targets - 1)
    }

    /// The target that a loop or block is, by the number of its node.
    fn target(&mut self, node: u32) -> Target {
        let new = self.new_target();
        self.targets.insert(node, new);
        new
    }

    fn in_scope<T>(&mut self, scope: Scope, inside: impl FnOnce(&mut Self) -> Reads<T>) -> Reads<T> {
        let before = std::mem::replace(&mut self.scope, scope);
        let found = inside(self)?;
        self.scope = before;
        Ok(found)
    }

    /// What stands in a node, without its first `skip` parts.
    fn inside(&self, at: At<'a>, skip: usize) -> Vec<There<'a>> {
        let mut found = Vec::new();
        self.of.whole.written(&at).skip(skip).for_each(|part| self.of.whole.add_all(part, &mut found));
        found.into_iter().map(|(there, _)| there).collect()
    }

    /// The first parts of a node, as they are written.
    fn parts<const N: usize>(&self, at: At<'a>) -> Reads<[At<'a>; N]> {
        let mut all = self.of.whole.written(&at);
        let mut found = [at; N];
        for part in &mut found {
            *part = all.next().ok_or("a part is missing")?;
        }
        Ok(found)
    }

    fn there(&self, at: At<'a>) -> Reads<There<'a>> {
        self.of.whole.there(at).ok_or("nothing in the place of one thing")
    }

    // Library items.

    fn lang(&self, name: &str) -> Reads<Def> {
        self.of.outside.lang(name).ok_or("a library without a part that the compiler uses")
    }

    /// Nothing is known about the arguments of an item.
    fn open_args(&mut self, of: Def) -> Vec<Term> {
        let params = &self.world.generics(of).params;
        let erased = self.to.types.common.erased;
        params.iter().map(|&kind| if kind == ParamKind::Region { erased } else { self.to.hole() }).collect()
    }

    fn open_type(&mut self, of: Def) -> Term {
        let args = self.open_args(of);
        self.to.types.make(Kind::Adt, of.0, &args)
    }

    fn lang_function(&mut self, name: &str) -> Reads<ExprId> {
        let def = self.lang(name)?;
        let args = self.open_args(def);
        Ok(self.add(Expr::Path(Path::Function(Named { def, args }))))
    }

    /// A variant with at most one field.
    fn lang_pattern(&mut self, name: &str, field: Option<PatId>) -> Reads<PatId> {
        let (of, variant) =
            self.of.outside.lang_variant(name).ok_or("a library without a part that the compiler uses")?;
        let shape = Shape { ty: self.open_type(of), variant };
        Ok(self.add_pat(Pat::Fields {
            shape,
            fields: field.map(|field| (0, field)).into_iter().collect(),
            is_open: false,
        }))
    }

    // Types and paths.

    fn ty(&mut self, at: At<'a>) -> Reads<Term> {
        let There::Node(at) = self.there(at)? else { return Err("another written type") };
        let ty = self.of.ty(at);
        self.to.type_in(&self.of.written, ty)
    }

    /// Makes something of a path. Arguments that are not written there are inferred.
    fn open<T>(&mut self, read: impl FnOnce(&mut Reader<'a, O>) -> T) -> T {
        self.of.is_open = true;
        let found = read(&mut self.of);
        self.of.is_open = false;
        found
    }

    /// Which arguments of this function have to be constants, if it is only named and says none itself.
    fn constant_inputs(&self, callee: At<'a>) -> Vec<u32> {
        let at = match self.there(callee) {
            Ok(There::Node(at)) if at.kind() == NodeKind::Path => at,
            _ => return Vec::new(),
        };
        let found = self.of.all.meaning(at.number()).filter(|found| found.left == 0);
        let is_function = |def: &names::Def| matches!(def.kind, DefKind::Function | DefKind::MemberFunction);
        match found.map(|found| found.def).filter(is_function) {
            Some(def) if at.name(0).is_none_or(|(_, arguments)| arguments.is_none()) => {
                self.of.outside.constant_inputs(self.of.outside.def(def))
            }
            _ => Vec::new(),
        }
    }

    fn args_at(&mut self, at: At<'a>, place: u32) -> Reads<Args> {
        if let Some(given) = self.given.take_if(|_| place == 0) {
            return Ok(given);
        }
        let arguments = at.name(place).and_then(|(_, arguments)| arguments);
        let args = self.open(|of| of.args(arguments, &[], false))?;
        if args.constraints.is_empty() { Ok(args) } else { Err("a clause in the arguments of a path") }
    }

    /// The type of a struct or variant. The arguments of a variant can also stand behind the enum.
    fn type_of(&mut self, of: Def, is_variant: bool, at: At<'a>) -> Reads<Term> {
        let has_args = |place| at.name(place).is_some_and(|(_, arguments)| arguments.is_some());
        let place = u32::from(is_variant && at.names() > 1 && !has_args(0));
        if (0..at.names()).any(|other| other != place && has_args(other)) {
            return Err("arguments of something that has none");
        }
        let args = self.args_at(at, place)?;
        let args = self.to.args_in(&self.of.written, None, of, args)?;
        Ok(self.to.types.make(Kind::Adt, of.0, &args))
    }

    /// A struct or a variant of an enum, by its type and the name behind it.
    fn shape_from(&mut self, ty: Term, name: Option<&str>) -> Reads<Shape> {
        const WHY: &str = "a path through an associated type";
        let ty = if self.to.types.kind(ty) == Kind::Alias { self.known_type(ty).ok_or(WHY)? } else { ty };
        if self.to.types.kind(ty) != Kind::Adt {
            return Err(WHY);
        }
        let of = self.to.types.def(ty);
        let variant = match name {
            Some(name) => self.of.outside.variant_named(of, name),
            None => (!self.world.adt(of).is_enum).then_some(0),
        };
        Ok(Shape { ty, variant: variant.ok_or(WHY)? })
    }

    /// What an associated type is, if the clauses around say so much.
    fn known_type(&self, ty: Term) -> Option<Term> {
        let environment = self.of.outside.environment(self.item);
        let mut infer = Infer::new(self.world, Interner::with_cache(self.terms, 0));
        infer.next_body(&environment);
        let ty = infer.written(ty).ok()?;
        infer.select().ok()?;
        let ty = infer.resolve(ty);
        (!infer.types.has(ty, Flags::INFER)).then_some(ty)
    }

    /// The type that a path names without the last names in it, which are `last` ones.
    fn type_before(&mut self, at: At<'a>, last: u32) -> Reads<Term> {
        let ty = self.open(|of| of.path_before(at, last))?;
        let ty = self.of.written.add_type(ty);
        self.to.type_in(&self.of.written, ty)
    }

    fn last_name(&self, at: At<'a>) -> Reads<&'a str> {
        at.name(0).map(|(name, _)| name).ok_or("a path that is too short")
    }

    /// The path in front of `{ … }` or `(…)`.
    fn shape(&mut self, at: At<'a>) -> Reads<Shape> {
        let found = self.of.all.meaning(at.number()).ok_or("a path without a meaning")?;
        if found.left > 0 {
            let of = self.type_before(at, 1)?;
            let name = self.last_name(at)?;
            if let Ok(shape) = self.shape_from(of, Some(name)) {
                return Ok(shape);
            }
            let ty = self.type_before(at, 0)?;
            return self.shape_from(ty, None);
        }
        match found.def.kind {
            DefKind::Variant | DefKind::UnitConstructor | DefKind::TupleConstructor => {
                let (of, variant) = self.of.outside.variant(found.def);
                let ty = self.type_of(of, self.world.adt(of).is_enum, at)?;
                Ok(Shape { ty, variant })
            }
            DefKind::SelfConstructor => self.shape_of_self(found),
            DefKind::Struct | DefKind::Union | DefKind::Alias | DefKind::SelfType => {
                let ty = self.open(|of| of.path(at))?;
                let ty = self.of.written.add_type(ty);
                let ty = self.to.type_in(&self.of.written, ty)?;
                self.shape_from(ty, None)
            }
            _ => Err("another path to a struct"),
        }
    }

    fn shape_of_self(&mut self, found: Resolved) -> Reads<Shape> {
        let ty = self.of.written.add_type(Ty::SelfType(self.of.outside.node(found.def.number)));
        let ty = self.to.type_in(&self.of.written, ty)?;
        self.shape_from(ty, None)
    }

    /// The value of a tuple or unit variant.
    fn constructor(&mut self, shape: Shape) -> Reads<Path> {
        match self.of.outside.constructor(self.to.types.def(shape.ty), shape.variant) {
            Constructor::Function(def) => Ok(Path::Function(Named { def, args: self.to.types.args(shape.ty) })),
            Constructor::Unit => Ok(Path::Unit(shape.ty)),
            Constructor::None => Err("a struct as a value"),
        }
    }

    fn path(&mut self, at: At<'a>) -> Reads<Path> {
        let found = self.of.all.meaning(at.number()).ok_or("a path without a meaning")?;
        let Resolved { def, left } = found;
        if left > 0 {
            let of = self.type_before(at, 1)?;
            let text = self.last_name(at)?;
            if let Ok(shape) = self.shape_from(of, Some(text)) {
                return self.constructor(shape);
            }
            let args = self.args_at(at, 0)?;
            let args = self.to.args_alone(&self.of.written, args)?;
            let name = self.of.outside.name(text);
            let lookup = self.of.outside.lookup(text, self.of.all.traits(at.number()));
            return Ok(Path::Member { of, name, args, lookup });
        }
        let has_args = |place: u32| at.name(place).is_some_and(|(_, arguments)| arguments.is_some());
        let own = self.of.outside;
        let named = |this: &mut Self| -> Reads<Named> {
            if (1..at.names()).any(has_args) {
                return Err("arguments of something that has none");
            }
            let (args, def) = (this.args_at(at, 0)?, own.def(def));
            Ok(Named { def, args: this.to.args_in(&this.of.written, None, def, args)? })
        };
        Ok(match def.kind {
            DefKind::Local => {
                let variable = *self.locals.get(&def.number).ok_or("a variable that nobody declared")?;
                self.mentioned(variable)
            }
            DefKind::ConstantParam => {
                let param = self.of.param(def.number)?;
                Path::Param(self.to.type_of_param(param)?)
            }
            DefKind::Static => Path::Static(own.def(def)),
            DefKind::Function => Path::Function(named(self)?),
            DefKind::Constant => Path::Value(named(self)?),
            DefKind::UnitConstructor | DefKind::TupleConstructor | DefKind::SelfConstructor => {
                let shape = self.shape(at)?;
                self.constructor(shape)?
            }
            DefKind::MemberFunction | DefKind::MemberConstant => {
                let item = own.def(def);
                let of_trait = own.parent(item);
                let of = if at.kind() == NodeKind::QPath && at.has(tree::OF_TRAIT) {
                    let [of] = self.parts(at)?;
                    let There::Node(of) = self.there(of)? else { return Err("another written type") };
                    Some(self.of.ty(of))
                } else {
                    None
                };
                if (2..at.names()).any(has_args) {
                    return Err("arguments of something that has none");
                }
                let trait_args = match of {
                    // A default counts here.
                    Some(_) => {
                        let arguments = at.name(1).and_then(|(_, arguments)| arguments);
                        self.of.args(arguments, &[], false)?
                    }
                    None => self.args_at(at, 1)?,
                };
                let args = self.args_at(at, 0)?;
                let args = self.to.args_in(&self.of.written, Some((of, of_trait, trait_args)), item, args)?;
                let named = Named { def: item, args };
                if def.kind == DefKind::MemberFunction { Path::Function(named) } else { Path::Value(named) }
            }
            _ => return Err("another path"),
        })
    }

    /// The number of a field of a struct or variant.
    fn field_number(&self, shape: Shape, name: &str) -> Reads<u32> {
        let name = self.of.outside.name(name);
        let fields = &self.world.adt(self.to.types.def(shape.ty)).variants[shape.variant as usize].fields;
        let mut all = fields.iter().zip(0..).filter(|(field, _)| field.name == name);
        match (all.next(), all.next()) {
            (Some((_, number)), None) => Ok(number),
            // A macro has written one of them.
            (Some(_), Some(_)) => Err("two fields with the same name"),
            (None, _) => Err("no such field"),
        }
    }

    /// The name of a field, and its number if it is one of a tuple.
    fn field_name(&self, text: &str) -> (Name, u32) {
        (self.of.outside.name(text), text.parse().unwrap_or(u32::MAX))
    }

    // Literals.

    fn primitive(&self, name: &str) -> Term {
        self.of.outside.primitive(name)
    }

    fn literal(&mut self, at: At<'a>) -> Reads<Literal> {
        let (tokens, token) = at.token();
        Ok(match literal::value(tokens, token) {
            Some(Meaning::Text(_)) => Literal::Str,
            Some(Meaning::Bytes(bytes)) => Literal::Bytes(self.to.types.length(bytes.len())),
            Some(Meaning::CText(_)) => Literal::CStr,
            Some(Meaning::Byte(_)) => Literal::Int(Some(self.to.types.common.u8)),
            Some(Meaning::Char(_)) => Literal::Char,
            Some(Meaning::Bool(_)) => Literal::Bool,
            Some(Meaning::Int(_, "")) => Literal::Int(None),
            Some(Meaning::Int(_, ty)) if !ty.starts_with('f') => Literal::Int(Some(self.primitive(ty))),
            Some(Meaning::Float(_, "")) => Literal::Float(None),
            Some(Meaning::Int(_, ty) | Meaning::Float(_, ty)) => Literal::Float(Some(self.primitive(ty))),
            // The compiler has made it, and nobody knows here what it says. The numbers are lines and columns of a test.
            None if tokens.list[token as usize].is_unknown() => match tokens.list[token as usize].kind {
                Sign::Int => Literal::Int(Some(self.primitive("usize"))),
                _ => Literal::Str,
            },
            None => return Err("an error"),
        })
    }

    fn value(&mut self, value: &Value) -> Reads<Literal> {
        Ok(match value {
            Value::Text(_) | Value::TextOf(_) | Value::Unknown => Literal::Str,
            Value::Number(_) | Value::UnknownNumber => Literal::Int(Some(self.primitive("u32"))),
            Value::Bool(_) => Literal::Bool,
            Value::Bytes(bytes) => Literal::Bytes(self.to.types.length(bytes.len())),
            Value::BytesOf(file) => {
                let size = self.of.outside.size_of(file).ok_or("a file that cannot be read")?;
                Literal::Bytes(self.to.types.length(size))
            }
            Value::Literal(_) | Value::Other => return Err("another value of a macro"),
        })
    }

    // Blocks.

    fn block_expr(&mut self, at: At<'a>) -> Reads<ExprId> {
        let block = self.block(at)?;
        Ok(self.add(Expr::Block(block, None)))
    }

    fn block(&mut self, at: At<'a>) -> Reads<BlockId> {
        let (statements, value) = self.statements(at, 0)?;
        let value = value.map(|value| self.expr_there(value)).transpose()?;
        Ok(self.push_block(Block { statements, value }))
    }

    /// The statements of a block, and its value, which is not read yet.
    fn statements(&mut self, at: At<'a>, skip: usize) -> Reads<(Vec<Statement>, Option<There<'a>>)> {
        let mut found = Vec::new();
        self.of.whole.written(&at).skip(skip).for_each(|part| self.of.whole.add_all(part, &mut found));
        let mut statements = Vec::with_capacity(found.len());
        let count = found.len();
        for (n, (there, has_end)) in found.into_iter().enumerate() {
            match &there {
                There::Node(at) if at.kind() == NodeKind::LetStatement => {
                    statements.push(self.let_statement(*at)?);
                    continue;
                }
                There::Node(at) if at.kind() == NodeKind::Empty || at.kind().is_item() => continue,
                // The end of a call that made nothing.
                There::Node(at) if at.kind() == NodeKind::MacroCall => continue,
                _ => {}
            }
            if n + 1 == count && !has_end {
                return Ok((statements, Some(there)));
            }
            let value = self.expr_there(there)?;
            statements.push(if has_end { Statement::Expr(value) } else { Statement::Unit(value) });
        }
        Ok((statements, None))
    }

    fn let_statement(&mut self, at: At<'a>) -> Reads<Statement> {
        let mut parts = self.of.whole.written(&at);
        let mut next = || parts.next().ok_or("a part is missing");
        let pat = next()?;
        let ty = if at.has(tree::TYPED) { Some(self.ty(next()?)?) } else { None };
        let value = if at.has(tree::INIT) { Some(self.expr(next()?)?) } else { None };
        let pat = self.pat(pat)?;
        let otherwise = if at.has(tree::ELSE) { Some(self.block(next()?)?) } else { None };
        Ok(Statement::Let { pat, ty, value, otherwise, is_assignment: false })
    }

    // Expressions.

    fn all(&mut self, all: Vec<There<'a>>) -> Reads<Vec<ExprId>> {
        all.into_iter().map(|there| self.expr_there(there)).collect()
    }

    fn expr(&mut self, at: At<'a>) -> Reads<ExprId> {
        let there = self.there(at)?;
        self.expr_there(there)
    }

    fn expr_there(&mut self, there: There<'a>) -> Reads<ExprId> {
        let literal = match there {
            There::Node(at) => return self.node(at),
            There::Value(value) => self.value(value)?,
            There::Format(pieces, arguments) => return self.format(pieces, arguments),
            There::Assembly => return Err("inline assembly"),
        };
        Ok(self.add(Expr::Literal(literal)))
    }

    fn node(&mut self, at: At<'a>) -> Reads<ExprId> {
        let mut parts = self.of.whole.written(&at);
        let mut next = || parts.next().ok_or("a part is missing");
        let has = |flag| at.has(flag);
        let new = match at.kind() {
            NodeKind::Paren => return self.expr(next()?),
            NodeKind::Literal => Expr::Literal(self.literal(at)?),
            NodeKind::Path | NodeKind::QPath => Expr::Path(self.path(at)?),
            NodeKind::Tuple => Expr::Tuple(self.all(self.inside(at, 0))?),
            NodeKind::Array => Expr::Array(self.all(self.inside(at, 0))?),
            NodeKind::Repeat => {
                let (value, count) = (next()?, next()?);
                let count = self.of.constant(count);
                let count = self.to.constant_in(count)?;
                Expr::Repeat(self.expr(value)?, count)
            }
            NodeKind::Block if has(tree::CONST) => {
                let value = self.in_scope(Scope::default(), |this| this.block_expr(at))?;
                Expr::Const(value)
            }
            NodeKind::Block if has(tree::GEN) => return Err("another coroutine"),
            NodeKind::Block if has(tree::ASYNC) => {
                let def = self.of.outside.node(at.number());
                return self.coroutine(def, ClosureKind::AsyncBlock, |this| this.block_expr(at));
            }
            NodeKind::Block if has(tree::TRY) => return self.try_block(at),
            NodeKind::Block => {
                let target = at.has_label().then(|| self.target(at.number()));
                Expr::Block(self.block(at)?, target)
            }
            NodeKind::Not => Expr::Unary(Unary::Not, self.expr(next()?)?),
            NodeKind::Neg => Expr::Unary(Unary::Neg, self.expr(next()?)?),
            NodeKind::Deref => Expr::Unary(Unary::Deref, self.expr(next()?)?),
            NodeKind::AddrOf if has(tree::PIN) => return Err("another expression"),
            NodeKind::AddrOf if has(tree::RAW) => Expr::RawBorrow(self.expr(next()?)?, has(tree::MUT)),
            NodeKind::AddrOf => Expr::Borrow(self.expr(next()?)?, has(tree::MUT)),
            NodeKind::Binary => {
                let operator = operator(at)?;
                Expr::Binary(operator, self.expr(next()?)?, self.expr(next()?)?)
            }
            NodeKind::AssignOp => {
                let operator = operator(at)?;
                Expr::AssignOp(operator, self.expr(next()?)?, self.expr(next()?)?)
            }
            NodeKind::Assign => return self.assign(next()?, next()?),
            NodeKind::Cast => Expr::Cast(self.expr(next()?)?, self.ty(next()?)?),
            NodeKind::Range => return self.range(at),
            NodeKind::Call => {
                let callee = next()?;
                let constants = self.constant_inputs(callee);
                if constants.is_empty() {
                    let callee = self.expr(callee)?;
                    let inputs = self.all(self.inside(at, 1))?;
                    return Ok(self.add(Expr::Call(callee, inputs)));
                }
                // `f(a, 1)` means `f::<1>(a)`.
                let all = self.inside(at, 1).into_iter().zip(0..);
                let (given, inputs): (Vec<_>, Vec<_>) = all.partition(|(_, place)| constants.contains(place));
                let mut args = Vec::new();
                for (input, _) in given {
                    let There::Node(input) = input else {
                        return Err("an argument that a macro of the compiler makes");
                    };
                    args.push(Arg::Const(self.of.constant(input)));
                }
                let list = self.of.written.args.add(args);
                self.given = Some(Args { list, ..Args::NONE });
                let callee = self.expr(callee)?;
                Expr::Call(callee, self.all(inputs.into_iter().map(|(input, _)| input).collect())?)
            }
            NodeKind::MethodCall => {
                let on = self.expr(next()?)?;
                let text = at.text();
                let has_args = has(tree::TURBOFISH);
                let args = if has_args { self.of.args(Some(next()?), &[], false)? } else { Args::NONE };
                let args = self.to.args_alone(&self.of.written, args)?;
                let edition = self.of.all.edition(&at);
                Expr::Method {
                    on,
                    name: self.of.outside.name(text),
                    args,
                    inputs: self.all(self.inside(at, 1 + usize::from(has_args)))?,
                    lookup: self.of.outside.lookup(text, self.of.all.traits(at.number())),
                    skips: Skips { arrays: edition < Edition::E2021, boxed_slices: edition < Edition::E2024 },
                }
            }
            NodeKind::FieldAccess => {
                let on = self.expr(next()?)?;
                let (name, number) = self.field_name(at.field());
                Expr::Field(on, name, number)
            }
            NodeKind::Index => Expr::Index(self.expr(next()?)?, self.expr(next()?)?),
            NodeKind::Try => return self.question(next()?),
            NodeKind::Await => return self.wait(next()?),
            NodeKind::If => {
                let (condition, then) = (self.expr(next()?)?, self.block_expr(next()?)?);
                let otherwise = next().ok().map(|otherwise| self.expr(otherwise)).transpose()?;
                Expr::If(condition, then, otherwise)
            }
            NodeKind::Loop => {
                let (target, body) = (self.target(at.number()), next()?);
                let body = self.in_loop(target, |this| this.block(body))?;
                Expr::Loop { body, target, has_value: true }
            }
            NodeKind::While => return self.while_loop(at, next()?, next()?),
            NodeKind::For if has(tree::ASYNC) => return Err("another expression"),
            NodeKind::For => return self.for_loop(at, next()?, next()?, next()?),
            NodeKind::Match => {
                let on = self.expr(next()?)?;
                let mut arms = Vec::new();
                for arm in self.inside(at, 1) {
                    let There::Node(arm) = arm else { return Err("an arm that is none") };
                    arms.push(self.arm(arm)?);
                }
                Expr::Match { on, arms }
            }
            NodeKind::Let => {
                let (pat, value) = (next()?, next()?);
                Expr::Let(self.pat(pat)?, self.expr(value)?, None)
            }
            NodeKind::Closure => return self.closure(at),
            NodeKind::Return => Expr::Return(next().ok().map(|value| self.expr(value)).transpose()?),
            NodeKind::Break => {
                let target = match at.has_label() {
                    true => self.labeled(at)?,
                    false => self.scope.innermost.ok_or("break without a target")?,
                };
                Expr::Break(target, next().ok().map(|value| self.expr(value)).transpose()?)
            }
            NodeKind::Continue => {
                match at.has_label() {
                    true => self.labeled(at)?,
                    false => self.scope.innermost.ok_or("continue without a loop")?,
                };
                Expr::Continue
            }
            NodeKind::StructLiteral => {
                if has(tree::REST) && !has(tree::BASE) {
                    return Err("fields by default");
                }
                let shape = self.shape(next()?)?;
                let (mut fields, mut base) = (Vec::new(), None);
                for part in self.inside(at, 1) {
                    match part {
                        There::Node(field) if field.kind() == NodeKind::FieldValue => {
                            let number = self.field_number(shape, field.field())?;
                            let value = if field.has(tree::SHORT) {
                                let path = self.path(field)?;
                                self.add(Expr::Path(path))
                            } else {
                                let [value] = self.parts(field)?;
                                self.expr(value)?
                            };
                            fields.push((number, value));
                        }
                        value => base = Some(self.expr_there(value)?),
                    }
                }
                Expr::Struct { shape, fields, base }
            }
            NodeKind::Internal if at.text() == "offset_of" => {
                let (ty, fields) = (next()?, next()?);
                let mut way = Vec::new();
                self.way(fields, &mut way)?;
                Expr::OffsetOf(self.ty(ty)?, way)
            }
            NodeKind::Unread => return Err("a body that was not read"),
            _ => return Err("another expression"),
        };
        Ok(self.add(new))
    }

    /// The names of fields in `offset_of!`, which have been read as an expression.
    fn way(&self, at: At<'a>, found: &mut Vec<(Name, u32)>) -> Reads<()> {
        let There::Node(at) = self.there(at)? else { return Err("another name of a field") };
        match at.kind() {
            NodeKind::FieldAccess => {
                let [on] = self.parts(at)?;
                self.way(on, found)?;
                found.push(self.field_name(at.field()));
            }
            NodeKind::Path => found.push(self.field_name(at.text())),
            // `0.1` is one number.
            NodeKind::Literal => found.extend(at.text().split('.').map(|part| self.field_name(part))),
            _ => return Err("another name of a field"),
        }
        Ok(())
    }

    /// The loop or block that a label of `break` or `continue` means.
    fn labeled(&self, at: At<'a>) -> Reads<Target> {
        let node = self.of.all.target(at.number()).ok_or("break without a target")?;
        self.targets.get(&node).copied().ok_or("break without a target")
    }

    fn in_loop<T>(&mut self, target: Target, inside: impl FnOnce(&mut Self) -> Reads<T>) -> Reads<T> {
        self.in_scope(Scope { innermost: Some(target), ..self.scope }, inside)
    }

    /// `while a { b }` is `loop { if a { b } else { break; } }`.
    fn while_loop(&mut self, at: At<'a>, condition: At<'a>, body: At<'a>) -> Reads<ExprId> {
        let target = self.target(at.number());
        let condition = self.in_scope(Scope { innermost: None, ..self.scope }, |this| this.expr(condition))?;
        let then = self.in_loop(target, |this| this.block_expr(body))?;
        let end = self.add(Expr::Break(target, None));
        let otherwise = self.add_block(Block { statements: vec![Statement::Unit(end)], value: None });
        let value = Some(self.add(Expr::If(condition, then, Some(otherwise))));
        let body = self.push_block(Block { statements: Vec::new(), value });
        Ok(self.add(Expr::Loop { body, target, has_value: false }))
    }

    /// `for a in b { c }` is `match into_iter(b) { mut iter => loop { match next(&mut iter) { None => break, Some(a) => c } } }`.
    fn for_loop(&mut self, at: At<'a>, pat: At<'a>, values: At<'a>, body: At<'a>) -> Reads<ExprId> {
        let callee = self.lang_function("into_iter")?;
        let values = self.expr(values)?;
        let on = self.add(Expr::Call(callee, vec![values]));
        let (outer, iter) = self.new_binding(Binding::MoveMut);
        let target = self.target(at.number());
        let callee = self.lang_function("next")?;
        let iter = self.mention(iter);
        let iter = self.add(Expr::Borrow(iter, true));
        let next = self.add(Expr::Call(callee, vec![iter]));
        let none = self.lang_pattern("None", None)?;
        let end = self.add(Expr::Break(target, None));
        let pat = self.pat(pat)?;
        let some = self.lang_pattern("Some", Some(pat))?;
        let body = self.in_loop(target, |this| this.block_expr(body))?;
        let arms = vec![Arm::new(none, end), Arm::new(some, body)];
        let inner = self.add(Expr::Match { on: next, arms });
        let body = self.push_block(Block { statements: vec![Statement::Unit(inner)], value: None });
        let inner = self.add(Expr::Loop { body, target, has_value: false });
        let all = self.add(Expr::Match { on, arms: vec![Arm::new(outer, inner)] });
        Ok(self.add(Expr::Group(all)))
    }

    fn arm(&mut self, at: At<'a>) -> Reads<Arm> {
        let mut parts = self.of.whole.written(&at);
        let pat = self.pat(parts.next().ok_or("an arm without a pattern")?)?;
        let guard = if at.has(tree::GUARD) { parts.next().map(|guard| self.expr(guard)).transpose()? } else { None };
        let body = match parts.next() {
            Some(body) => self.expr(body)?,
            // Nothing gets there.
            None => {
                let target = self.new_target();
                let body = self.push_block(Block { statements: Vec::new(), value: None });
                self.add(Expr::Loop { body, target, has_value: true })
            }
        };
        Ok(Arm { pat, guard, body })
    }

    /// `a?` is `match branch(a) { Break(residual) => return from_residual(residual), Continue(val) => val }`.
    fn question(&mut self, value: At<'a>) -> Reads<ExprId> {
        let callee = self.lang_function("branch")?;
        let value = self.expr(value)?;
        let on = self.add(Expr::Call(callee, vec![value]));
        let (pat, residual) = self.new_binding(Binding::Move);
        let stop = self.lang_pattern("Break", Some(pat))?;
        let callee = self.lang_function(if self.scope.block.is_some() { "into_try_type" } else { "from_residual" })?;
        let residual = self.mention(residual);
        let residual = self.add(Expr::Call(callee, vec![residual]));
        let end = self.add(match self.scope.block {
            Some(target) => Expr::Break(target, Some(residual)),
            None => Expr::Return(Some(residual)),
        });
        let (pat, found) = self.new_binding(Binding::Move);
        let go_on = self.lang_pattern("Continue", Some(pat))?;
        let found = self.mention(found);
        Ok(self.add(Expr::Match { on, arms: vec![Arm::new(stop, end), Arm::new(go_on, found)] }))
    }

    /// `try { a; b }` is `'target: { a; from_output(b) }`, and a `?` in it leads to its end.
    fn try_block(&mut self, at: At<'a>) -> Reads<ExprId> {
        if at.has(tree::TYPED) {
            return Err("another expression");
        }
        let target = self.target(at.number());
        let (statements, value) = self.in_scope(Scope { block: Some(target), ..self.scope }, |this| {
            let (statements, value) = this.statements(at, 0)?;
            let callee = this.lang_function("from_output")?;
            let value = match value {
                Some(value) => this.expr_there(value)?,
                None => this.add(Expr::Tuple(Vec::new())),
            };
            Ok((statements, this.add(Expr::Call(callee, vec![value]))))
        })?;
        let block = self.push_block(Block { statements, value: Some(value) });
        Ok(self.add(Expr::Block(block, Some(target))))
    }

    /// `a.await` is a loop that polls.
    ///
    /// ```text
    /// match into_future(a) {
    ///     mut awaitee => loop {
    ///         match unsafe { poll(new_unchecked(&mut awaitee), get_context(context)) } {
    ///             Ready(result) => break result,
    ///             Pending => {}
    ///         }
    ///         context = yield ();
    ///     }
    /// }
    /// ```
    fn wait(&mut self, future: At<'a>) -> Reads<ExprId> {
        let context = self.scope.context.ok_or("`.await` outside of `async`")?;
        let callee = self.lang_function("into_future")?;
        let future = self.expr(future)?;
        let on = self.add(Expr::Call(callee, vec![future]));
        let (outer, awaitee) = self.new_binding(Binding::MoveMut);
        let target = self.new_target();

        let poll = self.lang_function("poll")?;
        let callee = self.lang_function("new_unchecked")?;
        let awaitee = self.mention(awaitee);
        let awaitee = self.add(Expr::Borrow(awaitee, true));
        let pinned = self.add(Expr::Call(callee, vec![awaitee]));
        let callee = self.lang_function("get_context")?;
        let inner = self.mention(context);
        let inner = self.add(Expr::Call(callee, vec![inner]));
        let value = Some(self.add(Expr::Call(poll, vec![pinned, inner])));
        let polled = self.add_block(Block { statements: Vec::new(), value });
        let (pat, result) = self.new_binding(Binding::Move);
        let ready = self.lang_pattern("Ready", Some(pat))?;
        let result = self.mention(result);
        let end = self.add(Expr::Break(target, Some(result)));
        let pending = self.lang_pattern("Pending", None)?;
        let nothing = self.add_block(Block { statements: Vec::new(), value: None });
        let arms = vec![Arm::new(ready, end), Arm::new(pending, nothing)];
        let first = self.add(Expr::Match { on: polled, arms });

        let place = self.mention(context);
        let unit = self.add(Expr::Tuple(Vec::new()));
        let back = self.add(Expr::Yield(unit));
        let second = self.add(Expr::Assign(place, back));
        let statements = vec![Statement::Unit(first), Statement::Unit(second)];
        let body = self.push_block(Block { statements, value: None });
        let inner = self.add(Expr::Loop { body, target, has_value: true });
        Ok(self.add(Expr::Match { on, arms: vec![Arm::new(outer, inner)] }))
    }

    fn range(&mut self, at: At<'a>) -> Reads<ExprId> {
        let (low, high, is_closed) = (at.has(tree::LOW), at.has(tree::HIGH), at.has(tree::CLOSED));
        let is_new = self.of.outside.has_feature("new_range");
        let parts = self.inside(at, 0);
        if parts.len() != usize::from(low) + usize::from(high) {
            return Err("nothing in the place of one thing");
        }
        let name = match (low, high, is_closed) {
            (false, false, false) => "RangeFull",
            (true, false, false) if is_new => "RangeFromCopy",
            (true, false, false) => "RangeFrom",
            (false, true, false) => "RangeTo",
            (true, true, false) if is_new => "RangeCopy",
            (true, true, false) => "Range",
            (false, true, true) if is_new => "RangeToInclusiveCopy",
            (false, true, true) => "RangeToInclusive",
            (true, true, true) if is_new => "RangeInclusiveCopy",
            (true, true, true) => {
                let callee = self.lang_function("range_inclusive_new")?;
                let parts = self.all(parts)?;
                return Ok(self.add(Expr::Call(callee, parts)));
            }
            (_, false, true) => return Err("a closed range without an end"),
        };
        let of = self.lang(name)?;
        let shape = Shape { ty: self.open_type(of), variant: 0 };
        let last = if is_new && is_closed { "last" } else { "end" };
        let names = [low.then_some("start"), high.then_some(last)];
        let mut fields = Vec::with_capacity(parts.len());
        for (part, name) in parts.into_iter().zip(names.into_iter().flatten()) {
            let number = self.field_number(shape, name)?;
            fields.push((number, self.expr_there(part)?));
        }
        Ok(self.add(Expr::Struct { shape, fields, base: None }))
    }

    // Closures.

    fn closure(&mut self, at: At<'a>) -> Reads<ExprId> {
        if at.has(tree::ASYNC) {
            return Err("async closure");
        }
        if at.has(tree::GEN | tree::STATIC) {
            return Err("another coroutine");
        }
        let def = self.of.outside.node(at.number());
        let parts = self.of.whole.list(&at);
        let value = self.of.whole.written(&at).last().ok_or("a closure without a body")?;
        self.in_closure(def, ClosureKind::Closure, |this| {
            let mut params = Vec::new();
            for &param in parts.iter().filter(|part| super::is_param(part)) {
                let pat = this.input(param)?;
                let ty = this.of.whole.written(&param).last().filter(|_| param.has(tree::TYPED));
                let ty = match ty {
                    Some(ty) => this.ty(ty)?,
                    None => this.to.hole(),
                };
                params.push((pat, ty));
            }
            let output = match find(&parts, NodeKind::Output) {
                Some(output) => {
                    let [ty] = this.parts(output)?;
                    this.ty(ty)?
                }
                None => this.to.hole(),
            };
            Ok((params, output, this.expr(value)?))
        })
    }

    /// An `async` block, or the body of an `async` function.
    fn coroutine(
        &mut self,
        def: Def,
        kind: ClosureKind,
        value: impl FnOnce(&mut Self) -> Reads<ExprId>,
    ) -> Reads<ExprId> {
        self.in_closure(def, kind, |this| {
            let (pat, context) = this.new_binding(Binding::MoveMut);
            let of = this.lang("ResumeTy")?;
            let params = vec![(pat, this.open_type(of))];
            let output = this.to.hole();
            this.scope.context = Some(context);
            Ok((params, output, value(this)?))
        })
    }

    fn in_closure(
        &mut self,
        def: Def,
        kind: ClosureKind,
        inside: impl FnOnce(&mut Self) -> Reads<(Vec<(PatId, Term)>, Term, ExprId)>,
    ) -> Reads<ExprId> {
        self.closures.push(false);
        let (params, output, value) = self.in_scope(Scope::default(), inside)?;
        let is_capturing = self.closures.pop() == Some(true);
        Ok(self.add(Expr::Closure(Box::new(Closure { def, kind, params, output, value, is_capturing }))))
    }
}

impl Arm {
    fn new(pat: PatId, body: ExprId) -> Self {
        Arm { pat, guard: None, body }
    }
}

impl Statement {
    fn new(pat: PatId, value: ExprId) -> Self {
        Statement::Let { pat, ty: None, value: Some(value), otherwise: None, is_assignment: false }
    }
}

/// What the sign of a node says, also in front of `=`.
fn operator(at: At<'_>) -> Reads<Binary> {
    let (tokens, token) = at.token();
    let kind = tokens.list[token as usize].kind;
    let sign = kind.sign();
    // Something else has taken the first character.
    let sign = if at.has(tree::SECOND) { &sign[1..] } else { sign };
    let sign = if at.kind() == NodeKind::AssignOp { sign.trim_end_matches('=') } else { sign };
    debug_assert!(kind != Sign::Eof);
    Ok(match sign {
        "+" => Binary::Add,
        "-" => Binary::Sub,
        "*" => Binary::Mul,
        "/" => Binary::Div,
        "%" => Binary::Rem,
        "^" => Binary::BitXor,
        "&" => Binary::BitAnd,
        "|" => Binary::BitOr,
        "<<" => Binary::Shl,
        ">>" => Binary::Shr,
        "==" => Binary::Eq,
        "!=" => Binary::Ne,
        "<" => Binary::Lt,
        "<=" => Binary::Le,
        ">" => Binary::Gt,
        ">=" => Binary::Ge,
        "&&" => Binary::And,
        "||" => Binary::Or,
        _ => return Err("another operator"),
    })
}
