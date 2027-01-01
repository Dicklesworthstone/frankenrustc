//! What a piece of a crate declares, as a list of steps (plan §9.4).
//!
//! A piece is what stands in the files of the crate, or what one macro call made. [`Walk`] goes through its tree once and
//! writes down what matters for the names in modules: items, imports, calls. It asks nobody what a name means, so pieces do
//! not depend on each other, and [`Names::take`] puts them together afterwards.

mod walk;

use std::ops::Range;
use std::path::PathBuf;
use std::sync::Arc;

pub(crate) use self::walk::both;
pub use self::walk::{Input, Rules, Told, Walk, Wrong};
use crate::files::Directory;
use crate::format;
use crate::hygiene::{Context, Expansion, Transparency};
use crate::lex::Edition;
use crate::names::{Constructor, Def, Ident, Name, Names, Place, Space, Tree, TreeKind, Use, Vis, World, WrittenVis};
use crate::parse::{Gate, Slot};

/// A visibility as it is written. The path is a range of [`Piece::idents`].
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Seen {
    Public,
    Inherited,
    In(Range<u32>),
}

/// One thing that the names have to know. Calls are given by their number in [`Piece::calls`].
#[derive(Clone, Debug)]
pub enum Step {
    /// A call among items or statements.
    ItemCall(u32),
    /// Any other call, and whether it can make members of a trait or an enum.
    Call(u32, bool),
    /// A call in an attribute of a module.
    AttributeCall(u32),
    /// The visibility of something that has no name in a module, such as a field.
    Visibility(Seen),
    Declare {
        name: Ident,
        space: Space,
        def: Def,
        vis: Seen,
    },
    /// A struct or a variant, and what makes a value of it if its fields have no names. These are a range of
    /// [`Piece::fields`].
    Structure {
        name: Ident,
        def: Def,
        vis: Seen,
        is_non_exhaustive: bool,
        constructor: Option<(Def, Range<u32>)>,
    },
    /// What follows stands in a module, an enum or a trait, up to [`Step::Close`].
    OpenModule {
        name: Ident,
        def: Def,
        vis: Seen,
        context: Context,
        no_prelude: bool,
    },
    /// The same for a block. The number is that of the node.
    OpenBlock(Context, u32),
    Close,
    /// The end of a module with `#[macro_use]`.
    CloseAndKeep,
    /// An import, by its number in [`Piece::uses`].
    Use(u32, Seen),
    UsePrelude(u32),
    ExternCrate {
        original: Option<Name>,
        name: Ident,
        vis: Seen,
        /// What `#[macro_use]` says, if it is there: the names in its brackets, or `None` for all.
        macros: Option<Option<Range<u32>>>,
        number: u32,
    },
    MacroRules {
        name: Ident,
        def: Def,
        is_exported: bool,
    },
    MacroItem {
        name: Ident,
        def: Def,
        vis: Seen,
    },
    ProceduralMacro {
        name: Ident,
        def: Def,
        vis: Seen,
    },
    /// An attribute of the compiler.
    Attribute(Ident),
}

/// Where something stands that a macro can take the place of.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Spot {
    Crate,
    Items,
    TraitItems,
    ImplItems,
    ForeignItems,
    Statements,
    Expr,
    /// An expression that `#[cfg]` can take away, such as an argument.
    MaybeExpr,
    /// The `a` of `a.b()`.
    Receiver,
    Type,
    Pattern,
    // No macro can be called here, so an attribute can only be a mark for others.
    Arm,
    FieldValue,
    FieldPattern,
    GenericParam,
    Param,
    Field,
    Variant,
    Predicate,
}

impl Spot {
    /// How an attribute that no one knows is looked up here.
    ///
    /// After `supports_macro_expansion` in `rustc_expand/src/expand.rs` at 6f5af70d5 (MIT or Apache-2.0).
    pub fn attribute(self, is_inner: bool) -> Use {
        match self {
            Spot::Crate | Spot::Items | Spot::TraitItems | Spot::ImplItems | Spot::ForeignItems => Use::Attribute,
            Spot::Statements | Spot::Expr | Spot::MaybeExpr | Spot::Receiver | Spot::Type | Spot::Pattern
                if !is_inner =>
            {
                Use::Attribute
            }
            _ => Use::Mark,
        }
    }

    /// How the result of a macro with rules is read here.
    pub fn slot(self) -> Option<Slot> {
        Some(match self {
            Spot::Items | Spot::Crate => Slot::Items,
            Spot::TraitItems => Slot::TraitItems,
            Spot::ImplItems => Slot::ImplItems,
            Spot::ForeignItems => Slot::ForeignItems,
            Spot::Statements => Slot::Statements,
            Spot::Expr | Spot::MaybeExpr | Spot::Receiver => Slot::Expr,
            Spot::Type => Slot::Type,
            Spot::Pattern => Slot::Pattern,
            _ => return None,
        })
    }
}

/// What a call takes.
#[derive(Clone, Debug)]
pub enum Called {
    /// `a!(…)`, with the bracket that opens.
    Bang { group: u32 },
    /// An attribute on this node, by the number of its text and the first token of its path. `derives` are the paths in the
    /// `#[derive(…)]` behind it, as a range of [`Piece::paths`].
    Attribute { text: u32, token: u32, node: usize, is_inner: bool, derives: Range<u32> },
    /// One of the paths in `#[derive(…)]`, once it is known what they mean. It takes this node.
    Derive { node: usize },
}

/// A macro call that the walk came upon.
#[derive(Clone, Debug)]
pub struct Call {
    pub what: Called,
    pub spot: Spot,
    /// The path of the macro, a range of [`Piece::idents`].
    pub path: Range<u32>,
    /// Who wrote the start and the end of that path where it stands.
    pub writers: [Context; 2],
    /// Its first token. For a derive, that of the attribute.
    pub first: u32,
    /// The number of the text that its tokens stand in, see [`walk::Input::number`].
    pub input: u32,
    /// Where the files of modules are that it makes.
    pub directory: Arc<Directory>,
    pub is_in_block: bool,
}

impl Call {
    /// How the macro has to be usable.
    pub fn how(&self) -> Use {
        match self.what {
            Called::Bang { .. } => Use::Call,
            Called::Attribute { is_inner, .. } => self.spot.attribute(is_inner),
            Called::Derive { .. } => Use::Derive,
        }
    }
}

/// What became of a node that is not there as it is written, or that says something to what comes behind it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Fate {
    /// A condition took it away.
    Gone,
    /// This call of the piece takes its place.
    Call(u32),
    /// It is a module, and what comes behind it can use its `macro_rules!`.
    Open,
}

/// What a macro of the compiler says that makes a literal, or what an argument of one says.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Value {
    Text(String),
    /// With the type `u32`.
    Number(u32),
    Bool(bool),
    Bytes(Vec<u8>),
    /// The text of this file.
    TextOf(PathBuf),
    /// Its bytes.
    BytesOf(PathBuf),
    /// A text, but nobody knows here what it says.
    Unknown,
    /// The same with a number, such as the line of a call that a procedural macro gave back.
    UnknownNumber,
    /// An argument that is a literal and no text, as `concat!` writes it.
    Literal(String),
    /// An argument that is something else.
    Other,
}

/// What an attribute of the compiler says that changes what an item means to later stages.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Hint {
    /// A word in `#[repr(…)]`, and the number in its brackets.
    Repr(Box<str>, Option<Box<str>>),
    TargetFeature,
    ThreadLocal,
    /// The body of a member of a trait counts only for those who allow a feature.
    UnstableBody,
    /// The body of a function stands in one more block.
    InBlock,
    /// A member of a trait. Each `impl` must have at least one of all that are named so.
    OneOf(Box<str>),
}

/// Something that a piece was made of: what stands in the place of its call, or in the crate.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Grown {
    /// Nodes of a text, one behind the other.
    Nodes {
        text: u32,
        nodes: Range<usize>,
    },
    /// What another call of the piece made.
    Call(u32),
    Value(Value),
    /// What a format says. Its arguments are the nodes behind it.
    Format(Vec<format::Piece>),
    /// `asm!`. The expressions in it are the nodes behind it.
    Assembly,
    /// The value of a `const` or the path of a `sym` in `asm!`.
    Constant {
        text: u32,
        node: usize,
    },
    Symbol {
        text: u32,
        node: usize,
    },
    /// The paths of `#[define_opaque(…)]`, which stands before the item that comes next.
    Opaque {
        text: u32,
        nodes: Vec<usize>,
    },
}

/// A macro that the piece defines.
#[derive(Clone, Debug)]
pub struct Defined {
    pub def: Def,
    /// The number of the text with its rules.
    pub text: u32,
    /// The tokens between its brackets. For `macro a(…) { … }`, everything from the first bracket on.
    pub tokens: Range<u32>,
    pub is_macro_rules: bool,
    pub edition: Edition,
    pub transparency: Transparency,
    /// `#[macro_export(local_inner_macros)]`.
    pub is_local_inside: bool,
    /// Those in `#[allow_internal_unstable(…)]`.
    pub allows: Vec<Name>,
    /// The name of the macro of the compiler that does the work, and the attributes that belong to it.
    pub builtin: Option<(Name, Vec<Name>)>,
}

/// See the head of this module.
#[derive(Default)]
pub struct Piece {
    pub steps: Vec<Step>,
    pub calls: Vec<Call>,
    pub macros: Vec<Defined>,
    pub uses: Vec<Tree>,
    /// Paths and lists of names.
    pub idents: Vec<Ident>,
    /// Ranges of `idents`.
    pub paths: Vec<Range<u32>>,
    /// Who wrote the start and the end of each of them where it stands.
    pub writers: Vec<[Context; 2]>,
    pub fields: Vec<Seen>,
    /// What `cfg` asks for that is unstable, and who wrote it.
    pub gates: Vec<(Gate, Context)>,
    /// Who wrote the start and the end of something that has one place, if they are not the same, and in which text.
    pub mixed: Vec<(u32, [Context; 2])>,
    /// What rustc would complain about. The crate goes to it if there is anything.
    pub wrong: Vec<Wrong>,
    /// How many lifetimes each of its types and traits has, if there are any.
    pub lifetimes: Vec<(Def, u32)>,
    /// By the numbers of the nodes, in their order.
    pub hints: Vec<(u32, Hint)>,
    /// By the numbers of the nodes, see [`walk::Input::first_node`].
    fates: Vec<(u32, Fate)>,
    pub grown: Vec<Grown>,
}

impl Piece {
    /// What a macro made that is a literal and nothing else.
    pub fn of_value(value: Value) -> Piece {
        Piece { grown: vec![Grown::Value(value)], ..Piece::default() }
    }

    pub fn list(&self, range: &Range<u32>) -> &[Ident] {
        &self.idents[range.start as usize..range.end as usize]
    }

    /// Adds the call of a derive, which stands behind the item that it takes. `of` is that of the attribute.
    pub fn add_derive(&mut self, path: &[Ident], writers: [Context; 2], of: &Call) {
        let &Called::Attribute { node, .. } = &of.what else { unreachable!("derives are in an attribute") };
        let first = self.idents.len() as u32;
        self.idents.extend_from_slice(path);
        self.steps.push(Step::ItemCall(self.calls.len() as u32));
        let path = first..self.idents.len() as u32;
        self.grown.push(Grown::Call(self.calls.len() as u32));
        self.calls.push(Call { what: Called::Derive { node }, path, writers, ..of.clone() });
    }

    /// Gives each name another number.
    pub(crate) fn rename(&mut self, new: &mut dyn FnMut(Name) -> Name) {
        fn tree(one: &mut Tree, new: &mut dyn FnMut(Name) -> Name) {
            one.path.iter_mut().for_each(|ident| ident.name = new(ident.name));
            match &mut one.kind {
                TreeKind::Simple(Some(ident)) => ident.name = new(ident.name),
                TreeKind::Simple(None) | TreeKind::Glob(_) => {}
                TreeKind::Nested(all) => all.iter_mut().for_each(|one| tree(one, new)),
            }
        }
        // All fields are listed, so that nobody forgets one that comes later.
        let Piece {
            steps,
            macros,
            uses,
            idents,
            calls: _,
            paths: _,
            writers: _,
            fields: _,
            gates: _,
            mixed: _,
            wrong: _,
            lifetimes: _,
            hints: _,
            fates: _,
            grown: _,
        } = self;
        for step in steps {
            match step {
                Step::Declare { name, .. }
                | Step::Structure { name, .. }
                | Step::OpenModule { name, .. }
                | Step::MacroRules { name, .. }
                | Step::MacroItem { name, .. }
                | Step::ProceduralMacro { name, .. }
                | Step::Attribute(name) => name.name = new(name.name),
                Step::ExternCrate { original, name, .. } => {
                    name.name = new(name.name);
                    *original = original.map(&mut *new);
                }
                Step::ItemCall(_)
                | Step::Call(..)
                | Step::AttributeCall(_)
                | Step::Visibility(_)
                | Step::OpenBlock(..)
                | Step::Close
                | Step::CloseAndKeep
                | Step::Use(..)
                | Step::UsePrelude(_) => {}
            }
        }
        uses.iter_mut().for_each(|one| tree(one, new));
        idents.iter_mut().for_each(|ident| ident.name = new(ident.name));
        for Defined { allows, builtin, .. } in macros {
            allows.iter_mut().for_each(|name| *name = new(*name));
            if let Some((name, helpers)) = builtin {
                *name = new(*name);
                helpers.iter_mut().for_each(|name| *name = new(*name));
            }
        }
    }

    /// What became of the node with this number, if it is not just there.
    pub fn fate(&self, node: u32) -> Option<Fate> {
        let at = self.fates.binary_search_by_key(&node, |&(node, _)| node).ok()?;
        Some(self.fates[at].1)
    }

    /// The same with its path.
    pub fn written(&self, seen: &Seen) -> WrittenVis<'_> {
        match seen {
            Seen::Public => WrittenVis::Public,
            Seen::Inherited => WrittenVis::Inherited,
            Seen::In(path) => WrittenVis::In(self.list(path)),
        }
    }
}

impl<W: World> Names<W> {
    /// Takes in what `expansion` made. Its calls get new expansions, and the first one is returned.
    ///
    /// After `rustc_resolve/src/build_reduced_graph.rs` at 6f5af70d5 (MIT or Apache-2.0).
    pub fn take(&mut self, piece: &Piece, expansion: Expansion) -> Option<Expansion> {
        let calls: Vec<Expansion> = piece.calls.iter().map(|_| self.contexts.add_open()).collect();
        let mut place = self.start(expansion);
        let mut outside: Vec<Place> = Vec::new();
        for step in &piece.steps {
            match step {
                Step::ItemCall(call) => self.item_call(&mut place, calls[*call as usize]),
                Step::Call(call, declares) => self.call(&place, calls[*call as usize], *declares),
                Step::AttributeCall(call) => self.attribute_call(&place, calls[*call as usize]),
                Step::Visibility(vis) => _ = self.visibility(&place, piece.written(vis)),
                &Step::Declare { name, space, def, ref vis } => {
                    let vis = self.visibility(&place, piece.written(vis));
                    self.declare(&place, name, space, def, vis);
                }
                &Step::Structure { name, def, ref vis, is_non_exhaustive, ref constructor } => {
                    let vis = self.visibility(&place, piece.written(vis));
                    let fields = constructor.as_ref().map_or(0..0, |(_, fields)| fields.clone());
                    let fields = &piece.fields[fields.start as usize..fields.end as usize];
                    let fields: Vec<_> = fields.iter().map(|field| piece.written(field)).collect();
                    let constructor = constructor.as_ref().map(|&(def, _)| Constructor { def, fields: &fields });
                    self.structure(&place, name, def, vis, is_non_exhaustive, constructor);
                }
                &Step::OpenModule { name, def, ref vis, context, no_prelude } => {
                    let vis = self.visibility(&place, piece.written(vis));
                    let inside = self.open_module(&place, name, def, vis, context, no_prelude);
                    outside.push(std::mem::replace(&mut place, inside));
                }
                &Step::OpenBlock(context, number) => {
                    let inside = self.open_block(&place, context);
                    self.blocks.insert(number, inside.module);
                    outside.push(std::mem::replace(&mut place, inside));
                }
                Step::Close => place = outside.pop().expect("something was opened"),
                Step::CloseAndKeep => {
                    let inside = place;
                    place = outside.pop().expect("something was opened");
                    self.keep_rules(&mut place, &inside);
                }
                Step::Use(tree, vis) => {
                    let vis = self.visibility(&place, piece.written(vis));
                    self.use_item(&place, &piece.uses[*tree as usize], vis);
                }
                Step::UsePrelude(tree) => self.use_prelude(&place, &piece.uses[*tree as usize]),
                &Step::ExternCrate { original, name, ref vis, ref macros, number } => {
                    let vis = self.visibility(&place, piece.written(vis));
                    let macros = macros.as_ref().map(|names| names.as_ref().map(|names| piece.list(names)));
                    self.extern_crate(&place, original, name, vis, macros, number);
                }
                &Step::MacroRules { name, def, is_exported } => self.macro_rules(&mut place, name, def, is_exported),
                &Step::MacroItem { name, def, ref vis } => {
                    let vis = self.visibility(&place, piece.written(vis));
                    self.macro_item(&place, name, def, vis);
                }
                &Step::ProceduralMacro { name, def, ref vis } => {
                    let vis: Vis = self.visibility(&place, piece.written(vis));
                    self.procedural_macro(&place, name, def, vis);
                }
                Step::Attribute(name) => self.attribute(&place, *name),
            }
        }
        debug_assert!(outside.is_empty(), "everything that was opened is closed");
        self.end(expansion, place);
        calls.first().copied()
    }
}
