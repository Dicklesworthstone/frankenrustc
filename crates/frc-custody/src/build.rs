//! Builds what the borrow checker reads from a function body that is type-checked (plan §11.5).
//!
//! A body comes in as a [`tree::Tree`] and leaves as a [`graph::Built`]. Which actions there are, and in which order, is a
//! decision of `rustc`: this module is a port of `compiler/rustc_mir_build/src/builder/mod.rs` of Rust commit
//! 6f5af70d544a37fcfaffeca6e18b7dd13ba9deaf (MIT or Apache-2.0) and of what it calls, and spike K10 compares the results.
//! Types are numbers here. Whoever knows them answers through [`Types`].

mod expr;
pub mod flaws;
pub mod graph;
mod matches;
pub mod promote;
mod regions;
mod scopes;
pub mod tree;

use crate::body::{Constant, Local, Operand, Pointer, Step, Ty};

use expr::{Base, Open, whole};
use graph::{Built, Exit, Graph, NONE};
use regions::{Regions, Scope};
use scopes::Scopes;
use tree::{Node, PatKind, Tree};

/// Whether arithmetic on a type can overflow.
#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub enum Number {
    Signed,
    Unsigned,
    /// It is no integer.
    #[default]
    Other,
}

/// What a type itself says, without a look at any trait.
#[derive(Clone, Copy, Default, Debug)]
pub struct Type {
    /// An `impl Trait` that may stand for any type.
    pub is_opaque: bool,
    /// An enum whose value may be another variant than the one in a pattern.
    pub has_variants: bool,
    pub number: Number,
    pub pointer: Option<Pointer>,
}

/// The length of an array.
#[derive(Clone, Copy, Debug)]
pub struct Length {
    pub constant: Constant,
    /// Unknown if it depends on a parameter.
    pub number: Option<u64>,
}

/// Three values of an integer type. The last two count only if it has a sign.
#[derive(Clone, Copy, Debug)]
pub struct Limits {
    pub zero: Constant,
    pub minus_one: Constant,
    pub least: Constant,
}

/// What it takes to check the amount of a shift.
#[derive(Clone, Copy, Debug)]
pub struct Shift {
    /// The type of the amount without a sign, if it has one.
    pub unsigned: Option<Ty>,
    /// How many bits the shifted value has, as a value of the type without a sign.
    pub bits: Constant,
}

/// Types and constants that every body needs. The kinds are those of [`crate::body::Cast`].
#[derive(Clone, Copy, Debug)]
pub struct Common {
    pub unit: Ty,
    pub never: Ty,
    pub bool: Ty,
    pub usize: Ty,
    pub i32: Ty,
    /// `*const u8`.
    pub byte_pointer: Ty,
    pub unit_value: Constant,
    pub yes: Constant,
    pub no: Constant,
    pub int_to_int: u8,
    pub pointer_to_pointer: u8,
    pub transmute: u8,
    /// From an array to a slice, for instance.
    pub unsize: u8,
}

/// Knows the types that the numbers stand for.
pub trait Types {
    fn of(&mut self, ty: Ty) -> Type;
    fn needs_drop(&mut self, ty: Ty) -> bool;
    fn is_copy(&mut self, ty: Ty) -> bool;
    /// Whether a coroutine may have to wait until a value of this type is dropped. That is so for other coroutines, and for
    /// types with an `AsyncDrop`. Asked only in coroutines.
    fn can_wait(&mut self, ty: Ty) -> bool;
    /// Asked only about arguments, and only if [`tree::Tree::has_unsized_arguments`].
    fn is_sized(&mut self, ty: Ty) -> bool;
    fn common(&mut self) -> Common;
    /// `&T`.
    fn reference(&mut self, ty: Ty) -> Ty;
    /// `*const T`.
    fn pointer(&mut self, ty: Ty) -> Ty;
    /// `(T, bool)`.
    fn flagged(&mut self, ty: Ty) -> Ty;
    /// What a reference, raw pointer or `Box` points to.
    fn behind(&mut self, ty: Ty) -> Ty;
    /// Of an array or slice.
    fn element(&mut self, ty: Ty) -> Ty;
    /// Nothing for slices.
    fn length(&mut self, ty: Ty) -> Option<Length>;
    /// The number type of which this one has only some of the values, as the field inside of a `NonZero` does.
    fn unlimited(&mut self, ty: Ty) -> Option<Ty>;
    fn limits(&mut self, ty: Ty) -> Limits;
    fn shift(&mut self, value: Ty, amount: Ty) -> Shift;
    fn usize(&mut self, number: u64) -> Constant;
    /// The type of the discriminant of an enum.
    fn discriminant(&mut self, ty: Ty) -> Ty;
    /// Its bits, for one of the variants.
    fn discriminant_of(&mut self, ty: Ty, variant: u32) -> u128;
    /// Whether the code around the body can have a value of this type.
    fn can_exist(&mut self, ty: Ty) -> bool;
    /// `==` for `str`.
    fn str_equal(&mut self) -> Constant;
    /// `raw_eq` for an array type.
    fn array_equal(&mut self, ty: Ty) -> Constant;
    /// `compare_bytes`.
    fn compare_bytes(&mut self) -> Constant;
}

/// What stands for a variable of the program.
#[derive(Clone, Copy, Debug)]
struct Name {
    local: Local,
    /// A reference to its value, for the guard of the arm that declares it.
    guard: Option<Local>,
    is_in_guard: bool,
    /// Where it ends.
    scope: Scope,
}

/// Memory for building bodies, one after the other.
#[derive(Default)]
pub struct Room {
    graph: Graph,
    regions: Regions,
    scopes: Scopes,
    matching: matches::Room,
    path: Vec<Step>,
    names: Vec<Option<Name>>,
    pending: Vec<Operand>,
    pending_fields: Vec<(u32, Operand)>,
    temps: Vec<(Node, Local)>,
    fakes: Vec<Local>,
}

struct Builder<'t, T> {
    tree: &'t Tree,
    types: &'t mut T,
    common: Common,
    graph: &'t mut Graph,
    regions: &'t mut Regions,
    scopes: &'t mut Scopes,
    matching: &'t mut matches::Room,
    /// The steps of all open places, the innermost last.
    path: &'t mut Vec<Step>,
    /// Variables without a name here belong to a function around this closure.
    names: &'t mut Vec<Option<Name>>,
    /// Operands that are evaluated and not used yet.
    pending: &'t mut Vec<Operand>,
    pending_fields: &'t mut Vec<(u32, Operand)>,
    /// What [`Builder::shared_temps`] is about.
    temps: &'t mut Vec<(Node, Local)>,
    /// Borrows that keep slices as they are until an index is used.
    fakes: &'t mut Vec<Local>,
    /// Temporaries that end with this guard are the same for all alternatives of its arm.
    shared_temps: Option<Scope>,
    unit: Option<Local>,
}

impl Room {
    /// Builds a body.
    pub fn build(&mut self, tree: &Tree, types: &mut impl Types, out: &mut Built) {
        let Room { graph, regions, scopes, matching, path, names, pending, pending_fields, temps, fakes } = self;
        graph.clear();
        regions.find(tree);
        scopes.clear(tree.is_coroutine);
        matching.clear();
        path.clear();
        names.clear();
        names.resize(tree.vars as usize, None);
        pending.clear();
        pending_fields.clear();
        temps.clear();
        fakes.clear();
        let common = types.common();
        let (shared_temps, unit) = (None, None);
        #[rustfmt::skip]
        let mut builder = Builder {
            tree, types, common, graph, regions, scopes, matching, path, names, pending, pending_fields, temps, fakes,
            shared_temps, unit,
        };
        builder.body();
        let arguments = if tree.is_function { tree.parameters.len() as u32 } else { 0 };
        graph.finish(arguments, |ty| types.can_exist(ty), out);
    }
}

impl<T: Types> Builder<'_, T> {
    /// At the end of a scope, the value of a variable is dropped, if its type needs that.
    fn end_value(&mut self, scope: Scope, local: Local, ty: Ty) {
        if self.types.needs_drop(ty) {
            let can_wait = self.tree.is_coroutine && self.types.can_wait(ty);
            self.scopes.end_value(scope, local, can_wait);
        }
    }

    fn body(&mut self) {
        let tree = self.tree;
        let to = (whole(Local(0)), tree.result);
        let mut at = self.graph.block();
        self.graph.local(tree.result, true);
        if !tree.is_function {
            self.into(&mut at, to, Node::of(tree.value));
            self.graph.end(at, Exit::Return);
            self.scopes.finish(self.graph);
            return;
        }
        self.scopes.push(Scope::CALL);
        self.scopes.enter_target(to, false);
        self.scopes.push(Scope::ARGUMENTS);
        for parameter in &tree.parameters {
            self.graph.local(parameter.ty, true);
        }
        for (number, parameter) in (1..).zip(&tree.parameters) {
            let local = Local(number);
            self.end_value(Scope::ARGUMENTS, local, parameter.ty);
            let Some(id) = parameter.pat else { continue };
            if let PatKind::Bind { var, is_mutable, by_reference: None, inner: None, .. } = tree.pat(id).kind {
                self.graph.locals[number as usize].is_mutable = is_mutable;
                let scope = Scope::ARGUMENTS;
                self.names[var.index()] = Some(Name { local, guard: None, is_in_guard: false, scope });
            } else {
                self.declare(id, Scope::ARGUMENTS, false);
                let on = Open { base: Base::Local(local), first: self.path.len() };
                self.place_into_pattern(&mut at, id, on);
            }
        }
        self.into(&mut at, to, Node::of(tree.value));
        self.scopes.pop(self.graph, Scope::ARGUMENTS, &mut at);
        let at = self.scopes.leave_target(self.graph, at, NONE);
        self.graph.end(at, Exit::Return);
        self.scopes.finish(self.graph);
    }
}
