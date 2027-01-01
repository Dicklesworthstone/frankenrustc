//! What names mean in signatures and bodies (plan §9.11).
//!
//! After [`Names::finish`], the caller walks over the crate once more. It says where a scope starts and ends and what is
//! bound there: variables, labels, generic parameters, `Self`. A path starts with one of these, or with something that the
//! module knows. rustc keeps a table for each scope and looks through all of them, from the inside to the outside. Here
//! each name has a chain of what it is bound to now, so that most lookups are done after one step. What a name means in the
//! module is found only once.
//!
//! The rules are those of `rustc_resolve/src/late.rs` and `rustc_resolve/src/ident.rs` at 6f5af70d5 (MIT or Apache-2.0).

use std::collections::HashMap;

use super::lookup::{Check, How, Miss, Path, Range};
use super::traits::Traits;
use super::{
    DeclId, Def, DefKind, Expansion, Home, Ident, ModuleId, ModuleKind, Name, Names, Place, Rules, RulesId, Space,
    What, Within, World,
};
use crate::hygiene::Context;

/// A part of the crate where other names count than around it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Scope {
    /// A place for names and nothing else, such as an arm of a `match`.
    Plain,
    /// A block, with its module if it has items.
    Block(Option<ModuleId>),
    Module(ModuleId),
    /// What comes after a macro that is defined in a block. A name that the macro writes means what it meant before.
    /// This is the number of the macro.
    Rules(u32),
    /// A function or closure. No label goes through it.
    Function,
    /// An item. It sees no variables and no parameters from outside.
    Item,
    /// A member of an `impl` or trait. It sees no variables from outside.
    Member,
    /// A constant. It sees no variables, and generic parameters only if they are allowed there: `[constants, types]`.
    Constant {
        sees: [bool; 2],
        /// Whether it is an item of its own.
        is_item: bool,
    },
    /// The type of a constant parameter. It sees no parameters, and `Self` only with a feature.
    ParamType {
        sees_self: bool,
    },
    /// Around the default of a parameter, or the type of a constant one. The parameters bound here come later, so it must
    /// not use them.
    TooEarly {
        is_default: bool,
    },
    /// `sym` in `asm!`. It sees no variables.
    Symbol,
}

impl Scope {
    /// Whether generic parameters are bound here, and not variables. That decides which calls count in a name.
    fn has_params(self) -> bool {
        matches!(self, Scope::Item | Scope::Member | Scope::ParamType { .. } | Scope::TooEarly { .. })
    }

    /// Whether something from outside may not be used in it.
    fn is_limit(self) -> bool {
        matches!(self, Scope::Item | Scope::Member | Scope::Symbol)
            || matches!(self, Scope::Constant { .. } | Scope::ParamType { .. })
    }
}

/// What a path is used as, which decides what it may stand for.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PathUse {
    Type,
    /// In `impl a for b`.
    Trait,
    /// In a bound, where it may also be the alias of a trait.
    Bound,
    Value,
    /// `a` as a pattern.
    Pattern,
    /// `a(…)` as a pattern.
    TuplePattern,
    /// `a { … }`.
    Struct,
    /// `a::b` in `<c as a>::b`.
    Member(Space),
    /// In `use<…>`.
    Captured(Space),
    /// In `#[define_opaque(…)]`.
    Opaque,
    /// What another crate may define: `#[eii]`.
    External,
    /// The macro that belongs to it.
    Macro,
    /// In `impl(in …)` and `mut(in …)`.
    Module,
}

impl PathUse {
    fn space(self) -> Space {
        match self {
            PathUse::Type | PathUse::Trait | PathUse::Bound | PathUse::Struct => Space::Types,
            PathUse::Opaque | PathUse::Module => Space::Types,
            PathUse::Value | PathUse::Pattern | PathUse::TuplePattern | PathUse::External => Space::Values,
            PathUse::Macro => Space::Macros,
            PathUse::Member(space) | PathUse::Captured(space) => space,
        }
    }

    /// Whether names at the end may be left to be found by their type.
    fn may_leave_names(self) -> bool {
        use PathUse::*;
        matches!(self, Type | Value | Pattern | TuplePattern | Struct)
    }

    fn accepts(self, kind: DefKind) -> bool {
        use DefKind::*;
        match self {
            PathUse::Type => kind.is_type(),
            PathUse::Trait => kind == Trait,
            PathUse::Bound => matches!(kind, Trait | TraitAlias),
            PathUse::Value => {
                matches!(kind, UnitConstructor | TupleConstructor | Constant | Static | Function | Local)
                    || matches!(kind, MemberFunction | MemberConstant | ConstantParam | SelfConstructor)
            }
            PathUse::Pattern => matches!(kind, UnitConstructor | SelfConstructor | Constant | MemberConstant),
            PathUse::TuplePattern => matches!(kind, TupleConstructor | SelfConstructor),
            PathUse::Struct => matches!(kind, Struct | Union | Variant | Alias | MemberType | SelfParam | SelfType),
            PathUse::Member(Space::Values) => matches!(kind, MemberConstant | MemberFunction),
            PathUse::Member(_) => kind == MemberType,
            PathUse::Captured(Space::Values) => kind == ConstantParam,
            PathUse::Captured(_) => matches!(kind, TypeParam | SelfParam | SelfType),
            PathUse::Opaque => matches!(kind, Struct | Union | Enum | Alias | MemberType | SelfType),
            PathUse::External => {
                matches!(kind, Function | MemberFunction | UnitConstructor | TupleConstructor | Static)
            }
            PathUse::Macro => matches!(kind, Macro(_)),
            PathUse::Module => kind == Module,
        }
    }

    /// The error if it stands for something else, or for nothing.
    fn error(self, is_something: bool) -> What {
        What::Error(match (self, is_something) {
            (PathUse::Trait | PathUse::Bound, true) => 404,
            (PathUse::Trait | PathUse::Bound, false) => 405,
            (PathUse::Type | PathUse::Opaque, true) => 573,
            (PathUse::Type | PathUse::Opaque | PathUse::Value | PathUse::External, false) => 425,
            (PathUse::Macro, _) => 425,
            (PathUse::Struct, true) => 574,
            (PathUse::Struct, false) => 422,
            (PathUse::Value | PathUse::External, true) => 423,
            (PathUse::Pattern | PathUse::TuplePattern, true) => 532,
            (PathUse::Pattern | PathUse::TuplePattern, false) => 531,
            (PathUse::Member(_), true) => 575,
            (PathUse::Member(_), false) => 576,
            (PathUse::Captured(_), true) => 799,
            (PathUse::Captured(_), false) => 800,
            (PathUse::Module, true) => 577,
            (PathUse::Module, false) => 433,
        })
    }
}

/// What a path stands for.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Resolved {
    pub def: Def,
    /// How many names at its end are found later, by the type of what is before them.
    pub left: u32,
}

impl Resolved {
    const ERROR: Resolved = Resolved { def: Def::ERROR, left: 0 };
}

const CHECK: Check = Check { says_private: true, import: None, is_late: true };

/// No binding, or nothing seen yet.
const NONE: u32 = u32::MAX;

/// Labels have a chain of their own, next to those of [`Space::Types`] and [`Space::Values`].
const LABELS: usize = 2;

struct Binding {
    context: Context,
    def: Def,
    name: Name,
    chain: u8,
    /// The scope that it is in.
    scope: u32,
    /// The binding of the same name around it.
    outer: u32,
}

/// What a name meant in a module when it was looked up last.
#[derive(Clone, Copy)]
struct Known {
    module: u32,
    context: Context,
    decl: u32,
}

/// All about a name in one place.
#[derive(Clone, Copy)]
struct OfName {
    /// The innermost binding in each chain.
    inner: [u32; 3],
    /// In the module: as a type, as a value, and as a value that may turn out to be the name of a new variable.
    known: [Known; 3],
}

impl OfName {
    const NOTHING: OfName =
        OfName { inner: [NONE; 3], known: [Known { module: NONE, context: Context::ROOT, decl: NONE }; 3] };
}

/// The first name of a path.
#[derive(Clone, Copy)]
enum First {
    /// Bound in a scope.
    Bound(u32),
    /// Known to a block or to the module.
    Declared(DeclId),
}

/// A name that a pattern binds as soon as the pattern ends.
struct Coming {
    ident: Ident,
    context: Context,
    mode: u8,
    def: Def,
}

/// A part of a pattern, for the names that it binds.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Part {
    /// All of it, or all parameters of a function.
    Whole,
    /// `a | b`. All alternatives bind the same names.
    Alternatives,
    Alternative,
}

/// A walk over signatures and bodies.
pub struct Scopes<'a, W> {
    pub names: &'a mut Names<W>,
    /// With the number of bindings before it.
    scopes: Vec<(Scope, u32)>,
    bindings: Vec<Binding>,
    of_names: Vec<OfName>,
    /// The scopes with [`Scope::is_limit`], those of blocks with items, those behind macros, and those of modules.
    limits: Vec<u32>,
    blocks: Vec<(u32, ModuleId)>,
    rules: Vec<(u32, u32)>,
    modules: Vec<(u32, ModuleId)>,
    coming: Vec<Coming>,
    /// The parts that are open, each with its first name in `coming`.
    parts: Vec<(Part, u32)>,
    /// The `impl`s that are open: the trait, if there is one, and its first member in `members`.
    pub(super) impls: Vec<(Option<Def>, u32)>,
    members: Vec<Def>,
    /// The number of the last `macro_rules!` that counts here.
    last_macro: Option<u32>,
    /// What [`World::constant_inputs`] said.
    constant_inputs: HashMap<Def, Vec<u32>>,
    pub(super) traits: Traits,
}

impl<'a, W: World> Scopes<'a, W> {
    /// Starts in the root of the crate.
    pub fn new(names: &'a mut Names<W>) -> Scopes<'a, W> {
        let mut scopes = Scopes {
            names,
            scopes: Vec::new(),
            bindings: Vec::new(),
            of_names: Vec::new(),
            limits: Vec::new(),
            blocks: Vec::new(),
            rules: Vec::new(),
            modules: Vec::new(),
            coming: Vec::new(),
            parts: Vec::new(),
            impls: Vec::new(),
            members: Vec::new(),
            last_macro: None,
            constant_inputs: HashMap::new(),
            traits: Traits::default(),
        };
        scopes.open(Scope::Module(ModuleId::ROOT));
        scopes
    }

    pub fn open(&mut self, scope: Scope) {
        let at = self.scopes.len() as u32;
        if scope.is_limit() {
            self.limits.push(at);
        }
        match scope {
            Scope::Block(Some(module)) => self.blocks.push((at, module)),
            Scope::Module(module) => self.modules.push((at, module)),
            Scope::Rules(number) => self.rules.push((at, number)),
            _ => {}
        }
        self.scopes.push((scope, self.bindings.len() as u32));
    }

    pub fn close(&mut self) {
        let (scope, bindings) = self.scopes.pop().expect("only what was opened is closed");
        if scope.is_limit() {
            self.limits.pop();
        }
        match scope {
            Scope::Block(Some(_)) => drop(self.blocks.pop()),
            Scope::Module(_) => drop(self.modules.pop()),
            Scope::Rules(_) => drop(self.rules.pop()),
            _ => {}
        }
        for binding in self.bindings.drain(bindings as usize..).rev() {
            self.of_names[binding.name.0 as usize].inner[binding.chain as usize] = binding.outer;
        }
    }

    fn of_name(&mut self, name: Name) -> &mut OfName {
        let at = name.0 as usize;
        if self.of_names.len() <= at {
            self.of_names.resize((at + 1).next_power_of_two(), OfName::NOTHING);
        }
        &mut self.of_names[at]
    }

    fn bind(&mut self, chain: usize, name: Name, context: Context, def: Def) {
        let (at, scope) = (self.bindings.len() as u32, self.scopes.len() as u32 - 1);
        let outer = std::mem::replace(&mut self.of_name(name).inner[chain], at);
        self.bindings.push(Binding { context, def, name, chain: chain as u8, scope, outer });
    }

    fn fault(&mut self, number: u16, name: Name) {
        self.names.fault(What::Error(number), name);
    }

    /// A type or constant as a generic parameter. The result is what the name means from here on.
    pub fn param(&mut self, name: Ident, is_type: bool, def: Def) -> Def {
        let context = self.names.contexts.hygiene.of_macros(name.context);
        let is_block = |scope: &(Scope, u32)| matches!(scope.0, Scope::Block(_) | Scope::Module(_));
        let around = self.scopes.iter().rposition(is_block).map_or(0, |at| at as u32);
        let of_name = *self.of_name(name.name);
        // Types and constants must differ from each other too.
        let is_known = of_name.inner[..LABELS].iter().any(|&inner| {
            let mut next = inner;
            while let Some(binding) = self.bindings.get(next as usize)
                && binding.scope > around
            {
                if binding.context == context {
                    return true;
                }
                next = binding.outer;
            }
            false
        });
        let def = if is_known { Def::ERROR } else { def };
        if is_known {
            self.fault(403, name.name);
        }
        self.bind(usize::from(!is_type), name.name, context, def);
        def
    }

    /// A parameter that is only known later, in a [`Scope::TooEarly`].
    pub fn too_early(&mut self, name: Name, is_type: bool) {
        self.bind(usize::from(!is_type), name, Context::ROOT, Def::ERROR);
    }

    /// `Self` as a type, or as the constructor of the type of an `impl`.
    pub fn own_type(&mut self, def: Def) {
        let chain = usize::from(def.kind == DefKind::SelfConstructor);
        self.bind(chain, Name::SELF_TYPE, Context::ROOT, def);
    }

    /// `'a: loop {}`, in a scope of its own.
    pub fn label(&mut self, name: Ident, number: u32) {
        let context = self.names.contexts.hygiene.of_macro_rules(name.context);
        self.bind(LABELS, name.name, context, Def { kind: DefKind::Local, number });
    }

    /// The number of the label in `break 'a`.
    pub fn find_label(&mut self, name: Ident) -> Option<u32> {
        let mut context = self.names.contexts.hygiene.of_macro_rules(name.context);
        let mut rules = self.rules.len();
        let mut next = self.of_name(name.name).inner[LABELS];
        while let Some(binding) = self.bindings.get(next as usize) {
            self.leave_rules(&mut rules, binding.scope, &mut context);
            if binding.context == context {
                let mut inside = self.scopes[binding.scope as usize + 1..].iter();
                if inside.any(|(scope, _)| matches!(scope, Scope::Function | Scope::Constant { .. })) {
                    self.fault(767, name.name);
                    return None;
                }
                return Some(binding.def.number);
            }
            next = binding.outer;
        }
        self.fault(426, name.name);
        None
    }

    /// Goes outwards over macros that are defined in blocks, down to `scope`. A name that such a macro wrote is now one from
    /// before it.
    fn leave_rules(&self, rules: &mut usize, scope: u32, context: &mut Context) {
        while let Some(&(at, number)) = self.rules[..*rules].last()
            && at > scope
        {
            *rules -= 1;
            if self.writer(*context) == Some(number) {
                self.names.contexts.take_last(context);
            }
        }
    }

    /// The number of the macro that wrote a name.
    fn writer(&self, mut context: Context) -> Option<u32> {
        while context != Context::ROOT {
            let last = self.names.contexts.take_last(&mut context);
            if let Home::Macro(def) = self.names.contexts.origin(last).home {
                return Some(def.number);
            }
        }
        None
    }

    pub(super) fn place(&self) -> Place {
        let &(outer, module) = self.modules.last().expect("the root is always open");
        let module = self.blocks.last().filter(|block| block.0 > outer).map_or(module, |block| block.1);
        Place { module, expansion: Expansion::ROOT, rules: RulesId(0) }
    }

    /// What a name alone stands for, if it is no word like `crate`. `says` is false for a name that may also be new: then
    /// nothing is wrong with one that has two meanings.
    fn first(&mut self, name: Ident, space: Space, says: bool, but_not: Option<DeclId>) -> Option<First> {
        let hygiene = &self.names.contexts.hygiene;
        let of_macros = hygiene.of_macros(name.context);
        let (mut context, of_params) = match space {
            _ if name.name == Name::SELF_TYPE => (Context::ROOT, Context::ROOT),
            Space::Types => (of_macros, of_macros),
            _ => (hygiene.of_macro_rules(name.context), of_macros),
        };
        let how = How { check: says.then_some(CHECK), but_not, ..How::default() };
        let &(outer, module) = self.modules.last().expect("the root is always open");
        let of_name = *self.of_name(name.name);
        let mut next = of_name.inner[space as usize];
        let mut blocks = self.blocks.len();
        let mut rules = if space == Space::Values { self.rules.len() } else { 0 };
        loop {
            let binding = self.bindings.get(next as usize).filter(|binding| binding.scope > outer);
            let scope = binding.map_or(outer, |binding| binding.scope);
            // An item of a block further inside hides it.
            while let Some(&(at, module)) = self.blocks[..blocks].last()
                && at > scope
            {
                blocks -= 1;
                self.leave_rules(&mut rules, at, &mut context);
                let (name, place) = (Ident { context, ..name }, self.place());
                if let Ok(decl) = self.names.find(name, Range::Module(space, module), &place, how) {
                    return Some(First::Declared(decl));
                }
            }
            let Some(binding) = self.bindings.get(next as usize).filter(|binding| binding.scope > outer) else { break };
            self.leave_rules(&mut rules, scope, &mut context);
            let wanted = if self.scopes[scope as usize].0.has_params() { of_params } else { context };
            if binding.context == wanted {
                return Some(First::Bound(next));
            }
            next = binding.outer;
        }
        let which = match (space, says) {
            (Space::Types, true) => Some(0),
            (Space::Values, true) => Some(1),
            (Space::Values, false) if but_not.is_none() => Some(2),
            _ => None,
        };
        if let Some(which) = which
            && let known = of_name.known[which]
            && (known.module, known.context) == (module.0, name.context)
        {
            return (known.decl != NONE).then_some(First::Declared(DeclId(known.decl)));
        }
        let place = Place { module, expansion: Expansion::ROOT, rules: RulesId(0) };
        let complaints = |names: &Names<W>| (names.faults.len(), names.lints.len());
        let before = complaints(self.names);
        let found = self.names.find(name, Range::All(space), &place, how).ok();
        // Whoever uses the name again has to complain again, whatever came in between.
        if let Some(which) = which
            && before == complaints(self.names)
        {
            let decl = found.map_or(NONE, |decl| decl.0);
            self.of_name(name.name).known[which] = Known { module: module.0, context: name.context, decl };
        }
        found.map(First::Declared)
    }

    /// The definition of a binding if it may be used here, and otherwise the number of the error.
    fn allowed(&self, binding: u32, name: Name) -> Result<Def, u16> {
        let &Binding { def, scope, .. } = &self.bindings[binding as usize];
        if let Scope::TooEarly { is_default } = self.scopes[scope as usize].0 {
            return Err(match name {
                _ if !is_default => 0,
                Name::SELF_TYPE => 735,
                _ => 128,
            });
        }
        if self.limits.last().is_none_or(|&last| last <= scope) {
            return Ok(def);
        }
        let first = self.limits.partition_point(|&limit| limit <= scope);
        let mut inside = self.limits[first..].iter().map(|&limit| self.scopes[limit as usize].0);
        let is_self = def.kind == DefKind::SelfType;
        let error = match def.kind {
            DefKind::Local => {
                let mut error = None;
                for scope in inside {
                    error = Some(match scope {
                        // What a constant or `asm!` says comes first.
                        Scope::Item | Scope::Member => 434,
                        Scope::Constant { is_item, .. } if is_item || name != Name::SELF => return Err(435),
                        Scope::ParamType { .. } => return Err(770),
                        _ => return Err(0),
                    });
                }
                error
            }
            DefKind::TypeParam | DefKind::SelfParam | DefKind::SelfType | DefKind::ConstantParam => {
                let which = usize::from(def.kind != DefKind::ConstantParam);
                inside.find_map(|scope| match scope {
                    Scope::Item => Some(401),
                    Scope::Constant { sees, .. } => (!sees[which] && !is_self).then_some(0),
                    Scope::ParamType { sees_self } if is_self => (!sees_self).then_some(0),
                    Scope::ParamType { .. } => Some(770),
                    _ => None,
                })
            }
            _ => None,
        };
        error.map_or(Ok(def), Err)
    }

    /// Looks a path up in one space. It is an error if anything but the last name is missing.
    fn path_in(&mut self, path: &[Ident], space: Space) -> Result<Option<Resolved>, ()> {
        let left = path.len() as u32 - 1;
        let here = if left == 0 { space } else { Space::Types };
        let is_word = here == Space::Types && path[0].name.is_path_word() && path[0].name != Name::SELF_TYPE;
        let first = if is_word {
            None
        } else {
            Some(match self.first(path[0], here, true, None) {
                Some(First::Bound(binding)) => {
                    let def = self.allowed(binding, path[0].name).unwrap_or_else(|number| {
                        self.fault(number, path[0].name);
                        Def::ERROR
                    });
                    return Ok(Some(Resolved { def, left }));
                }
                Some(First::Declared(decl)) => {
                    let def = self.names.decl(decl).def;
                    if left == 0 && !def.has_names() && !matches!(def.kind, DefKind::OpenCrate | DefKind::Tool) {
                        return Ok(Some(Resolved { def, left }));
                    }
                    Ok(decl)
                }
                None => Err(Miss::Nothing),
            })
        };
        let how = How { check: Some(CHECK), ..How::default() };
        let place = self.place();
        let found = self.names.path_from(path, Some(space), &place, how, first);
        let module = match found {
            Path::Module(Within::Module(module)) => Some(self.names.module(module)),
            _ => None,
        };
        // `u8::MAX` means the type, even where there is a module `u8` without a `MAX`.
        let is_missing = matches!(found, Path::Missing { .. });
        if (is_missing || module.is_some_and(|module| module.kind == ModuleKind::Module))
            && (space == Space::Types || left > 0)
            && let Some(def) = self.names.primitive(path[0].name)
        {
            return Ok(Some(Resolved { def, left }));
        }
        match found {
            Path::Def(def, left) => Ok(Some(Resolved { def, left: left as u32 })),
            Path::Missing { is_last: false } => Err(()),
            _ => Ok(module.map(|module| Resolved { def: module.def, left: 0 })),
        }
    }

    /// What a path means here. If it means nothing that can stand here, that is a fault.
    pub fn path(&mut self, path: &[Ident], how: PathUse) -> Resolved {
        let space = how.space();
        if space == Space::Macros {
            let found = self.macro_at(path);
            return self.judge(path, how, Ok(found));
        }
        let is_done = |found: &Resolved| found.left == 0 || how.may_leave_names();
        let mut found = self.path_in(path, space);
        // Only the error depends on what there is in another space.
        if let Ok(mut first) = found
            && !first.as_ref().is_some_and(is_done)
        {
            for other in [Space::Types, Space::Values].into_iter().filter(|&other| other != space) {
                let Ok(other) = self.path_in(path, other) else {
                    found = Err(());
                    break;
                };
                if other.as_ref().is_some_and(is_done) {
                    found = Ok(other);
                    break;
                }
                first = first.or(other);
                found = Ok(first);
            }
            if let Ok(first) = &mut found
                && !first.as_ref().is_some_and(is_done)
            {
                *first = self.macro_at(path).or(*first);
            }
        }
        self.judge(path, how, found)
    }

    fn macro_at(&mut self, path: &[Ident]) -> Option<Resolved> {
        let names = &self.names;
        let is_last = |rules: &Rules| match *rules {
            Rules::Macro { decl, .. } => Some(names.decl(decl).def.number) == self.last_macro,
            _ => false,
        };
        // This is only for programs with errors, so it may take long.
        let rules = names.rules.iter().position(is_last).unwrap_or(0);
        let place = Place { rules: RulesId(rules as u32), ..self.place() };
        match self.names.path(path, Some(Space::Macros), &place, How::default()) {
            Path::Def(def, 0) => Some(Resolved { def, left: 0 }),
            _ => None,
        }
    }

    /// Which arguments of a call to `found` have to be constants. Each stands in a [`Scope::Constant`].
    pub fn constant_inputs(&mut self, found: Resolved) -> &[u32] {
        if found.def.kind != DefKind::Function {
            return &[];
        }
        self.constant_inputs.entry(found.def).or_insert_with(|| self.names.world.constant_inputs(found.def))
    }

    /// Says which `macro_rules!` was the last one before what comes now. Only errors depend on it.
    pub fn last_macro(&mut self, number: Option<u32>) {
        self.last_macro = number;
    }

    /// The type of `self` without a type. If there is no `Self`, the parser has said that already.
    pub fn implicit_self(&mut self) -> Resolved {
        let name = Ident { name: Name::SELF_TYPE, context: Context::ROOT };
        if self.first(name, Space::Types, true, None).is_none() {
            return Resolved::ERROR;
        }
        self.path(&[name], PathUse::Type)
    }

    fn judge(&mut self, path: &[Ident], how: PathUse, found: Result<Option<Resolved>, ()>) -> Resolved {
        let name = path.last().expect("a path has a name").name;
        let is_alone = path.len() == 1;
        let what = match found {
            // There is a fault already.
            Ok(Some(Resolved { def: Def::ERROR, .. })) => return Resolved::ERROR,
            Ok(Some(found)) if found.left == 0 && how.accepts(found.def.kind) => return found,
            Ok(Some(found)) if found.left > 0 && how.may_leave_names() => return found,
            Err(()) => What::Error(433),
            Ok(_) if is_alone && name == Name::SELF_TYPE && how.space() == Space::Types => What::Error(411),
            Ok(_) if is_alone && name == Name::SELF && how.space() == Space::Values => What::Error(424),
            Ok(Some(Resolved { left: 0, .. })) => how.error(true),
            Ok(_) => how.error(false),
        };
        if !self.names.failed_glob {
            self.names.fault(what, name);
        }
        Resolved::ERROR
    }

    /// `<a as b>::c::d`, where `b` has `of_trait` names. If that is 0, it is `<a>::c::d`.
    pub fn path_of_type(&mut self, path: &[Ident], of_trait: usize, how: PathUse) -> Resolved {
        if of_trait == 0 {
            return Resolved { def: self.names.def_of(ModuleId::ROOT), left: path.len() as u32 };
        }
        if self.path(&path[..of_trait], PathUse::Trait).def == Def::ERROR {
            return Resolved::ERROR;
        }
        let behind = path.len() - of_trait - 1;
        let space = if behind == 0 { how.space() } else { Space::Types };
        let Resolved { def, left } = self.path(&path[..=of_trait], PathUse::Member(space));
        self.judge(path, how, Ok(Some(Resolved { def, left: left + behind as u32 })))
    }

    /// A single name as a generic argument. That can be a type or a constant.
    pub fn argument(&mut self, name: Ident) -> Resolved {
        if self.is_constant(name) {
            self.open(Scope::Constant { sees: [true; 2], is_item: false });
            let found = self.path(&[name], PathUse::Value);
            self.close();
            found
        } else {
            self.path(&[name], PathUse::Type)
        }
    }

    /// A name in `use<…>`.
    pub fn captured(&mut self, name: Ident) -> Resolved {
        let space = if self.is_constant(name) { Space::Values } else { Space::Types };
        self.path(&[name], PathUse::Captured(space))
    }

    fn is_constant(&mut self, name: Ident) -> bool {
        self.first(name, Space::Types, true, None).is_none() && self.first(name, Space::Values, true, None).is_some()
    }

    /// The first name of an import. It must not be that of a variable or parameter that can be seen there.
    pub fn import(&mut self, name: Ident, spaces: &[Space]) {
        for &space in spaces {
            if self.of_name(name.name).inner[space as usize] == NONE {
                continue;
            }
            let mut found = self.first(name, space, false, None);
            if let Some(First::Declared(decl)) = found {
                // That may be the import itself.
                found = self.first(name, space, false, Some(decl));
            }
            if let Some(First::Bound(_)) = found {
                self.fault(0, name.name);
            }
        }
    }

    /// Starts a pattern, or the parameters of a function. The names in it can be seen after [`Scopes::end_pattern`].
    pub fn start_pattern(&mut self) {
        self.parts.push((Part::Whole, self.coming.len() as u32));
    }

    /// Starts `a | b`.
    pub fn start_alternatives(&mut self) {
        self.parts.push((Part::Alternatives, self.coming.len() as u32));
    }

    /// Starts one of the alternatives.
    pub fn start_alternative(&mut self) {
        self.parts.push((Part::Alternative, self.coming.len() as u32));
    }

    /// Ends one of the alternatives. All must bind the same names, except those with a `!` (`is_never`), which match nothing.
    /// `first` is what this returned for the alternative before, and `None` if there is none.
    pub fn end_alternative(&mut self, first: Option<(usize, usize)>, is_never: bool) -> Option<(usize, usize)> {
        let start = self.parts.pop().expect("only what was started is ended").1 as usize;
        let end = self.coming.len();
        if is_never {
            return first;
        }
        let Some(first) = first else { return Some((start, end)) };
        let (first_names, names) = (&self.coming[first.0..first.1], &self.coming[start..end]);
        let mut faults = Vec::new();
        for (some, others) in [(first_names, names), (names, first_names)] {
            for name in some {
                match others.iter().find(|other| other.ident == name.ident) {
                    None => faults.push((408, name.ident.name)),
                    Some(other) if other.mode != name.mode => faults.push((409, name.ident.name)),
                    Some(_) => {}
                }
            }
        }
        for (number, name) in faults {
            self.fault(number, name);
        }
        Some(first)
    }

    /// Ends `a | b`.
    pub fn end_alternatives(&mut self) {
        self.parts.pop();
    }

    /// Opens a scope for `b` in `(a if b)`. It sees the names of `a`, which was started as an alternative.
    pub fn open_guard(&mut self) {
        self.open(Scope::Plain);
        let start = self.parts.last().expect("a guard comes after a pattern").1;
        self.bind_coming(start as usize);
    }

    /// A name in a pattern, which is new, or that of a constant. `is_plain` says that it stands there without `ref`, `mut`
    /// or `@`, and `mode` tells the ways to bind it apart. `in_params` is for the parameters of a function.
    pub fn pattern_name(&mut self, name: Ident, is_plain: bool, mode: u8, number: u32, in_params: bool) -> Def {
        let old = match self.first(name, Space::Values, false, None) {
            None => None,
            Some(First::Bound(binding)) => self.allowed(binding, name.name).ok(),
            Some(First::Declared(decl)) => {
                let (def, has_rival) = (self.names.decl(decl).def, self.names.has_rival(decl));
                let is_constant =
                    matches!(def.kind, DefKind::UnitConstructor | DefKind::Constant | DefKind::MemberConstant);
                if is_plain && (is_constant || has_rival) {
                    // Now it counts if it has two meanings.
                    self.first(name, Space::Values, true, None);
                }
                (!is_plain || !has_rival).then_some(def)
            }
        };
        if let Some(def) = old {
            use DefKind::*;
            match def.kind {
                SelfConstructor | UnitConstructor | Constant | MemberConstant | ConstantParam if is_plain => {
                    return def;
                }
                UnitConstructor | TupleConstructor | Constant | MemberConstant | ConstantParam | Static => {
                    self.fault(530, name.name);
                }
                _ => {}
            }
        }
        let context = self.names.contexts.hygiene.of_macro_rules(name.context);
        let mut def = Def { kind: DefKind::Local, number };
        let is_same = |coming: &&Coming| coming.ident.name == name.name && coming.context == context;
        let mut is_twice = false;
        let mut end = self.coming.len();
        // From the inside to the outside. A pattern can stand in an expression in a pattern.
        for &(part, start) in self.parts.iter().rev() {
            match self.coming[start as usize..end].iter().rev().find(is_same) {
                Some(known) if part == Part::Alternatives => def = known.def,
                Some(_) => is_twice = true,
                None => {}
            }
            if part == Part::Whole {
                break;
            }
            end = start as usize;
        }
        if is_twice {
            self.fault(if in_params { 415 } else { 416 }, name.name);
        }
        self.coming.push(Coming { ident: name, context, mode, def });
        def
    }

    /// Ends a pattern. Its names can be seen from here to the end of the scope.
    pub fn end_pattern(&mut self) {
        let start = self.parts.pop().expect("only what was started is ended").1 as usize;
        self.bind_coming(start);
        self.coming.truncate(start);
    }

    /// Ends the pattern of a `let` that stands where none may. The parser has said so. Nobody complains about its names, but
    /// they mean nothing.
    pub fn lose_pattern(&mut self) {
        let start = self.parts.last().expect("only what was started is ended").1 as usize;
        self.coming[start..].iter_mut().for_each(|coming| coming.def = Def::ERROR);
        self.end_pattern();
    }

    fn bind_coming(&mut self, start: usize) {
        for at in start..self.coming.len() {
            let &Coming { ident, context, def, .. } = &self.coming[at];
            self.bind(Space::Values as usize, ident.name, context, def);
        }
    }

    /// Starts the members of `impl a for b`, or of `impl b`.
    pub fn start_members(&mut self, of_trait: Option<Def>) {
        self.impls.push((of_trait.filter(|&def| def != Def::ERROR), self.members.len() as u32));
    }

    /// The member of the trait that a member of an `impl` stands for, if that is one for a trait. `kind` is what it should
    /// be.
    pub fn member(&mut self, name: Ident, kind: DefKind) -> Option<Def> {
        let &(of_trait, start) = self.impls.last().expect("members stand in an `impl`");
        let module = self.names.module_of(of_trait?);
        let is_type = kind == DefKind::MemberType;
        let spaces = if is_type { [Space::Types, Space::Values] } else { [Space::Values, Space::Types] };
        let found = spaces.into_iter().find_map(|space| self.names.member_of(module, name, space));
        let number = match (found, kind) {
            (Some(def), _) if self.members[start as usize..].contains(&def) => 201,
            (Some(def), _) if def.kind == kind => {
                self.members.push(def);
                return Some(def);
            }
            (None, DefKind::MemberType) => 437,
            (None, DefKind::MemberConstant) => 438,
            (None, _) => 407,
            (Some(_), DefKind::MemberConstant) => 323,
            (Some(_), DefKind::MemberType) => 325,
            (Some(_), _) => 324,
        };
        self.fault(number, name.name);
        Some(Def::ERROR)
    }

    /// Ends the members of an `impl`.
    pub fn end_members(&mut self) {
        let start = self.impls.pop().expect("only what was started is ended").1 as usize;
        self.members.truncate(start);
    }
}
