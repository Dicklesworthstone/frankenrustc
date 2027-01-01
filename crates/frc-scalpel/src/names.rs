//! What names mean outside of function bodies: the modules of a crate, its imports, and its macros (plan §9.4).
//!
//! The caller walks over the crate, one piece at a time, and says what it declares: first over the crate itself, then over
//! what each macro call made. In between, [`Names::resolve_imports`] finds out what the imports stand for, and
//! [`Names::resolve_macro`] which macro a call means. Either may have to wait for other calls. After the last piece,
//! [`Names::finish`] looks at everything again and finds what is wrong.
//!
//! This is the version for one thread. It follows the order of rustc's own passes, because in a few corner cases the result
//! depends on that order. The rules are those of `rustc_resolve/src/build_reduced_graph.rs`, `rustc_resolve/src/ident.rs`,
//! `rustc_resolve/src/imports.rs`, `rustc_resolve/src/macros.rs` and `rustc_resolve/src/lib.rs` at 6f5af70d5 (MIT or
//! Apache-2.0).
//!
//! Nothing here reports errors to users. A crate with a [`Fault`] goes to rustc.

mod build;
mod calls;
mod contexts;
mod finish;
mod foreign;
mod globs;
mod imports;
mod lifetimes;
mod lookup;
mod scopes;
mod table;
#[cfg(test)]
mod tests;
mod traits;
mod words;

use std::collections::{HashMap, HashSet};
use std::ops::Range;
use std::sync::Arc;

pub use self::build::{Constructor, Tree, TreeKind, WrittenVis};
pub use self::calls::Answer;
pub use self::contexts::{Contexts, Home, Origin};
pub use self::finish::{Link, Meaning, Named};
pub use self::foreign::Children;
use self::foreign::Foreign;
use self::globs::Globs;
pub use self::lifetimes::Lifetime;
pub(crate) use self::lifetimes::{Around, Few, Lifetimes};
pub use self::scopes::{PathUse, Resolved, Scope, Scopes};
pub use self::table::Key;
use self::table::{EntryId, Slot, Table};
pub use self::words::Words;
use crate::hygiene::{Context, Expansion};
use crate::lex::Edition;

/// A word as a number.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub struct Name(pub u32);

/// The words that have a fixed number, in the order of these numbers.
const FIXED: [&str; 36] = [
    "{{root}}",
    "crate",
    "$crate",
    "self",
    "super",
    "Self",
    "_",
    "cfg",
    "cfg_attr",
    "panic",
    "core_panic",
    "std_panic",
    "RustEmbed",
    "derive",
    "macro_escape",
    "macro_export",
    "macro_use",
    "no_implicit_prelude",
    "non_exhaustive",
    "path",
    "prelude_import",
    "proc_macro",
    "proc_macro_attribute",
    "proc_macro_derive",
    "rustc_builtin_macro",
    "crate_name",
    "crate_type",
    "allow_internal_unstable",
    "rustc_macro_transparency",
    "edition_panic",
    "include",
    "repr",
    "target_feature",
    "thread_local",
    "rustc_default_body_unstable",
    "rustc_must_implement_one_of",
];

impl Name {
    /// Stands before the first `::` of `::a::b`.
    pub const ROOT: Name = Name(0);
    pub const CRATE: Name = Name(1);
    pub const DOLLAR_CRATE: Name = Name(2);
    pub const SELF: Name = Name(3);
    pub const SUPER: Name = Name(4);
    pub const SELF_TYPE: Name = Name(5);
    pub const UNDERSCORE: Name = Name(6);
    pub(crate) const CFG: Name = Name(7);
    pub(crate) const CFG_ATTR: Name = Name(8);
    const PANIC: Name = Name(9);
    const CORE_PANIC: Name = Name(10);
    const STD_PANIC: Name = Name(11);
    const RUST_EMBED: Name = Name(12);
    pub(crate) const DERIVE: Name = Name(13);
    pub(crate) const MACRO_ESCAPE: Name = Name(14);
    pub(crate) const MACRO_EXPORT: Name = Name(15);
    pub(crate) const MACRO_USE: Name = Name(16);
    pub(crate) const NO_IMPLICIT_PRELUDE: Name = Name(17);
    pub(crate) const NON_EXHAUSTIVE: Name = Name(18);
    pub(crate) const PATH: Name = Name(19);
    pub(crate) const PRELUDE_IMPORT: Name = Name(20);
    pub(crate) const PROC_MACRO: Name = Name(21);
    pub(crate) const PROC_MACRO_ATTRIBUTE: Name = Name(22);
    pub(crate) const PROC_MACRO_DERIVE: Name = Name(23);
    pub(crate) const RUSTC_BUILTIN_MACRO: Name = Name(24);
    pub(crate) const CRATE_NAME: Name = Name(25);
    pub(crate) const CRATE_TYPE: Name = Name(26);
    pub(crate) const ALLOW_INTERNAL_UNSTABLE: Name = Name(27);
    pub(crate) const RUSTC_MACRO_TRANSPARENCY: Name = Name(28);
    pub(crate) const EDITION_PANIC: Name = Name(29);
    pub(crate) const INCLUDE: Name = Name(30);
    pub(crate) const REPR: Name = Name(31);
    pub(crate) const TARGET_FEATURE: Name = Name(32);
    pub(crate) const THREAD_LOCAL: Name = Name(33);
    pub(crate) const UNSTABLE_BODY: Name = Name(34);
    pub(crate) const ONE_OF: Name = Name(35);

    /// Whether it says where a path starts, so that no item can have this name.
    pub(crate) fn is_path_word(self) -> bool {
        self <= Name::SELF_TYPE
    }
}

/// A name with the calls that wrote it.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Ident {
    pub name: Name,
    pub context: Context,
}

/// The same name can stand for one thing in each of them.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub enum Space {
    Types,
    Values,
    Macros,
}

impl Space {
    pub const ALL: [Space; 3] = [Space::Types, Space::Values, Space::Macros];
}

/// How a macro is called.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Use {
    /// `a!()`.
    Call,
    /// `#[a]`.
    Attribute,
    /// `#[a]` where no macro can stand, such as on a field.
    Mark,
    /// `#[derive(a)]`.
    Derive,
}

/// In which ways a macro can be called.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub struct Uses(pub u8);

impl Uses {
    pub const CALL: Uses = Uses(1);
    pub const ATTRIBUTE: Uses = Uses(2);
    pub const DERIVE: Uses = Uses(4);

    pub fn has(self, how: Use) -> bool {
        let bit = match how {
            Use::Call => Uses::CALL,
            Use::Attribute | Use::Mark => Uses::ATTRIBUTE,
            Use::Derive => Uses::DERIVE,
        };
        self.0 & bit.0 != 0
    }

    /// Whether a search for a macro that is called like this stops here. Attributes and derives hide each other.
    fn hides(self, how: Use) -> bool {
        self.has(how) || how != Use::Call && self.0 & (Uses::ATTRIBUTE.0 | Uses::DERIVE.0) != 0
    }
}

/// What kind of thing a name stands for, as far as the rules here ask.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub enum DefKind {
    Module,
    Enum,
    Trait,
    TraitAlias,
    Struct,
    Union,
    Variant,
    /// `type a = b;`.
    Alias,
    ForeignType,
    Constant,
    Static,
    Function,
    /// The value that a struct or variant without fields has, and the function that one with `(…)` has.
    UnitConstructor,
    TupleConstructor,
    // The members of traits. To import them is unstable.
    MemberType,
    MemberConstant,
    MemberFunction,
    // What only counts in a part of an item. The numbers are the caller's here too.
    TypeParam,
    ConstantParam,
    /// A variable, or a label.
    Local,
    /// `Self` in a trait. The number is that of the trait.
    SelfParam,
    /// `Self` in an `impl`, struct, enum or union, with the number of that.
    SelfType,
    /// `Self` as a value in an `impl`, with the number of that.
    SelfConstructor,
    Macro(Uses),
    /// An attribute of the compiler. The number is that of its [`Name`].
    Builtin,
    /// An attribute that belongs to a derive.
    Helper,
    /// The same, used before the derive.
    EarlyHelper,
    /// An attribute of a tool, such as `#[rustfmt::skip]`.
    OfTool,
    /// A tool.
    Tool,
    /// A name for which only `--extern a::b` was given. The number is that of `a`.
    OpenCrate,
    /// `u8` and the like. The number is that of the [`Name`].
    Primitive,
    /// What could not be found. There is an error already.
    Error,
}

/// A definition. The numbers are the caller's.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub struct Def {
    pub kind: DefKind,
    pub number: u32,
}

impl Def {
    pub const ERROR: Def = Def { kind: DefKind::Error, number: 0 };

    fn uses(self) -> Option<Uses> {
        match self.kind {
            DefKind::Macro(uses) => Some(uses),
            DefKind::Builtin | DefKind::Helper | DefKind::EarlyHelper | DefKind::OfTool => Some(Uses::ATTRIBUTE),
            _ => None,
        }
    }

    /// Whether other names can stand behind it in a path.
    fn has_names(self) -> bool {
        matches!(self.kind, DefKind::Module | DefKind::Enum | DefKind::Trait)
    }

    fn is_member(self) -> bool {
        matches!(self.kind, DefKind::MemberType | DefKind::MemberConstant | DefKind::MemberFunction)
    }
}

impl DefKind {
    /// Whether it can stand where a type is wanted. Names behind a type are found later, by what it is.
    fn is_type(self) -> bool {
        use DefKind::*;
        matches!(self, Struct | Union | Enum | Trait | TraitAlias | Alias | ForeignType | MemberType)
            || matches!(self, TypeParam | Primitive | SelfParam | SelfType)
    }

    /// Whether it is a value that is no generic parameter.
    pub fn is_value(self) -> bool {
        use DefKind::*;
        matches!(self, Constant | Static | Function | Local | MemberConstant | MemberFunction)
            || matches!(self, UnitConstructor | TupleConstructor | SelfConstructor)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub struct ModuleId(pub u32);

impl ModuleId {
    pub const ROOT: ModuleId = ModuleId(0);
    /// A module without names, for what the compiler adds to the crate by itself.
    pub const EMPTY: ModuleId = ModuleId(1);
}

/// From where a name can be seen.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Vis {
    Public,
    /// In this module and all modules in it.
    In(ModuleId),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum ModuleKind {
    Module,
    Enum,
    Trait,
    /// The body of a block that has items.
    Block,
}

/// Anything with names in it.
#[derive(Clone)]
struct Module {
    kind: ModuleKind,
    /// [`Def::ERROR`] for a block.
    def: Def,
    parent: Option<ModuleId>,
    /// The `mod` that it is, or stands in.
    nearest: ModuleId,
    vis: Vis,
    /// What made it.
    expansion: Expansion,
    /// Who wrote it, for `self` and `super` in a `macro`.
    context: Context,
    no_prelude: bool,
    is_local: bool,
    /// The names of a module of another crate, as soon as somebody asks for one.
    foreign: Option<Foreign>,
    /// The names of a module of this crate.
    entries: Vec<EntryId>,
    /// Whether [`Names::globs`] may still bring names here.
    has_noted: bool,
    /// The globs in it, and the globs that import it.
    globs: Vec<ImportId>,
    importers: Vec<ImportId>,
    /// Calls that can still declare something in it.
    open_calls: u32,
    /// The number of the last `_`.
    underscores: u32,
    /// Whether the globs that import it are being told of a change.
    is_passing_on: bool,
}

impl Module {
    /// One of this crate, without names, that everybody can see.
    fn new(kind: ModuleKind, def: Def, parent: Option<ModuleId>, nearest: ModuleId) -> Module {
        Module {
            kind,
            def,
            parent,
            nearest,
            vis: Vis::Public,
            expansion: Expansion::ROOT,
            context: Context::ROOT,
            no_prelude: false,
            is_local: true,
            foreign: None,
            entries: Vec::new(),
            has_noted: false,
            globs: Vec::new(),
            importers: Vec::new(),
            open_calls: 0,
            underscores: 0,
            is_passing_on: false,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct DeclId(u32);

/// One way to declare a name.
#[derive(Clone, Copy, Debug)]
struct Decl {
    def: Def,
    /// The import that declares it, and the declaration that it imports.
    import: Option<(ImportId, DeclId)>,
    vis: Vis,
    /// Where it is declared. `None` if the language declares it.
    module: Option<ModuleId>,
    expansion: Expansion,
    /// Another glob imports the same name with another meaning, and whether that is only worth a warning.
    rival: Option<(DeclId, bool)>,
    /// The same meaning from other globs that can be seen from more places, and from fewer.
    most_visible: Option<DeclId>,
    least_visible: Option<DeclId>,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
struct ImportId(u32);

/// What a single import stands for in one space.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Found {
    NotYet,
    Known(Option<DeclId>),
}

#[derive(Clone, Copy, Debug)]
enum ImportKind {
    Single {
        source: Ident,
        target: Ident,
    },
    Glob,
    /// `extern crate`, and whether it has another name here.
    Crate,
    /// `#[macro_use] extern crate`, and whether the macro is private there.
    MacroUse {
        is_private: bool,
    },
    /// The place of a macro with `#[macro_export]` in the root of the crate.
    MacroExport,
}

#[derive(Clone)]
struct Import {
    kind: ImportKind,
    place: Place,
    /// The path without the last name, in [`Names::paths`].
    path: Range<u32>,
    /// What the path stands for.
    within: Option<Within>,
    /// The round in which that was found out.
    round: u32,
    /// Declarations for the spaces of a single import.
    found: [Found; 3],
    vis: Vis,
    /// Who wrote it, for globs.
    context: Context,
    /// The number of the import that the caller gave.
    number: u32,
}

/// Where the names of a path are looked up.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Within {
    Module(ModuleId),
    /// `::a` that a macro of 2015 writes in a crate of a later edition.
    ModuleAndCrates(ModuleId),
    /// `::a` from 2018 on.
    Crates,
    /// `a::b` where only `--extern a::b` was given.
    OpenCrate(Name),
    /// Everything that can be seen, for the first name of a path.
    Here,
}

/// A place in the crate, for all that is looked up there.
#[derive(Clone, Copy, Debug)]
pub struct Place {
    pub module: ModuleId,
    /// What made the text.
    pub expansion: Expansion,
    /// The last `macro_rules!` before it.
    rules: RulesId,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct RulesId(u32);

/// `macro_rules!` counts from where it stands to the end of the module, like `let` in a block.
#[derive(Clone, Copy, Debug)]
enum Rules {
    Nothing,
    Macro {
        key: Key,
        decl: DeclId,
        before: RulesId,
    },
    /// A call that can make more of them.
    Call(Expansion),
}

/// A macro call that was seen.
#[derive(Clone)]
struct CallSite {
    place: Place,
    /// Whether it counts in [`Module::open_calls`].
    declares: bool,
    /// Whether it stands in an attribute of a module, as in `#![doc = a!()]`.
    in_attribute: bool,
    /// The last `macro_rules!` of what it made, once that is known.
    rules: Option<RulesId>,
    /// The attributes that belong to its derives.
    helpers: Vec<(Key, DeclId)>,
    /// What its derives stand for. The inner `None` is for those that are not there.
    derives: Vec<Option<Option<Def>>>,
}

/// What a crate can be reached by without an import.
#[derive(Clone)]
struct CrateName {
    /// `extern crate`, and whether it is what introduces the name.
    item: Option<(DeclId, bool)>,
    /// `--extern`. The crate is looked for when somebody needs it.
    flag: Option<Found>,
    is_open: bool,
}

/// A thing that is wrong, or that goes to rustc.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Fault {
    pub what: What,
    pub name: Name,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub enum What {
    /// The same name twice.
    Twice,
    /// More than one meaning.
    Ambiguous,
    /// Something that cannot be seen from there.
    Private,
    /// An import that finds nothing.
    Import,
    /// An import that others can see better than what it imports.
    Reexport,
    /// A macro that is not there or cannot be called like this.
    Macro,
    /// `pub(in a)` with something that is not a module around it.
    Visibility,
    /// An import whose meaning changed later, or never became clear.
    Unclear,
    /// A path that is no path, such as `a::self::b`.
    Path,
    /// `extern crate` or `#[macro_use]` where or how it cannot be.
    Crate,
    /// Unstable.
    Unstable,
    /// `cfg` as the name of an attribute.
    Reserved,
    /// Something in a signature or body, with the number of rustc's error, or 0 if that has none.
    Error(u16),
}

/// What is only a fault if the crate does not allow it. Each stands for a lint of rustc.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub enum Lint {
    /// `ambiguous_glob_imports`: two globs of another crate disagree.
    AmbiguousGlobs,
    /// `ambiguous_import_visibilities`: two globs bring the same thing, and one shows it to more places.
    AmbiguousVis,
    /// `ambiguous_panic_imports`: the `panic!` of `core` or that of `std`.
    AmbiguousPanic,
    /// `private_macro_use`.
    PrivateMacro,
    /// `pub_use_of_private_extern_crate`.
    PrivateCrate,
    /// `macro_expanded_macro_exports_accessed_by_absolute_paths`.
    MacroByPath,
    /// `legacy_derive_helpers`: an attribute stands before the derive that it belongs to.
    EarlyHelper,
    /// `out_of_scope_macro_calls`: a module's attribute calls a macro that is defined in the module.
    MacroOutside,
    /// `proc_macro_derive_resolution_fallback`: a module that a derive made names something from outside of it.
    DeriveFallback,
}

/// What other crates declare, and what the compiler does by itself.
pub trait World {
    /// The crate that `--extern` or the sysroot has for this name.
    fn crate_named(&mut self, name: Name) -> Option<Def>;
    /// The name `outer::inner`, for crates that are given like this.
    fn joined(&mut self, outer: Name, inner: Name) -> Name;
    fn module(&mut self, module: Def, contexts: &mut Contexts) -> ForeignModule;
    /// What stands in a module, an enum or a trait of another crate. All crates of a build can share it.
    fn children(&mut self, module: Def, contexts: &mut Contexts) -> Arc<Children>;
    /// The module that a macro of another crate is defined in.
    fn home_of(&mut self, of_macro: Def) -> Def;
    /// The attributes that belong to a derive.
    fn helpers(&mut self, of_macro: Def) -> Vec<Name>;
    /// If the compiler itself does what the macro says, its name there.
    fn builtin(&mut self, of_macro: Def) -> Option<Name>;
    /// The arguments of a function that have to be constants, as for some in `std::arch`. Only those of another crate count.
    fn constant_inputs(&mut self, function: Def) -> Vec<u32>;
    /// How many lifetimes a type or trait of another crate has, and for a type in a trait, how many that trait has.
    fn lifetimes(&mut self, of: Def) -> u32;
}

#[derive(Clone, Copy, Debug)]
pub struct ForeignModule {
    pub parent: Option<Def>,
    /// The module that can see it, or `None` if everybody can.
    pub seen_in: Option<Def>,
    /// What made it.
    pub expansion: Expansion,
    pub context: Context,
}

/// A name in a module of another crate.
#[derive(Clone, Copy, Debug)]
pub struct Child {
    pub name: Ident,
    pub space: Space,
    pub def: Def,
    /// The module that can see it, or `None` if everybody can.
    pub seen_in: Option<Def>,
    /// The other meaning, if two globs of that crate disagree, and the module that can see it.
    pub rival: Option<(Def, Option<Def>)>,
}

/// What the caller knows about the crate before it walks over it.
pub struct Options<'a> {
    pub edition: Edition,
    pub root: Def,
    pub no_prelude: bool,
    /// The names that `--extern` gives, with `std` and `core` if the crate has them.
    pub crates: &'a [Name],
    /// Those before `::` in names like `a::b`.
    pub open_crates: &'a [Name],
    pub attributes: &'a [Name],
    pub tools: &'a [Ident],
    pub primitives: &'a [Name],
    /// `#![feature(import_trait_associated_functions)]`.
    pub imports_members: bool,
}

/// [`Names::faults`] and [`Names::lints`].
pub(crate) type Complaints = (Vec<Fault>, Vec<(Lint, Name)>);

/// The names of one crate.
pub struct Names<W> {
    pub world: W,
    pub contexts: Contexts,
    pub faults: Vec<Fault>,
    pub lints: Vec<(Lint, Name)>,
    edition: Edition,
    imports_members: bool,
    modules: Vec<Module>,
    /// Those of [`Names::modules`] that have a definition.
    known: HashMap<Def, ModuleId>,
    /// Those of blocks, by the numbers in [`Step::OpenBlock`](crate::piece::Step::OpenBlock).
    pub(crate) blocks: HashMap<u32, ModuleId>,
    table: Table,
    globs: Globs,
    decls: Vec<Decl>,
    imports: Vec<Import>,
    /// The number of the last round that looked at them.
    round: u32,
    paths: Vec<Ident>,
    rules: Vec<Rules>,
    /// For each of them, the first one from there outwards that was a call when somebody last looked for one.
    passed: Vec<RulesId>,
    /// By the number of the expansion.
    calls: Vec<Option<CallSite>>,
    /// The modules that the macros of this crate are defined in.
    homes: HashMap<u32, ModuleId>,
    /// Those of them that are functions.
    procedural: HashSet<Def>,
    crates: HashMap<Key, CrateName>,
    /// The module that `#[prelude_import]` names.
    prelude: Option<ModuleId>,
    tools: HashMap<Key, DeclId>,
    /// Stands for what could not be found.
    nothing: DeclId,
    /// The imports that are not done, and the others.
    open: Vec<ImportId>,
    done: Vec<ImportId>,
    /// What [`Names::modules`] said before [`Names::finish`] put something in the place of an import that failed.
    before_failure: Option<Vec<(Def, Vec<Named>)>>,
    /// Whether a glob failed. It could have brought anything, so nobody complains about names in bodies then.
    failed_glob: bool,
    /// The lookups that are running, to notice when one needs itself.
    running: Vec<Slot>,
    /// What [`Names::finish`] looks up again.
    checks: calls::Checks,
    /// Set by exceptions that let a later lookup find something else.
    may_change: bool,
}

fn is_trait(def: Def) -> bool {
    matches!(def.kind, DefKind::Trait | DefKind::TraitAlias)
}

/// `HashMap::insert` in a table by numbers.
fn put<T>(list: &mut Vec<Option<T>>, at: u32, value: T) -> Option<T> {
    if list.len() <= at as usize {
        list.resize_with(at as usize + 1, || None);
    }
    list[at as usize].replace(value)
}

impl<W: World> Names<W> {
    pub fn new(world: W, options: &Options) -> Names<W> {
        let nothing = DeclId(0);
        let mut names = Names {
            world,
            contexts: Contexts::new(options.edition, ModuleId::ROOT),
            faults: Vec::new(),
            lints: Vec::new(),
            edition: options.edition,
            imports_members: options.imports_members,
            modules: Vec::new(),
            known: HashMap::new(),
            blocks: HashMap::new(),
            table: Table::default(),
            globs: Globs::default(),
            decls: Vec::new(),
            imports: Vec::new(),
            round: 0,
            paths: Vec::new(),
            rules: vec![Rules::Nothing],
            passed: vec![RulesId(0)],
            calls: Vec::new(),
            homes: HashMap::new(),
            procedural: HashSet::new(),
            crates: HashMap::new(),
            prelude: None,
            tools: HashMap::new(),
            nothing,
            open: Vec::new(),
            done: Vec::new(),
            before_failure: None,
            failed_glob: false,
            running: Vec::new(),
            checks: calls::Checks::default(),
            may_change: false,
        };
        names.of_language(Def::ERROR);
        for (id, no_prelude) in [(ModuleId::ROOT, options.no_prelude), (ModuleId::EMPTY, true)] {
            let root = Module::new(ModuleKind::Module, options.root, None, ModuleId::ROOT);
            names.modules.push(Module { no_prelude, ..root });
            debug_assert_eq!(names.modules.len() as u32, id.0 + 1);
        }
        names.known.insert(options.root, ModuleId::ROOT);
        for &name in options.primitives {
            let decl = names.of_language(Def { kind: DefKind::Primitive, number: name.0 });
            names.table.of_name_mut(name).primitive = Some(decl);
        }
        for &name in options.attributes {
            let decl = names.of_language(Def { kind: DefKind::Builtin, number: name.0 });
            names.table.of_name_mut(name).attribute = Some(decl);
        }
        for &tool in options.tools {
            let decl = names.of_language(Def { kind: DefKind::Tool, number: 0 });
            let key = names.key(tool);
            names.tools.insert(key, decl);
        }
        // A crate hides a name that is only open.
        for (list, is_open) in [(options.open_crates, true), (options.crates, false)] {
            for &name in list {
                let key = Key { name, context: Context::ROOT };
                names.crates.insert(key, CrateName { item: None, flag: Some(Found::NotYet), is_open });
            }
        }
        let place = Place { module: ModuleId::ROOT, expansion: Expansion::ROOT, rules: RulesId(0) };
        put(&mut names.calls, 0, CallSite::new(place, false));
        names
    }

    fn fault(&mut self, what: What, name: Name) {
        self.faults.push(Fault { what, name });
    }

    fn key(&self, ident: Ident) -> Key {
        Key { name: ident.name, context: self.contexts.hygiene.of_macros(ident.context) }
    }

    fn module(&self, id: ModuleId) -> &Module {
        &self.modules[id.0 as usize]
    }

    /// What a module is, or [`DefKind::Error`] for a block.
    pub fn def_of(&self, id: ModuleId) -> Def {
        self.module(id).def
    }

    /// The `mod`s around a module and itself, from the root on but without it, or `None` if there is a block among them.
    pub(crate) fn modules_around(&self, id: ModuleId) -> Vec<Def> {
        let mut found = Vec::new();
        let mut next = self.module(id);
        while let Some(parent) = next.parent {
            if next.kind == ModuleKind::Module {
                found.push(next.def);
            }
            next = self.module(parent);
        }
        found.reverse();
        found
    }

    /// Whether it stands in a block, however deep.
    pub(crate) fn is_in_block(&self, id: ModuleId) -> bool {
        let mut next = self.module(id);
        while let Some(parent) = next.parent {
            if next.kind == ModuleKind::Block {
                return true;
            }
            next = self.module(parent);
        }
        false
    }

    /// The module that a definition is, if the walk or a lookup came past it.
    pub fn known_module(&self, def: Def) -> Option<ModuleId> {
        self.known.get(&def).copied()
    }

    /// The same names with another world, for lookups in signatures and bodies. It starts without complaints.
    pub(crate) fn fork<V>(&self, world: V) -> Names<V> {
        Names {
            world,
            contexts: self.contexts.clone(),
            faults: Vec::new(),
            lints: Vec::new(),
            edition: self.edition,
            imports_members: self.imports_members,
            modules: self.modules.clone(),
            known: self.known.clone(),
            blocks: self.blocks.clone(),
            table: self.table.clone(),
            globs: self.globs.clone(),
            decls: self.decls.clone(),
            imports: self.imports.clone(),
            round: self.round,
            paths: self.paths.clone(),
            rules: self.rules.clone(),
            passed: self.passed.clone(),
            calls: self.calls.clone(),
            homes: self.homes.clone(),
            procedural: self.procedural.clone(),
            crates: self.crates.clone(),
            prelude: self.prelude,
            tools: self.tools.clone(),
            nothing: self.nothing,
            open: Vec::new(),
            done: Vec::new(),
            before_failure: None,
            failed_glob: self.failed_glob,
            running: Vec::new(),
            checks: calls::Checks::default(),
            may_change: self.may_change,
        }
    }

    /// What was complained about until now. Nobody finds it here any more.
    pub(crate) fn complaints(&mut self) -> Complaints {
        (std::mem::take(&mut self.faults), std::mem::take(&mut self.lints))
    }

    fn module_mut(&mut self, id: ModuleId) -> &mut Module {
        &mut self.modules[id.0 as usize]
    }

    fn decl(&self, id: DeclId) -> &Decl {
        &self.decls[id.0 as usize]
    }

    fn decl_mut(&mut self, id: DeclId) -> &mut Decl {
        &mut self.decls[id.0 as usize]
    }

    fn import(&self, id: ImportId) -> &Import {
        &self.imports[id.0 as usize]
    }

    fn import_mut(&mut self, id: ImportId) -> &mut Import {
        &mut self.imports[id.0 as usize]
    }

    fn call_site(&self, expansion: Expansion) -> &CallSite {
        self.calls[expansion.0 as usize].as_ref().expect("the walk went past the call")
    }

    fn add_decl(&mut self, def: Def, vis: Vis, module: Option<ModuleId>, expansion: Expansion) -> DeclId {
        self.decls.push(Decl {
            def,
            import: None,
            vis,
            module,
            expansion,
            rival: None,
            most_visible: None,
            least_visible: None,
        });
        DeclId(self.decls.len() as u32 - 1)
    }

    /// What nobody writes down.
    fn of_language(&mut self, def: Def) -> DeclId {
        self.add_decl(def, Vis::Public, None, Expansion::ROOT)
    }

    /// From where a declaration can be seen, if several globs bring it from that glob which shows it to most.
    fn vis(&self, decl: DeclId) -> Vis {
        let decl = self.decl(decl);
        decl.most_visible.map_or(decl.vis, |most| self.vis(most))
    }

    fn least_vis(&self, decl: DeclId) -> Vis {
        let decl = self.decl(decl);
        decl.least_visible.map_or(decl.vis, |least| self.vis(least))
    }

    fn is_glob(&self, decl: DeclId) -> bool {
        self.decl(decl).import.is_some_and(|(import, _)| matches!(self.import(import).kind, ImportKind::Glob))
    }

    /// Whether two globs disagree about it, here or in what it imports.
    fn has_rival(&self, mut decl: DeclId) -> bool {
        loop {
            let data = self.decl(decl);
            if data.rival.is_some() {
                return true;
            }
            let Some((_, next)) = data.import else { return false };
            decl = next;
        }
    }

    /// Whether `inner` is `outer` or stands in it. Both are a `mod`.
    fn is_in(&self, mut inner: ModuleId, outer: ModuleId) -> bool {
        // A module has a greater number than the one that it stands in.
        while inner > outer {
            match self.module(inner).parent {
                Some(parent) => inner = self.module(parent).nearest,
                None => return false,
            }
        }
        inner == outer
    }

    fn can_see(&self, vis: Vis, from: ModuleId) -> bool {
        match vis {
            Vis::Public => true,
            Vis::In(module) => self.is_in(self.module(from).nearest, module),
        }
    }

    /// Whether `a` can be seen from more places than `b`. It is `None` if neither has all places of the other.
    fn compare(&self, a: Vis, b: Vis) -> Option<std::cmp::Ordering> {
        use std::cmp::Ordering::{Equal, Greater, Less};
        match (a, b) {
            (Vis::Public, Vis::Public) => Some(Equal),
            (Vis::Public, _) => Some(Greater),
            (_, Vis::Public) => Some(Less),
            (Vis::In(a), Vis::In(b)) if a == b => Some(Equal),
            (Vis::In(a), Vis::In(b)) if self.is_in(b, a) => Some(Greater),
            (Vis::In(a), Vis::In(b)) if self.is_in(a, b) => Some(Less),
            _ => None,
        }
    }

    fn is_greater(&self, a: Vis, b: Vis) -> bool {
        self.compare(a, b) == Some(std::cmp::Ordering::Greater)
    }

    /// The module that stands for a definition. Those of other crates are made here.
    fn module_of(&mut self, def: Def) -> ModuleId {
        if let Some(&known) = self.known.get(&def) {
            return known;
        }
        let foreign = self.world.module(def, &mut self.contexts);
        let parent = foreign.parent.map(|parent| self.module_of(parent));
        // Only modules around it can be named here.
        let vis = foreign.seen_in.map_or(Vis::Public, |seen_in| Vis::In(self.module_of(seen_in)));
        let id = ModuleId(self.modules.len() as u32);
        let kind = match def.kind {
            DefKind::Enum => ModuleKind::Enum,
            DefKind::Trait => ModuleKind::Trait,
            _ => ModuleKind::Module,
        };
        let nearest = match parent {
            Some(parent) if kind != ModuleKind::Module => self.module(parent).nearest,
            _ => id,
        };
        self.modules.push(Module {
            vis,
            expansion: foreign.expansion,
            context: self.contexts.hygiene.of_macros(foreign.context),
            is_local: false,
            ..Module::new(kind, def, parent, nearest)
        });
        self.known.insert(def, id);
        id
    }

    /// The entry for something that is declared. Each `_` gets one of its own.
    fn new_entry(&mut self, module: ModuleId, key: Key, space: Space) -> EntryId {
        self.bring(key.name);
        let mut number = 0;
        if key.name == Name::UNDERSCORE {
            let data = self.module_mut(module);
            data.underscores += 1;
            number = data.underscores;
        }
        let (entry, is_new) = self.table.get_or_add(Slot { module, key, space, number });
        if is_new {
            self.module_mut(module).entries.push(entry);
        }
        entry
    }
}
