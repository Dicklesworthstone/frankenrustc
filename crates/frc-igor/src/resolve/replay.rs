//! Tells Scalpel everything about the crate once more, without rustc, to measure what it takes.
//!
//! While rustc expands the crate, each question has to wait for rustc's answer, and what Scalpel asks about other crates is
//! read from their metadata. So [`Told`] writes down all that is said, in the order in which it is said, and
//! [`Told::replay`] says it to an empty [`Names`] again. The time that Igor needs to read the crate and the metadata does
//! not count then.

use std::ops::{Deref, DerefMut};
use std::sync::Arc;
use std::time::{Duration, Instant};

use frc_scalpel::expand::Loaded;
use frc_scalpel::hygiene::{Context, Expansion, ExpansionData, Transparency};
use frc_scalpel::lex::Edition;
use frc_scalpel::names::{
    Answer, Children, Constructor, Contexts, Def, Fault, ForeignModule, Home, Ident, Name, Named, Names, Options,
    Origin, Place, Space, Tree, Use, Vis, World, WrittenVis,
};
use frc_scalpel::text::Text;
use frc_scalpel::token::Stream;
use rustc_ast as ast;
use rustc_span::SyntaxContext;
use rustc_span::hygiene::LocalExpnId;

use super::bodies::{Events, Meanings, events};
use super::outside::Outside;
use crate::driver::Part;

/// [`Options`] with everything in it.
pub struct Setup {
    pub edition: Edition,
    pub root: Def,
    pub no_prelude: bool,
    pub crates: Vec<Name>,
    pub open_crates: Vec<Name>,
    pub attributes: Vec<Name>,
    pub tools: Vec<Ident>,
    pub primitives: Vec<Name>,
    pub imports_members: bool,
}

impl Setup {
    pub fn options(&self) -> Options<'_> {
        Options {
            edition: self.edition,
            root: self.root,
            no_prelude: self.no_prelude,
            crates: &self.crates,
            open_crates: &self.open_crates,
            attributes: &self.attributes,
            tools: &self.tools,
            primitives: &self.primitives,
            imports_members: self.imports_members,
        }
    }
}

/// A visibility with its path, which [`WrittenVis`] only borrows.
#[derive(Clone)]
pub enum OwnedVis {
    Public,
    Inherited,
    In(Vec<Ident>),
}

impl OwnedVis {
    pub fn written(&self) -> WrittenVis<'_> {
        match self {
            OwnedVis::Public => WrittenVis::Public,
            OwnedVis::Inherited => WrittenVis::Inherited,
            OwnedVis::In(path) => WrittenVis::In(path),
        }
    }
}

/// One thing that was said.
pub enum Step {
    /// What follows belongs to this part.
    Part(Part),
    End(Expansion, Place),
    Call(Place, Expansion, bool),
    AttributeCall(Place, Expansion),
    ItemCall(Place, Expansion),
    Visibility(Place, OwnedVis),
    Declare(Place, Ident, Space, Def, Vis),
    Structure(Place, Ident, Def, Vis, bool, Option<(Def, Vec<OwnedVis>)>),
    OpenModule(Place, Ident, Def, Vis, Context, bool),
    OpenBlock(Place, Context),
    UseItem(Place, Tree, Vis),
    UsePrelude(Place, Tree),
    ExternCrate(Place, Option<Name>, Ident, Vis, Option<Option<Vec<Ident>>>, u32),
    MacroRules(Place, Ident, Def, bool),
    MacroItem(Place, Ident, Def, Vis),
    ProceduralMacro(Place, Ident, Def, Vis),
    Attribute(Place, Ident),
    Imports,
    Macro {
        call: Expansion,
        eager: Expansion,
        path: Vec<Ident>,
        how: Use,
        derives: Vec<Vec<Ident>>,
        force: bool,
    },
    Derives(Expansion, Vec<Vec<Ident>>, bool),
    IsThere(Expansion, Vec<Ident>, &'static [Space]),
    /// Nobody has to hear this, because each step has its place. It is the end of a module with `#[macro_use]`, and the place
    /// is the one around it.
    Keep(Place),
    /// Only contexts and answers come after it.
    Finish,
    /// The bodies come after it. Before it are the contexts of their names.
    Bodies,
    // Contexts, which also change while Scalpel waits for one of the answers below.
    AddOpen,
    AddExpansion(ExpansionData, Origin),
    SetExpansion(Expansion, ExpansionData, Origin),
    AddContext(Context, Expansion, Transparency),
    // What Scalpel heard about other crates.
    Crate(Option<Def>),
    Joined(Name),
    Module(ForeignModule),
    ConstantInputs(Vec<u32>),
    Children(Arc<Children>),
    Home(Def),
    Helpers(Vec<Name>),
    Builtin(Option<Name>),
    Lifetimes(u32),
    /// A macro, and the texts of its tokens.
    Loaded(Vec<Arc<Text>>, Loaded),
    /// What a function of a macro crate made, and the texts of these tokens.
    Made(Vec<Arc<Text>>, Stream),
}

impl Step {
    /// Where this stands, if it says what a piece of the crate declares.
    pub fn place(&self) -> Option<&Place> {
        match self {
            Step::Call(place, ..)
            | Step::AttributeCall(place, _)
            | Step::ItemCall(place, _)
            | Step::Visibility(place, _)
            | Step::Declare(place, ..)
            | Step::Structure(place, ..)
            | Step::OpenModule(place, ..)
            | Step::OpenBlock(place, _)
            | Step::UseItem(place, ..)
            | Step::UsePrelude(place, _)
            | Step::ExternCrate(place, ..)
            | Step::MacroRules(place, ..)
            | Step::MacroItem(place, ..)
            | Step::ProceduralMacro(place, ..)
            | Step::Attribute(place, _)
            | Step::Keep(place) => Some(place),
            _ => None,
        }
    }

    /// Does what changes the contexts. Returns whether this is such a step.
    pub(super) fn change(&self, contexts: &mut Contexts) -> bool {
        match *self {
            Step::AddOpen => {
                contexts.add_open();
            }
            Step::AddExpansion(data, origin) => {
                contexts.add_expansion(data, origin);
            }
            Step::SetExpansion(expansion, data, origin) => contexts.set(expansion, data, origin),
            Step::AddContext(context, expansion, how) => {
                contexts.hygiene.add(context, expansion, how);
            }
            _ => return false,
        }
        true
    }
}

/// The names of the crate, and all that they were told. What only asks is not written down.
pub struct Told<'tcx> {
    names: Names<Outside<'tcx>>,
    setup: Setup,
}

impl<'tcx> Deref for Told<'tcx> {
    type Target = Names<Outside<'tcx>>;

    fn deref(&self) -> &Self::Target {
        &self.names
    }
}

impl DerefMut for Told<'_> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.names
    }
}

/// These have the names of the functions of [`Names`] that they write down and call.
impl<'tcx> Told<'tcx> {
    pub fn new(world: Outside<'tcx>, setup: Setup) -> Told<'tcx> {
        Told { names: Names::new(world, &setup.options()), setup }
    }

    /// The same context, name, path or call in Scalpel's terms.
    pub fn context(&mut self, context: SyntaxContext) -> Context {
        self.names.world.context(context, &mut self.names.contexts)
    }

    pub fn ident(&mut self, ident: rustc_span::Ident) -> Ident {
        self.names.world.ident(ident, &mut self.names.contexts)
    }

    pub fn path(&mut self, path: &ast::Path) -> Vec<Ident> {
        self.names.world.path(path, &mut self.names.contexts)
    }

    pub fn expansion(&mut self, call: LocalExpnId) -> Expansion {
        self.names.world.call(call, &mut self.names.contexts)
    }

    /// Says what a call calls, after rustc has said it.
    pub fn set_call(&mut self, call: LocalExpnId, home: Home) {
        self.names.world.set_call(call, home, &mut self.names.contexts);
    }

    fn note(&mut self, step: Step) {
        self.names.world.log.push(step);
    }

    pub fn part(&mut self, part: Part) {
        self.note(Step::Part(part));
    }

    pub fn end(&mut self, expansion: Expansion, place: Place) {
        self.note(Step::End(expansion, place));
        self.names.end(expansion, place);
    }

    pub fn call(&mut self, place: &Place, expansion: Expansion, declares: bool) {
        self.note(Step::Call(*place, expansion, declares));
        self.names.call(place, expansion, declares);
    }

    pub fn attribute_call(&mut self, place: &Place, expansion: Expansion) {
        self.note(Step::AttributeCall(*place, expansion));
        self.names.attribute_call(place, expansion);
    }

    pub fn item_call(&mut self, place: &mut Place, expansion: Expansion) {
        self.note(Step::ItemCall(*place, expansion));
        self.names.item_call(place, expansion);
    }

    pub fn visibility(&mut self, place: &Place, written: OwnedVis) -> Vis {
        self.note(Step::Visibility(*place, written.clone()));
        self.names.visibility(place, written.written())
    }

    pub fn declare(&mut self, place: &Place, name: Ident, space: Space, def: Def, vis: Vis) {
        self.note(Step::Declare(*place, name, space, def, vis));
        self.names.declare(place, name, space, def, vis);
    }

    pub fn structure(
        &mut self,
        place: &Place,
        name: Ident,
        def: Def,
        vis: Vis,
        is_open: bool,
        constructor: Option<(Def, Vec<OwnedVis>)>,
    ) {
        self.note(Step::Structure(*place, name, def, vis, is_open, constructor.clone()));
        structure(&mut self.names, place, name, def, vis, is_open, constructor.as_ref());
    }

    pub fn open_module(
        &mut self,
        place: &Place,
        name: Ident,
        def: Def,
        vis: Vis,
        context: Context,
        no_prelude: bool,
    ) -> Place {
        self.note(Step::OpenModule(*place, name, def, vis, context, no_prelude));
        self.names.open_module(place, name, def, vis, context, no_prelude)
    }

    pub fn open_block(&mut self, place: &Place, context: Context) -> Place {
        self.note(Step::OpenBlock(*place, context));
        self.names.open_block(place, context)
    }

    pub fn keep_rules(&mut self, place: &mut Place, inside: &Place) {
        self.note(Step::Keep(*place));
        self.names.keep_rules(place, inside);
    }

    pub fn use_item(&mut self, place: &Place, tree: &Tree, vis: Vis) {
        self.note(Step::UseItem(*place, tree.clone(), vis));
        self.names.use_item(place, tree, vis);
    }

    pub fn use_prelude(&mut self, place: &Place, tree: &Tree) {
        self.note(Step::UsePrelude(*place, tree.clone()));
        self.names.use_prelude(place, tree);
    }

    pub fn extern_crate(
        &mut self,
        place: &Place,
        original: Option<Name>,
        name: Ident,
        vis: Vis,
        macros: Option<Option<&[Ident]>>,
        number: u32,
    ) {
        let owned = macros.map(|macros| macros.map(<[Ident]>::to_vec));
        self.note(Step::ExternCrate(*place, original, name, vis, owned, number));
        self.names.extern_crate(place, original, name, vis, macros, number);
    }

    pub fn macro_rules(&mut self, place: &mut Place, name: Ident, def: Def, is_exported: bool) {
        self.note(Step::MacroRules(*place, name, def, is_exported));
        self.names.macro_rules(place, name, def, is_exported);
    }

    pub fn macro_item(&mut self, place: &Place, name: Ident, def: Def, vis: Vis) {
        self.note(Step::MacroItem(*place, name, def, vis));
        self.names.macro_item(place, name, def, vis);
    }

    pub fn procedural_macro(&mut self, place: &Place, name: Ident, def: Def, vis: Vis) {
        self.note(Step::ProceduralMacro(*place, name, def, vis));
        self.names.procedural_macro(place, name, def, vis);
    }

    pub fn attribute(&mut self, place: &Place, name: Ident) {
        self.note(Step::Attribute(*place, name));
        self.names.attribute(place, name);
    }

    pub fn resolve_imports(&mut self) {
        self.note(Step::Imports);
        self.names.resolve_imports();
    }

    pub fn resolve_macro(
        &mut self,
        call: Expansion,
        eager: Expansion,
        path: &[Ident],
        how: Use,
        derives: &[Vec<Ident>],
        force: bool,
    ) -> Answer {
        self.note(Step::Macro { call, eager, path: path.to_vec(), how, derives: derives.to_vec(), force });
        self.names.resolve_macro(call, eager, path, how, derives, force)
    }

    pub fn resolve_derives(&mut self, call: Expansion, paths: &[Vec<Ident>], force: bool) -> Option<Vec<Option<Def>>> {
        self.note(Step::Derives(call, paths.to_vec(), force));
        self.names.resolve_derives(call, paths, force)
    }

    pub fn is_there(&mut self, call: Expansion, path: &[Ident], spaces: &'static [Space]) -> Option<bool> {
        self.note(Step::IsThere(call, path.to_vec(), spaces));
        self.names.is_there(call, path, spaces)
    }

    pub fn finish(&mut self) {
        self.note(Step::Finish);
        self.names.finish();
    }

    /// Goes through all signatures and bodies, after [`Told::finish`].
    pub fn bodies(&mut self, krate: &ast::Crate) -> (Events, Meanings) {
        let events = events(self, krate);
        self.note(Step::Bodies);
        let meanings = events.run(&mut self.names);
        (events, meanings)
    }

    /// Says everything again, and asks at the end for the modules if they are wanted. Ask after [`Told::bodies`] and
    /// `modules`.
    pub fn replay(&self, events: &Events, with_modules: bool) -> Replayed {
        let mut spent = [Duration::ZERO; 5];
        let mut start = Instant::now();
        let mut now = Part::Walk as usize;
        let steps = &self.names.world.log;
        let mut names = Names::new(Replay { steps, next: 0 }, &self.setup.options());
        loop {
            match names.world.answer() {
                Step::Finish => break,
                &Step::Part(part) => {
                    let end = Instant::now();
                    spent[now] += end - std::mem::replace(&mut start, end);
                    now = part as usize;
                }
                step => say(&mut names, step),
            }
        }
        spent[now] += start.elapsed();
        let start = Instant::now();
        names.finish();
        spent[3] = start.elapsed();
        loop {
            match names.world.answer() {
                Step::Bodies => break,
                step => assert!(step.change(&mut names.contexts), "only contexts come before the bodies"),
            }
        }
        let start = Instant::now();
        let meanings = events.run(&mut names);
        spent[4] = start.elapsed();
        let imports = names.imports().collect();
        let modules = with_modules.then(|| {
            let modules = names.modules();
            assert_eq!(names.world.next, steps.len(), "it asked about other crates only as often as before");
            modules
        });
        Replayed { spent, modules, imports, meanings, faults: std::mem::take(&mut names.faults) }
    }
}

/// What came out, and what the three [`Part`]s, `finish` and the bodies took.
pub struct Replayed {
    pub spent: [Duration; 5],
    pub meanings: Meanings,
    pub modules: Option<Vec<(Def, Vec<Named>)>>,
    pub imports: Vec<(u32, [Option<Def>; 3])>,
    pub faults: Vec<Fault>,
}

fn structure<W: World>(
    names: &mut Names<W>,
    place: &Place,
    name: Ident,
    def: Def,
    vis: Vis,
    is_open: bool,
    constructor: Option<&(Def, Vec<OwnedVis>)>,
) {
    let (def_of_it, fields) = constructor.map_or((None, &[][..]), |(def, fields)| (Some(*def), fields));
    let fields: Vec<_> = fields.iter().map(OwnedVis::written).collect();
    let constructor = def_of_it.map(|def| Constructor { def, fields: &fields });
    names.structure(place, name, def, vis, is_open, constructor);
}

fn say(names: &mut Names<Replay<'_>>, step: &Step) {
    match step {
        Step::Part(_) | Step::Finish | Step::Bodies => unreachable!("these say nothing"),
        &Step::End(expansion, place) => names.end(expansion, place),
        Step::Call(place, expansion, declares) => names.call(place, *expansion, *declares),
        Step::AttributeCall(place, expansion) => names.attribute_call(place, *expansion),
        &Step::ItemCall(mut place, expansion) => names.item_call(&mut place, expansion),
        Step::Visibility(place, written) => {
            names.visibility(place, written.written());
        }
        Step::Declare(place, name, space, def, vis) => names.declare(place, *name, *space, *def, *vis),
        Step::Structure(place, name, def, vis, is_open, constructor) => {
            structure(names, place, *name, *def, *vis, *is_open, constructor.as_ref());
        }
        Step::OpenModule(place, name, def, vis, context, no_prelude) => {
            names.open_module(place, *name, *def, *vis, *context, *no_prelude);
        }
        Step::OpenBlock(place, context) => {
            names.open_block(place, *context);
        }
        Step::UseItem(place, tree, vis) => names.use_item(place, tree, *vis),
        Step::UsePrelude(place, tree) => names.use_prelude(place, tree),
        Step::ExternCrate(place, original, name, vis, macros, number) => {
            names.extern_crate(place, *original, *name, *vis, macros.as_ref().map(Option::as_deref), *number);
        }
        &Step::MacroRules(mut place, name, def, is_exported) => names.macro_rules(&mut place, name, def, is_exported),
        Step::MacroItem(place, name, def, vis) => names.macro_item(place, *name, *def, *vis),
        Step::ProceduralMacro(place, name, def, vis) => names.procedural_macro(place, *name, *def, *vis),
        Step::Attribute(place, name) => names.attribute(place, *name),
        Step::Keep(_) => {}
        Step::Imports => names.resolve_imports(),
        Step::Macro { call, eager, path, how, derives, force } => {
            names.resolve_macro(*call, *eager, path, *how, derives, *force);
        }
        Step::Derives(call, paths, force) => {
            names.resolve_derives(*call, paths, *force);
        }
        Step::IsThere(call, path, spaces) => {
            names.is_there(*call, path, spaces);
        }
        Step::AddOpen | Step::AddExpansion(..) | Step::SetExpansion(..) | Step::AddContext(..) => {
            step.change(&mut names.contexts);
        }
        Step::Crate(_)
        | Step::Joined(_)
        | Step::Module(_)
        | Step::Children(_)
        | Step::Home(_)
        | Step::Helpers(_)
        | Step::Builtin(_)
        | Step::Lifetimes(_)
        | Step::Loaded(..)
        | Step::Made(..)
        | Step::ConstantInputs(_) => unreachable!("an answer that nobody asked for"),
    }
}

/// Gives the answers that rustc gave before.
pub(super) struct Replay<'a> {
    pub steps: &'a [Step],
    pub next: usize,
}

impl<'a> Replay<'a> {
    pub fn answer(&mut self) -> &'a Step {
        self.next += 1;
        &self.steps[self.next - 1]
    }

    /// The same, after what the answer changed in the contexts.
    pub fn answer_in(&mut self, contexts: &mut Contexts) -> &'a Step {
        loop {
            let step = self.answer();
            if !step.change(contexts) {
                return step;
            }
        }
    }
}

const ANOTHER: &str = "Scalpel asks something else than before";

impl World for Replay<'_> {
    fn crate_named(&mut self, _: Name) -> Option<Def> {
        let Step::Crate(found) = self.answer() else { panic!("{ANOTHER}") };
        *found
    }

    fn joined(&mut self, _: Name, _: Name) -> Name {
        let Step::Joined(name) = self.answer() else { panic!("{ANOTHER}") };
        *name
    }

    fn module(&mut self, _: Def, contexts: &mut Contexts) -> ForeignModule {
        let Step::Module(module) = self.answer_in(contexts) else { panic!("{ANOTHER}") };
        *module
    }

    fn children(&mut self, _: Def, contexts: &mut Contexts) -> Arc<Children> {
        let Step::Children(children) = self.answer_in(contexts) else { panic!("{ANOTHER}") };
        children.clone()
    }

    fn home_of(&mut self, _: Def) -> Def {
        let Step::Home(home) = self.answer() else { panic!("{ANOTHER}") };
        *home
    }

    fn helpers(&mut self, _: Def) -> Vec<Name> {
        let Step::Helpers(helpers) = self.answer() else { panic!("{ANOTHER}") };
        helpers.clone()
    }

    fn builtin(&mut self, _: Def) -> Option<Name> {
        let Step::Builtin(name) = self.answer() else { panic!("{ANOTHER}") };
        *name
    }

    fn constant_inputs(&mut self, _: Def) -> Vec<u32> {
        let Step::ConstantInputs(inputs) = self.answer() else { panic!("{ANOTHER}") };
        inputs.clone()
    }

    fn lifetimes(&mut self, _: Def) -> u32 {
        unreachable!("only the walk over a crate that Scalpel expanded asks for that")
    }
}
