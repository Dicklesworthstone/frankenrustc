//! What the files of the crate declare, as Scalpel finds it by itself (`SCL.08`).
//!
//! [`Walk`](super::walk::Walk) tells Scalpel what stands in rustc's tree. Here Scalpel reads the files, decides every `cfg`
//! and writes the same down on its own. Both lists must be equal, step by step and in the same order. Numbers and contexts
//! differ, but the same one must stand for the same thing everywhere.

use std::collections::{HashMap, HashSet};
use std::fmt::{Display, Write};
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::time::{Duration, Instant};

use frc_scalpel::config::Config;
use frc_scalpel::files::{Directory, Disk, Files};
use frc_scalpel::hygiene::{Context, Expansion, ExpansionData, Hygiene, Transparency};
use frc_scalpel::lex::Edition;
use frc_scalpel::names::{Def, DefKind, Ident, ModuleId, Name, Tree, TreeKind, Use, Uses, Words, WrittenVis};
use frc_scalpel::parse::Gate;
use frc_scalpel::piece::{self, Called, Piece, Rules};
use rustc_attr_ir::RustcVersion;
use rustc_expand::expand::{Invocation, InvocationKind};
use rustc_middle::ty::TyCtxt;
use rustc_session::config::Input;
use rustc_span::def_id::LOCAL_CRATE;
use rustc_span::{BytePos, FileName, RemapPathScopeComponents, Symbol, kw};

use super::replay::Step;

/// What Scalpel found.
pub struct Own {
    pub piece: Piece,
    /// That of the contexts in it.
    hygiene: Hygiene,
    pub files: Files,
    /// rustc's calls, and which ones these are here.
    pub calls: HashMap<Expansion, u32>,
    /// For everything, and for the walk alone when the files were read already.
    pub spent: [Duration; 2],
}

/// What Scalpel has to know before it reads the crate, or why it leaves it to rustc. Without `has_cfg`, nothing is set that
/// `cfg` can ask for.
pub fn rules(
    tcx: TyCtxt<'_>,
    builtins: HashMap<Name, Uses>,
    words: &mut Words,
    has_cfg: bool,
) -> Result<(PathBuf, Rules), String> {
    let Input::File(path) = &tcx.sess.io.input else { return Err("the crate is no file".to_owned()) };
    let RustcVersion { major, minor, patch } = RustcVersion::CURRENT;
    let mut config = Config::new([major, minor, patch]);
    for (name, value) in tcx.sess.config.iter().filter(|_| has_cfg) {
        config.set(name.as_str(), value.as_ref().map(|value| value.as_str()));
    }
    if !tcx.sess.opts.unstable_opts.crate_attr.is_empty() {
        return Err("there are attributes in the command".to_owned());
    }
    if tcx.sess.edition() > rustc_span::edition::Edition::Edition2024 {
        return Err("the edition is not finished".to_owned());
    }
    let edition: Edition = crate::expand::edition(tcx.sess.edition());
    let attributes = rustc_feature::BUILTIN_ATTRIBUTES.iter().map(|name| words.add(name.as_str())).collect();
    let is_test = tcx.sess.is_test_crate();
    let aborts_tests = !tcx.sess.panic_strategy().unwinds() && tcx.sess.opts.unstable_opts.panic_abort_tests;
    let crate_name = tcx.crate_name(LOCAL_CRATE).to_string();
    let mut remaps = Vec::new();
    let options = &tcx.sess.opts;
    if options.remap_path_scope.contains(RemapPathScopeComponents::MACRO) {
        remaps.clone_from(&options.remap_path_prefix);
        let here = std::env::current_dir().ok();
        remaps.extend(here.zip(options.unstable_opts.remap_cwd_prefix.clone()));
    }
    Ok((path.clone(), Rules { config, is_test, aborts_tests, attributes, builtins, edition, crate_name, remaps }))
}

/// The files of the crate.
pub fn walk(tcx: TyCtxt<'_>, builtins: HashMap<Name, Uses>, words: &mut Words, has_cfg: bool) -> Result<Own, String> {
    let (path, rules) = rules(tcx, builtins, words, has_cfg)?;
    let mut hygiene = Hygiene::new(rules.edition);
    let library = hygiene.add_expansion(ExpansionData { call: Context::ROOT, edition: rules.edition });
    let added = [Transparency::Opaque, Transparency::Transparent].map(|how| hygiene.apply(Context::ROOT, library, how));
    let mut spent = [Duration::ZERO; 2];
    let start = Instant::now();
    let mut files = Files::new(rules.edition, Box::new(Disk));
    let root = files.open(&path).map_err(|trouble| format!("{trouble:?}"))?;
    let marks = HashSet::new();
    let mut piece = Piece::default();
    for spent in &mut spent {
        let again = Instant::now();
        let mut walk = piece::Walk::new(&rules, words, &mut files, &marks, Arc::new(Directory::of_root(&path)));
        let result = walk.krate(&root, added);
        piece = walk.finish();
        *spent = again.elapsed();
        result.map_err(|stop| format!("{:?} at token {}", stop.why, stop.token))?;
    }
    spent[0] = start.elapsed() - spent[1];
    if let Some(wrong) = piece.wrong.first() {
        return Err(format!("{wrong:?}"));
    }
    let has = |gate: Gate| tcx.features().enabled(Symbol::intern(&gate.feature()));
    let is_closed = |gate: &Gate| !gate.is_allowed(has);
    if let Some((gate, _)) = piece.gates.iter().find(|(gate, _)| is_closed(gate)) {
        return Err(format!("{gate:?} is not allowed"));
    }
    Ok(Own { piece, hygiene, files, calls: HashMap::new(), spent })
}

/// A step without its numbers and contexts, which stand next to it.
pub struct Line {
    what: String,
    contexts: Vec<Context>,
    /// With their classes, see [`Lines::number`].
    numbers: Vec<(Class, u32)>,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, PartialOrd, Ord)]
pub enum Class {
    Module,
    Def,
    Constructor,
    Import,
    Call,
}

pub struct Lines<'a> {
    words: &'a Words,
    hygiene: &'a Hygiene,
    list: Vec<Line>,
    /// The modules around the next step, by the order in which they were opened.
    around: Vec<u32>,
    opened: u32,
}

impl<'a> Lines<'a> {
    pub fn new(words: &'a Words, hygiene: &'a Hygiene) -> Lines<'a> {
        Lines { words, hygiene, list: Vec::new(), around: vec![0], opened: 0 }
    }

    fn add(&mut self, what: impl Display) -> &mut Self {
        let module = self.around.last().expect("the crate is around all");
        self.list.push(Line { what: format!("{module}: {what}"), contexts: Vec::new(), numbers: Vec::new() });
        self
    }

    fn last(&mut self) -> &mut Line {
        self.list.last_mut().expect("something was added")
    }

    fn with(&mut self, more: impl Display) -> &mut Self {
        _ = write!(self.last().what, " {more}");
        self
    }

    fn context(&mut self, context: Context) -> &mut Self {
        self.last().contexts.push(context);
        self
    }

    /// Who wrote a thing. Only those macros count that are no `macro_rules!`.
    fn place(&mut self, context: Context) -> &mut Self {
        let context = self.hygiene.of_macros(context);
        self.context(context)
    }

    fn number(&mut self, class: Class, number: u32) -> &mut Self {
        self.last().numbers.push((class, number));
        self
    }

    fn ident(&mut self, ident: Ident) -> &mut Self {
        let words = self.words;
        self.with(words.text(ident.name)).context(ident.context)
    }

    fn idents(&mut self, idents: &[Ident]) -> &mut Self {
        self.with(idents.len());
        for &ident in idents {
            self.ident(ident);
        }
        self
    }

    fn def(&mut self, def: Def) -> &mut Self {
        let is_constructor = matches!(def.kind, DefKind::UnitConstructor | DefKind::TupleConstructor);
        self.with(format_args!("{:?}", def.kind));
        self.number(if is_constructor { Class::Constructor } else { Class::Def }, def.number)
    }

    fn vis(&mut self, vis: WrittenVis<'_>) -> &mut Self {
        match vis {
            WrittenVis::Public => self.with("public"),
            WrittenVis::Inherited => self.with("inherited"),
            WrittenVis::In(path) => self.with("in").idents(path),
        }
    }

    fn tree(&mut self, tree: &Tree) -> &mut Self {
        self.idents(&tree.path).place(tree.context).number(Class::Import, tree.number);
        match &tree.kind {
            TreeKind::Simple(None) => self,
            &TreeKind::Simple(Some(rename)) => self.with("as").ident(rename),
            &TreeKind::Glob(star) => self.with("*").context(star),
            TreeKind::Nested(trees) => {
                self.with("{");
                for tree in trees {
                    self.tree(tree);
                }
                self.with("}")
            }
        }
    }

    fn structure<'v>(
        &mut self,
        name: Ident,
        def: Def,
        is_open: bool,
        constructor: Option<(Def, impl Iterator<Item = WrittenVis<'v>>)>,
    ) {
        self.add("structure").ident(name).def(def).with(is_open);
        if let Some((def, fields)) = constructor {
            self.def(def);
            for field in fields {
                self.vis(field);
            }
        }
    }

    fn extern_crate(&mut self, original: Option<Name>, name: Ident, macros: Option<Option<&[Ident]>>, number: u32) {
        let words = self.words;
        self.add("extern crate").with(original.map_or("", |name| words.text(name))).ident(name);
        self.number(Class::Import, number);
        match macros {
            None => {}
            Some(None) => _ = self.with("all macros"),
            Some(Some(names)) => _ = self.with("macros").idents(names),
        }
    }

    fn open(&mut self) {
        self.opened += 1;
        self.around.push(self.opened);
    }

    /// What rustc wants to know about a call.
    pub fn asked(mut self, path: &[Ident], how: Use, derives: &[Vec<Ident>]) -> Vec<Line> {
        self.add(format_args!("{how:?} of")).idents(path).with(derives.len());
        for derive in derives {
            self.idents(derive);
        }
        self.list
    }

    /// The first call of the piece has the number `first`.
    pub fn ours(mut self, piece: &Piece, first: u32) -> Vec<Line> {
        for step in &piece.steps {
            use piece::Step::*;
            if let Declare { vis, .. }
            | Structure { vis, .. }
            | OpenModule { vis, .. }
            | Use(_, vis)
            | ExternCrate { vis, .. }
            | MacroItem { vis, .. }
            | Visibility(vis) = step
            {
                self.add("visibility").vis(piece.written(vis));
            }
            match step {
                &ItemCall(call) => _ = self.add("item call").number(Class::Call, first + call),
                &Call(call, declares) => {
                    self.add("call").with(declares).number(Class::Call, first + call);
                }
                &AttributeCall(call) => _ = self.add("call in an attribute").number(Class::Call, first + call),
                Visibility(_) => {}
                &Declare { name, space, def, .. } => {
                    self.add("declare").ident(name).with(format_args!("{space:?}")).def(def);
                }
                Structure { name, def, is_non_exhaustive, constructor, .. } => {
                    let constructor = constructor.as_ref().map(|(def, fields)| {
                        let fields = &piece.fields[fields.start as usize..fields.end as usize];
                        (*def, fields.iter().map(|field| piece.written(field)))
                    });
                    self.structure(*name, *def, *is_non_exhaustive, constructor);
                }
                &OpenModule { name, def, context, no_prelude, .. } => {
                    self.add("module").ident(name).def(def).place(context).with(no_prelude);
                    self.open();
                }
                &OpenBlock(context, _) => {
                    self.add("block").place(context);
                    self.open();
                }
                Close => _ = self.around.pop(),
                CloseAndKeep => {
                    self.around.pop();
                    self.add("keep");
                }
                Use(tree, _) => _ = self.add("use").tree(&piece.uses[*tree as usize]),
                UsePrelude(tree) => {
                    self.add("visibility inherited");
                    self.add("use prelude").tree(&piece.uses[*tree as usize]);
                }
                ExternCrate { original, name, macros, number, .. } => {
                    let macros = macros.as_ref().map(|names| names.as_ref().map(|names| piece.list(names)));
                    self.extern_crate(*original, *name, macros, *number);
                }
                &MacroRules { name, def, is_exported } => {
                    self.add("macro_rules").ident(name).def(def).with(is_exported);
                }
                &MacroItem { name, def, .. } => _ = self.add("macro").ident(name).def(def),
                &ProceduralMacro { name, def, .. } => _ = self.add("procedural macro").ident(name).def(def),
                &Attribute(name) => _ = self.add("attribute").ident(name),
            }
        }
        self.list
    }

    /// `module` is the one around all.
    pub fn theirs(mut self, steps: &[Step], module: ModuleId) -> Vec<Line> {
        // rustc's walk does not say where a module ends.
        let mut modules = vec![module];
        for step in steps {
            let Some(place) = step.place() else { continue };
            match modules.iter().position(|&module| module == place.module) {
                Some(at) => modules.truncate(at + 1),
                None => {
                    self.around.truncate(modules.len());
                    modules.push(place.module);
                    self.around.push(self.opened);
                }
            }
            self.around.truncate(modules.len());
            match step {
                Step::ItemCall(_, call) => _ = self.add("item call").number(Class::Call, call.0),
                Step::Call(_, call, declares) => {
                    self.add("call").with(declares).number(Class::Call, call.0);
                }
                Step::AttributeCall(_, call) => _ = self.add("call in an attribute").number(Class::Call, call.0),
                Step::Visibility(_, vis) => _ = self.add("visibility").vis(vis.written()),
                &Step::Declare(_, name, space, def, _) => {
                    self.add("declare").ident(name).with(format_args!("{space:?}")).def(def);
                }
                Step::Structure(_, name, def, _, is_open, constructor) => {
                    let constructor =
                        constructor.as_ref().map(|(def, fields)| (*def, fields.iter().map(|field| field.written())));
                    self.structure(*name, *def, *is_open, constructor);
                }
                &Step::OpenModule(_, name, def, _, context, no_prelude) => {
                    self.add("module").ident(name).def(def).place(context).with(no_prelude);
                    self.opened += 1;
                }
                &Step::OpenBlock(_, context) => {
                    self.add("block").place(context);
                    self.opened += 1;
                }
                Step::Keep(_) => _ = self.add("keep"),
                Step::UseItem(_, tree, _) => _ = self.add("use").tree(tree),
                Step::UsePrelude(_, tree) => _ = self.add("use prelude").tree(tree),
                Step::ExternCrate(_, original, name, _, macros, number) => {
                    self.extern_crate(*original, *name, macros.as_ref().map(Option::as_deref), *number);
                }
                &Step::MacroRules(_, name, def, is_exported) => {
                    self.add("macro_rules").ident(name).def(def).with(is_exported);
                }
                &Step::MacroItem(_, name, def, _) => _ = self.add("macro").ident(name).def(def),
                &Step::ProceduralMacro(_, name, def, _) => _ = self.add("procedural macro").ident(name).def(def),
                &Step::Attribute(_, name) => _ = self.add("attribute").ident(name),
                _ => unreachable!("only these have a place"),
            }
        }
        self.list
    }
}

/// Things of one list and those of the other that they stand for.
pub struct Pairs<T> {
    pub there: HashMap<T, T>,
    pub back: HashMap<T, T>,
}

impl<T: Copy + Eq + std::hash::Hash> Pairs<T> {
    pub fn new(known: impl IntoIterator<Item = T>) -> Pairs<T> {
        let there: HashMap<T, T> = known.into_iter().map(|same| (same, same)).collect();
        Pairs { back: there.clone(), there }
    }

    /// Whether these two can be the same.
    pub fn are(&mut self, ours: T, theirs: T) -> bool {
        *self.there.entry(ours).or_insert(theirs) == theirs && *self.back.entry(theirs).or_insert(ours) == ours
    }
}

/// Compares two lists, and learns what in one is what in the other. The error is the first place where they differ.
pub fn compare(
    ours: &[Line],
    theirs: &[Line],
    contexts: &mut Pairs<Context>,
    numbers: &mut Pairs<(Class, u32)>,
) -> Result<(), String> {
    for at in 0..ours.len().max(theirs.len()) {
        let what = |lines: &[Line]| lines.get(at).map_or("nothing".to_owned(), |line| line.what.clone());
        let is_same = match (ours.get(at), theirs.get(at)) {
            (Some(ours), Some(theirs)) => {
                ours.what == theirs.what
                    && ours.contexts.len() == theirs.contexts.len()
                    && ours.numbers.len() == theirs.numbers.len()
                    && ours.contexts.iter().zip(&theirs.contexts).all(|(&ours, &theirs)| contexts.are(ours, theirs))
                    && ours.numbers.iter().zip(&theirs.numbers).all(|(&ours, &theirs)| numbers.are(ours, theirs))
            }
            _ => false,
        };
        if !is_same {
            let before: Vec<_> = ours[at.saturating_sub(3).min(ours.len())..at.min(ours.len())]
                .iter()
                .map(|line| line.what.as_str())
                .collect();
            let after = |lines: &[Line]| lines.get(at + 1).map_or(String::new(), |line| line.what.clone());
            return Err(format!(
                "step {at} of {} and {}: {:?} then {:?}, and in rustc {:?} then {:?}; before it {before:?}",
                ours.len(),
                theirs.len(),
                what(ours),
                after(ours),
                what(theirs),
                after(theirs),
            ));
        }
    }
    Ok(())
}

impl Own {
    /// Returns how many steps there are, or the first place where they differ.
    pub fn compare(&mut self, steps: &[Step], words: &Words, hygiene: &Hygiene) -> Result<usize, String> {
        let ours = Lines::new(words, &self.hygiene).ours(&self.piece, 0);
        let mut numbers = Pairs::new([(Class::Module, 0)]);
        let theirs = Lines::new(words, hygiene).theirs(steps, ModuleId::ROOT);
        compare(&ours, &theirs, &mut Pairs::new([Context::ROOT]), &mut numbers)?;
        let calls = numbers.back.into_iter().filter(|&((class, _), _)| class == Class::Call);
        self.calls = calls.map(|((_, theirs), (_, ours))| (Expansion(theirs), ours)).collect();
        Ok(ours.len())
    }

    /// Whether a call is the same one in rustc, or what is different.
    pub fn compare_call(
        &self,
        tcx: TyCtxt<'_>,
        expansion: Expansion,
        call: &Invocation,
        path: &[Ident],
        how: Use,
        derives: &[Vec<Ident>],
    ) -> Option<Result<(), String>> {
        let ours = &self.piece.calls[*self.calls.get(&expansion)? as usize];
        let (text, token, our_how, our_derives) = match &ours.what {
            Called::Bang { group } => (ours.input, *group, Use::Call, 0..0),
            Called::Attribute { text, token, derives, .. } => (*text, *token, ours.how(), derives.clone()),
            Called::Derive { .. } => return Some(Err("no file has the call of a derive".to_owned())),
        };
        let file = &self.files.list[text as usize];
        let start = match &call.kind {
            InvocationKind::Bang { mac, .. } => mac.args.dspan.open.lo(),
            InvocationKind::Attr { attr, .. } => {
                let segments = &attr.get_normal_item().path.segments;
                let first = segments.iter().find(|segment| segment.ident.name != kw::PathRoot);
                first.expect("a path has a name").ident.span.lo()
            }
            _ => return Some(Err("rustc has another kind of call here".to_owned())),
        };
        let our_derives = &self.piece.paths[our_derives.start as usize..our_derives.end as usize];
        let our_derives: Vec<_> = our_derives.iter().map(|path| self.piece.list(path)).collect();
        let is_same = is_at(tcx, start, &file.path, file.tokens.starts[token as usize] - file.base)
            && self.piece.list(&ours.path) == path
            && our_how == how
            && our_derives == derives;
        Some(if is_same {
            Ok(())
        } else {
            let place = tcx.sess.source_map().span_to_diagnostic_string(call.span());
            Err(format!("{ours:?} {our_how:?} {our_derives:?}, and at {place} in rustc {path:?} {how:?} {derives:?}"))
        })
    }
}

fn is_at(tcx: TyCtxt<'_>, start: BytePos, path: &Path, byte: u32) -> bool {
    let place = tcx.sess.source_map().lookup_byte_offset(start);
    let FileName::Real(name) = &place.sf.name else { return false };
    name.local_path() == Some(path) && place.pos.0 == byte
}
