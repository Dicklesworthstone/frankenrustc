//! The whole crate, as Scalpel expands it by itself (`SCL.08`).
//!
//! When rustc is done, Scalpel starts again at the first file. It reads the macros of other crates from their metadata, and
//! gets what the functions of macro crates made for rustc. Each piece of the crate must say the same as the piece that rustc
//! made of the same call, and in the end all names must mean the same, also those in signatures and bodies.

use std::collections::{BTreeMap, HashMap, HashSet};
use std::fs;
use std::ops::Range;
use std::path::Path;
use std::sync::Arc;
use std::time::{Duration, Instant};

use frc_scalpel::expand::{Crate, Left, Literal, Loaded, Meanings as OurMeanings, Others, What};
use frc_scalpel::files::{Disk, Files};
use frc_scalpel::format::{self, Align, Count, Hex, How, Sign};
use frc_scalpel::hygiene::{Context, Expansion, Hygiene, Transparency as OurTransparency};
use frc_scalpel::lex::{Edition, lex};
use frc_scalpel::literal;
use frc_scalpel::macros::{Definition, Output, define};
use frc_scalpel::names::{
    Children, Contexts, Def, DefKind, Fault, ForeignModule, Home, Ident, Link, Lint, Meaning, ModuleId, Name, Named,
    Names, Use, Vis, Words, World,
};
use frc_scalpel::piece::{Called, Piece, Rules, Value};
use frc_scalpel::print::plain;
use frc_scalpel::text::Text;
use frc_scalpel::token::{Kind, Sources, Texts};
use rustc_ast::literal::LitError;
use rustc_ast::tokenstream::TokenStream;
use rustc_ast::{
    FormatAlignment, FormatArgPosition, FormatArgsPiece, FormatCount, FormatDebugHex, FormatOptions, FormatSign,
    FormatTrait, LitFloatType, LitIntType, LitKind, UintTy,
};
use rustc_attr_ir::find_attr;
use rustc_data_structures::fx::FxHashMap;
use rustc_metadata::creader::{CStore, LoadedMacro};
use rustc_session::config::FmtDebug;
use rustc_span::hygiene::{ExpnId, LocalExpnId, Transparency};
use rustc_span::{Span, Symbol};
use rustc_structures::CrateType;

use super::Wrong;
use super::again::{Again, Measured};
use super::bodies::{self, Events, Meanings};
use super::kept;
use super::lifetimes;
use super::outside::{Facts, Outside};
use super::own::{Class, Lines, Pairs, compare};
use super::replay::{Setup, Step};
use crate::expand::{Written, edition, write};

/// What rustc did.
pub struct Theirs<'a, 'tcx> {
    pub names: &'a Names<Outside<'tcx>>,
    /// For each expansion the module where it stands, and what it says in the log.
    pub pieces: &'a FxHashMap<Expansion, (ModuleId, Range<usize>)>,
    /// What the compiler put behind the crate.
    pub harness: Option<&'a (ModuleId, Range<usize>)>,
    /// Before the signatures and bodies, and in them.
    pub faults: [&'a [Fault]; 2],
    pub lints: [&'a [(Lint, Name)]; 2],
    pub calls: &'a FxHashMap<Expansion, Asked>,
    /// What the functions of macro crates made.
    pub made: &'a FxHashMap<LocalExpnId, TokenStream>,
    pub modules: &'a [(Def, Vec<Named>)],
    pub imports: &'a [(u32, [Option<Def>; 3])],
    pub meanings: &'a Meanings,
    pub events: &'a Events,
}

/// What rustc wanted to know about a call.
pub struct Asked {
    pub path: Vec<Ident>,
    pub how: Use,
    pub derives: Vec<Vec<Ident>>,
}

/// What came out.
#[derive(Default)]
pub struct Outcome {
    pub pieces: usize,
    pub steps: usize,
    /// Names in signatures and bodies.
    pub names: usize,
    /// Literals that say the same there, those of them that a macro made, and those that Scalpel does not know.
    pub literals: [usize; 3],
    /// Derives of the compiler that wrote the same.
    pub derived: usize,
    /// There is nothing if something else is different.
    pub lifetimes: Option<lifetimes::Found>,
    /// What the expansion took, and the walk through signatures and bodies.
    pub spent: [Duration; 2],
    /// The same without rustc and without comparing, see [`again`].
    pub again: Measured,
    /// Why Scalpel leaves the crate to rustc.
    pub left: Option<String>,
    pub findings: Vec<(&'static str, String)>,
}

/// The rest of the world for Scalpel, which compares each piece on its way.
struct Alone<'a, 'tcx> {
    world: Outside<'tcx>,
    theirs: &'a Theirs<'a, 'tcx>,
    /// The calls of rustc by their numbers there.
    ids: FxHashMap<Expansion, LocalExpnId>,
    contexts: Pairs<Context>,
    numbers: Pairs<(Class, u32)>,
    derives: HashSet<Expansion>,
    edition: Edition,
    /// So many literals of rustc were compared.
    literals: usize,
    /// The unstable features that Scalpel asked for.
    features: HashMap<String, bool>,
    result: Outcome,
}

/// Expands the crate and compares.
pub fn expand<'tcx>(
    root: &Path,
    world: Outside<'tcx>,
    setup: &Setup,
    rules: &Rules,
    theirs: &Theirs<'_, 'tcx>,
) -> (Outcome, Option<kept::Found<'tcx>>) {
    let options = &world.tcx.sess.opts.unstable_opts;
    if options.fmt_debug != FmtDebug::Full || !options.flatten_format_args {
        // These change what `Debug` and formats become.
        let left = Some("an option for formats that Scalpel does not know".to_owned());
        return (Outcome { left, ..Outcome::default() }, None);
    }
    let ids = theirs.names.world.local_expansions().map(|(id, expansion)| (expansion, id)).collect();
    let deepest = world.tcx.recursion_limit().0.try_into().unwrap_or(u32::MAX);
    let alone = Alone {
        world,
        theirs,
        ids,
        contexts: Pairs::new([Context::ROOT]),
        numbers: Pairs::new([(Class::Module, 0), (Class::Def, 0), (Class::Call, 0)]),
        derives: HashSet::new(),
        edition: setup.edition,
        literals: 0,
        features: HashMap::new(),
        result: Outcome::default(),
    };
    let files = Files::new(setup.edition, Box::new(Disk));
    let start = Instant::now();
    let mut krate = Crate::new(alone, &setup.options(), rules, files, deepest);
    let left = krate.expand(root);
    krate.names.finish();
    let mut spent = [start.elapsed(), Duration::ZERO];
    let mut meanings = None;
    if let Err(left) = left {
        let mut why = format!("{left:?} at {}", krate.names.world.place(krate.last));
        if let Left::Syntax(stop) = left {
            why += &around(&krate, stop.token as usize);
        }
        krate.names.world.result.left = Some(why);
    } else if krate.names.world.result.findings.is_empty() {
        compare_all(&mut krate, theirs);
        if krate.names.world.result.findings.is_empty() {
            (spent[1], meanings) = compare_bodies(&mut krate, theirs);
        }
    }
    let mut again = Measured::default();
    if let Some(meanings) = &meanings
        && super::tries() > 0
    {
        let Alone { world, features, .. } = &krate.names.world;
        let (steps, words) = (world.log.as_slice(), &world.words);
        let once_more = Again { root, setup, rules, deepest, steps, features, words };
        match once_more.measure(super::tries(), |result| result.is_of(&krate, meanings)) {
            Ok(measured) => again = measured,
            Err(what) => krate.names.world.result.findings.push(("another result in a replay", what)),
        }
    }
    let outcome = Outcome { spent, again, ..std::mem::take(&mut krate.names.world.result) };
    let found = meanings.map(|meanings| {
        let (expanded, alone) = krate.finish(meanings);
        kept::Found { expanded, world: alone.world, numbers: alone.numbers }
    });
    (outcome, found)
}

/// The last tokens that a macro made, up to one that the parser did not like.
fn around(krate: &Crate<'_, Alone<'_, '_>>, token: usize) -> String {
    let all = &krate.output.tokens.list;
    let ends = all.iter().take(all.len().saturating_sub(1)).rposition(|token| token.kind == Kind::Eof);
    let first = ends.map_or(0, |end| end + 1);
    let view = krate.output.view(first..all.len(), Texts::All(&krate.files.texts));
    let shown = token.saturating_sub(12)..(token + 4).min(view.list.len());
    shown.map(|at| format!(" {}", view.text(at as u32))).collect()
}

impl Alone<'_, '_> {
    fn find(&mut self, class: &'static str, what: String) {
        self.result.findings.push((class, what));
    }

    /// Where a call stands, for a person.
    fn place(&self, expansion: Expansion) -> String {
        let there = self.numbers.there.get(&(Class::Call, expansion.0));
        let id = there.and_then(|&(_, there)| self.ids.get(&Expansion(there)));
        id.map_or("the crate".to_owned(), |id| {
            let data = id.expn_data();
            let place = self.world.tcx.sess.source_map().span_to_diagnostic_string(data.call_site);
            format!("{} at {place}", data.kind.descr())
        })
    }

    /// Writes tokens of rustc down.
    fn write(
        &mut self,
        tokens: &TokenStream,
        edition: Edition,
        files: &mut Files,
        contexts: &mut Contexts,
    ) -> Result<Written, Left> {
        let world = &mut self.world;
        let mut is_too_large = false;
        let base = |text: &Arc<Text>| {
            let base = files.add_text(text.clone());
            is_too_large = base.is_none();
            base.unwrap_or(0)
        };
        let written = write(tokens, edition, &mut |context| world.context(context, contexts), base);
        if is_too_large { Err(Left::TooLarge) } else { written.map_err(|why| Left::Unknown(why.to_owned())) }
    }

    /// A macro of another crate, from its metadata.
    fn load_macro(&mut self, of_macro: Def, files: &mut Files, contexts: &mut Contexts) -> Result<Loaded, Left> {
        let (tcx, def) = (self.world.tcx, self.world.def_id(of_macro));
        let loaded = CStore::from_tcx(tcx).load_macro_untracked(tcx, def);
        let (definition, attributes, their_edition) = match loaded {
            LoadedMacro::ProcMacro(extension) => {
                let edition = edition(extension.edition);
                return Ok(Loaded { what: What::Function, edition, is_local_inside: false, allows: [].into() });
            }
            LoadedMacro::MacroDef { def, attrs, edition, .. } => (def, attrs, edition),
        };
        let edition = edition(their_edition);
        let what = match self.world.facts(of_macro).builtin {
            Some(name) => What::Compiler(name),
            None => {
                let written = self.write(&definition.body.tokens, edition, files, contexts)?;
                let how = find_attr!(&attributes, RustcMacroTransparency(how) => *how);
                let len = written.tokens.len();
                let sources = Sources { texts: Texts::All(&files.texts), made: "" };
                let definition = Definition {
                    tokens: written.tokens.view(0..len, sources),
                    from: 0,
                    to: len as u32 - 1,
                    edition,
                    is_macro_rules: definition.macro_rules,
                    transparency: match how.unwrap_or(Transparency::fallback(definition.macro_rules)) {
                        Transparency::Transparent => OurTransparency::Transparent,
                        Transparency::SemiOpaque => OurTransparency::SemiOpaque,
                        Transparency::Opaque => OurTransparency::Opaque,
                    },
                };
                What::Rules(Arc::new(define(definition, &contexts.hygiene).map_err(Left::Definition)?))
            }
        };
        let allows = find_attr!(&attributes, AllowInternalUnstable(features, _) => {
            features.iter().map(|&(feature, _)| feature).collect::<Vec<_>>()
        });
        let allows = allows.unwrap_or_default().into_iter().map(|feature| self.world.name(feature)).collect();
        let is_local_inside = find_attr!(&attributes, MacroExport { local_inner_macros, .. } => *local_inner_macros);
        Ok(Loaded { what, edition, is_local_inside: is_local_inside.unwrap_or(false), allows })
    }

    /// Compares a piece with that of the same call in rustc.
    fn compare(
        &mut self,
        expansion: Expansion,
        first: Expansion,
        piece: &Piece,
        hygiene: &Hygiene,
    ) -> Result<(), String> {
        let theirs = self.theirs;
        let (log, words) = (&theirs.names.world.log, &theirs.names.world.words);
        let &(_, there) = self.numbers.there.get(&(Class::Call, expansion.0)).ok_or("rustc has no such call")?;
        let is_harness = expansion == Expansion::ROOT && self.result.pieces > 0;
        let made = if is_harness { theirs.harness } else { theirs.pieces.get(&Expansion(there)) };
        let (module, steps) = made.ok_or("rustc made nothing of it")?;
        let steps = &log[steps.clone()];
        self.result.pieces += 1;
        if piece.steps.is_empty() && self.derives.contains(&expansion) {
            // Scalpel does not write down what a derive of the compiler makes, because it says nothing about names. What
            // the types of fields call is called there once more.
            let is_nothing = |step: &Step| matches!(step, Step::Visibility(..) | Step::Attribute(..) | Step::Call(..));
            return match steps.iter().filter(|step| step.place().is_some()).all(is_nothing) {
                true => Ok(()),
                false => Err("a derive of the compiler declares something".to_owned()),
            };
        }
        let ours = Lines::new(&self.world.words, hygiene).ours(piece, first.0);
        let their_lines = Lines::new(words, &theirs.names.contexts.hygiene).theirs(steps, *module);
        compare(&ours, &their_lines, &mut self.contexts, &mut self.numbers)?;
        self.result.steps += ours.len();
        for (call, at) in piece.calls.iter().zip(first.0..) {
            let &(_, there) = self.numbers.there.get(&(Class::Call, at)).ok_or("a call that stands nowhere")?;
            let there = Expansion(there);
            self.world.know(self.ids[&there].to_expn_id(), Expansion(at));
            let mut derives = Vec::new();
            match &call.what {
                Called::Attribute { derives: paths, .. } => {
                    let paths = &piece.paths[paths.start as usize..paths.end as usize];
                    derives.extend(paths.iter().map(|path| piece.list(path).to_vec()));
                }
                Called::Derive { .. } => _ = self.derives.insert(Expansion(at)),
                Called::Bang { .. } => {}
            }
            // rustc does not ask for all of them if there are errors.
            let Some(asked) = theirs.calls.get(&there) else { continue };
            let ours = Lines::new(&self.world.words, hygiene).asked(piece.list(&call.path), call.how(), &derives);
            let their_lines =
                Lines::new(words, &theirs.names.contexts.hygiene).asked(&asked.path, asked.how, &asked.derives);
            compare(&ours, &their_lines, &mut self.contexts, &mut self.numbers)?;
        }
        Ok(())
    }
}

impl World for Alone<'_, '_> {
    fn crate_named(&mut self, name: Name) -> Option<Def> {
        self.world.crate_named(name)
    }

    fn joined(&mut self, outer: Name, inner: Name) -> Name {
        self.world.joined(outer, inner)
    }

    fn module(&mut self, module: Def, contexts: &mut Contexts) -> ForeignModule {
        self.world.module(module, contexts)
    }

    fn children(&mut self, module: Def, contexts: &mut Contexts) -> Arc<Children> {
        self.world.children(module, contexts)
    }

    fn home_of(&mut self, of_macro: Def) -> Def {
        self.world.home_of(of_macro)
    }

    fn helpers(&mut self, of_macro: Def) -> Vec<Name> {
        self.world.helpers(of_macro)
    }

    fn builtin(&mut self, of_macro: Def) -> Option<Name> {
        self.world.builtin(of_macro)
    }

    fn constant_inputs(&mut self, function: Def) -> Vec<u32> {
        self.world.constant_inputs(function)
    }

    fn lifetimes(&mut self, of: Def) -> u32 {
        let count = self.world.lifetimes(of);
        self.world.log.push(Step::Lifetimes(count));
        count
    }
}

impl Others for Alone<'_, '_> {
    fn words(&mut self) -> &mut Words {
        &mut self.world.words
    }

    fn load(&mut self, of_macro: Def, files: &mut Files, contexts: &mut Contexts) -> Result<Loaded, Left> {
        let before = files.texts.len();
        let loaded = self.load_macro(of_macro, files, contexts)?;
        self.world.log.push(Step::Loaded(added(files, before), loaded.clone()));
        Ok(loaded)
    }

    fn run(
        &mut self,
        call: Expansion,
        files: &mut Files,
        contexts: &mut Contexts,
        output: &mut Output,
    ) -> Result<Range<usize>, Left> {
        let there = self.numbers.there.get(&(Class::Call, call.0));
        let id = there.and_then(|&(_, there)| self.ids.get(&Expansion(there)));
        let Some(tokens) = id.and_then(|id| self.theirs.made.get(id)) else {
            return Err(Left::Unknown("a function that made nothing in rustc".to_owned()));
        };
        let before = files.texts.len();
        let written = self.write(tokens, self.edition, files, contexts)?;
        let first = output.tokens.len();
        output.tokens.list.extend_from_slice(&written.tokens.list);
        output.tokens.starts.extend_from_slice(&written.tokens.starts);
        output.tokens.marks.extend_from_slice(&written.tokens.marks);
        self.world.log.push(Step::Made(added(files, before), written.tokens));
        Ok(first..output.tokens.len())
    }

    fn declare(&mut self, of_macro: Def, builtin: Name, helpers: &[Name]) {
        self.world.add_macro(of_macro, Facts { helpers: helpers.to_vec(), builtin: Some(builtin) });
    }

    fn variable(&mut self, name: &str) -> Option<String> {
        std::env::var(name).ok()
    }

    fn has_feature(&mut self, name: &str) -> bool {
        let has = self.world.tcx.features().enabled(Symbol::intern(name));
        *self.features.entry(name.to_owned()).or_insert(has)
    }

    fn literal(&mut self, ours: Literal<'_>) {
        // After the first difference, nothing says what belongs together.
        if !self.result.findings.is_empty() {
            return;
        }
        let there = self.theirs.events.literals.get(self.literals);
        self.literals += 1;
        let place = || {
            let place = |(_, span): &(_, Span)| self.world.tcx.sess.source_map().span_to_diagnostic_string(*span);
            there.map_or("the end".to_owned(), place)
        };
        let [same, made, unknown] = &mut self.result.literals;
        let what = match (says_same(ours, there.map(|(literal, _)| literal)), ours) {
            (Ok(true), _) => {
                *same += 1;
                *made += usize::from(matches!(ours, Literal::Value(_)));
                return;
            }
            (Ok(false), _) => {
                *unknown += 1;
                return;
            }
            (Err(theirs), Literal::Token(tokens, token)) => {
                format!("{}: {}, and {theirs} in rustc", place(), tokens.text(token))
            }
            (Err(theirs), Literal::Value(value)) => format!("{}: {value:?}, and {theirs} in rustc", place()),
            (Err(theirs), Literal::Format(pieces)) => format!("{}: {pieces:?}, and {theirs} in rustc", place()),
        };
        self.find("another literal alone", what);
    }

    fn taken(&mut self, expansion: Expansion, first: Option<Expansion>, piece: &Piece, contexts: &Contexts) {
        // After the first difference, nothing says what belongs together.
        if self.result.findings.is_empty()
            && let Err(what) = self.compare(expansion, first.unwrap_or(Expansion::ROOT), piece, &contexts.hygiene)
        {
            let place = self.place(expansion);
            self.find("another piece", format!("{place}: {what}"));
        }
    }
}

/// The texts that were added since there were so many.
fn added(files: &Files, before: usize) -> Vec<Arc<Text>> {
    files.texts[before..].iter().map(|(_, text)| text.clone()).collect()
}

/// Whether a literal is the same in both, or `false` if Scalpel does not know what it says. If it is not, this shows what
/// rustc has.
fn says_same(ours: Literal<'_>, theirs: Option<&bodies::Literal>) -> Result<bool, String> {
    let Some(theirs) = theirs else { return Err("nothing".to_owned()) };
    let written = match theirs {
        &bodies::Literal::Written(written) => written,
        bodies::Literal::Format(theirs) => {
            let theirs: Vec<_> = theirs.iter().map(piece_of_rustc).collect();
            return if matches!(ours, Literal::Format(ours) if ours == theirs) {
                Ok(true)
            } else {
                Err(format!("{theirs:?}"))
            };
        }
        bodies::Literal::Bytes(bytes) => {
            return match ours {
                Literal::Value(Value::BytesOf(path))
                    if fs::read(path).is_ok_and(|ours| ours == bytes.as_byte_str()) =>
                {
                    Ok(true)
                }
                _ => Err(format!("{} bytes", bytes.as_byte_str().len())),
            };
        }
    };
    let value = LitKind::from_token_lit(written);
    let text = || if let Ok(LitKind::Str(text, _)) = value { Some(text) } else { None };
    let is_text = |ours: &str| text().is_some_and(|text| text.as_str() == ours);
    let is_same = match ours {
        Literal::Token(tokens, token) => {
            let what = tokens.list[token as usize];
            if what.is_unknown() {
                return Ok(false);
            }
            // A text can be written in more than one way: rustc does not copy what it says in documentation or `#[ignore]`.
            let is_same = text().is_some() || written.to_string() == tokens.text(token);
            is_same && means_same(literal::value(tokens, token), &value)
        }
        Literal::Value(Value::Text(text)) => is_text(text),
        Literal::Value(Value::Bytes(bytes)) => means_same(Some(literal::Meaning::Bytes(bytes.into())), &value),
        Literal::Value(Value::TextOf(path)) => fs::read_to_string(path).is_ok_and(|text| is_text(&text)),
        Literal::Value(&Value::Number(number)) => {
            matches!(value, Ok(LitKind::Int(theirs, LitIntType::Unsigned(UintTy::U32))) if theirs.0 == number.into())
        }
        Literal::Value(&Value::Bool(ours)) => matches!(value, Ok(LitKind::Bool(theirs)) if theirs == ours),
        Literal::Value(Value::Unknown) if matches!(value, Ok(LitKind::Str(..))) => return Ok(false),
        Literal::Value(Value::UnknownNumber)
            if matches!(value, Ok(LitKind::Int(_, LitIntType::Unsigned(UintTy::U32)))) =>
        {
            return Ok(false);
        }
        Literal::Value(
            Value::Unknown | Value::UnknownNumber | Value::BytesOf(_) | Value::Literal(_) | Value::Other,
        )
        | Literal::Format(_) => false,
    };
    if is_same { Ok(true) } else { Err(written.to_string()) }
}

/// Whether a literal has the same value in both. It has none if something is wrong with it.
fn means_same(ours: Option<literal::Meaning<'_>>, theirs: &Result<LitKind, LitError>) -> bool {
    match (ours, theirs) {
        (None, Err(_)) => true,
        (Some(ours), Ok(theirs)) => match (ours, theirs) {
            (literal::Meaning::Text(ours), LitKind::Str(theirs, _)) => ours == theirs.as_str(),
            (literal::Meaning::Bytes(ours), LitKind::ByteStr(theirs, _)) => &*ours == theirs.as_byte_str(),
            (literal::Meaning::CText(ours), LitKind::CStr(theirs, _)) => ours == theirs.as_byte_str(),
            (literal::Meaning::Byte(ours), LitKind::Byte(theirs)) => ours == *theirs,
            (literal::Meaning::Char(ours), LitKind::Char(theirs)) => ours == *theirs,
            (literal::Meaning::Bool(ours), LitKind::Bool(theirs)) => ours == *theirs,
            (literal::Meaning::Int(ours, suffix), LitKind::Int(theirs, ty)) => {
                let ty = match ty {
                    LitIntType::Signed(ty) => ty.name_str(),
                    LitIntType::Unsigned(ty) => ty.name_str(),
                    LitIntType::Unsuffixed => "",
                };
                ours == theirs.0 && suffix == ty
            }
            (literal::Meaning::Float(ours, suffix), LitKind::Float(theirs, ty)) => {
                let ty = if let LitFloatType::Suffixed(ty) = ty { ty.name_str() } else { "" };
                ours == theirs.as_str() && suffix == ty
            }
            _ => false,
        },
        _ => false,
    }
}

/// A part of a format in our terms.
fn piece_of_rustc(piece: &FormatArgsPiece) -> format::Piece {
    let place = match piece {
        FormatArgsPiece::Literal(text) => return format::Piece::Text(text.to_string()),
        FormatArgsPiece::Placeholder(place) => place,
    };
    let number = |of: &FormatArgPosition| of.index.unwrap_or(usize::MAX) as u32;
    let count = |count: &FormatCount| match count {
        &FormatCount::Literal(number) => Count::Is(number),
        FormatCount::Argument(of) => Count::Of(number(of)),
    };
    let FormatOptions { width, precision, alignment, fill, sign, alternate, zero_pad, debug_hex } =
        &place.format_options;
    format::Piece::Argument(format::Argument {
        what: number(&place.argument),
        fill: *fill,
        align: alignment.map(|align| match align {
            FormatAlignment::Left => Align::Left,
            FormatAlignment::Right => Align::Right,
            FormatAlignment::Center => Align::Center,
        }),
        sign: sign.map(|sign| match sign {
            FormatSign::Plus => Sign::Plus,
            FormatSign::Minus => Sign::Minus,
        }),
        is_alternate: *alternate,
        has_zeros: *zero_pad,
        hex: debug_hex.map(|hex| match hex {
            FormatDebugHex::Lower => Hex::Lower,
            FormatDebugHex::Upper => Hex::Upper,
        }),
        width: width.as_ref().map(count),
        precision: precision.as_ref().map(count),
        how: match place.format_trait {
            FormatTrait::Display => How::Display,
            FormatTrait::Debug => How::Debug,
            FormatTrait::LowerExp => How::LowerExp,
            FormatTrait::UpperExp => How::UpperExp,
            FormatTrait::Octal => How::Octal,
            FormatTrait::Pointer => How::Pointer,
            FormatTrait::Binary => How::Binary,
            FormatTrait::LowerHex => How::LowerHex,
            FormatTrait::UpperHex => How::UpperHex,
        },
    })
}

/// How things are called in one of the two, so that both can be compared.
struct Shown<'a, 'tcx> {
    world: &'a Outside<'tcx>,
    /// The number of the same thing in rustc.
    pairs: Option<&'a Pairs<(Class, u32)>>,
}

impl Shown<'_, '_> {
    fn number(&self, class: Class, number: u32) -> String {
        let Some(pairs) = self.pairs else { return number.to_string() };
        pairs.there.get(&(class, number)).map_or(format!("only here {number}"), |(_, there)| there.to_string())
    }

    fn def(&self, def: Def) -> String {
        let what = match def.kind {
            DefKind::Primitive | DefKind::Builtin | DefKind::OpenCrate => self.word(Name(def.number)).to_owned(),
            DefKind::Tool | DefKind::OfTool | DefKind::Helper | DefKind::EarlyHelper | DefKind::Error => String::new(),
            _ if self.world.is_foreign(def) => {
                let id = self.world.def_id(def);
                self.world.tcx.def_path_debug_str(id)
            }
            DefKind::UnitConstructor | DefKind::TupleConstructor => self.number(Class::Constructor, def.number),
            _ => self.number(Class::Def, def.number),
        };
        format!("{:?} {what}", def.kind)
    }

    fn word(&self, name: Name) -> &str {
        self.world.words.text(name)
    }

    fn meaning(&self, meaning: &Meaning, def_of: &dyn Fn(ModuleId) -> Def) -> String {
        let vis = match meaning.vis {
            Vis::Public => "everybody".to_owned(),
            Vis::In(module) => self.def(def_of(module)),
        };
        let chain = meaning.chain.iter().map(|link| match *link {
            Link::Single(import) => format!("import {}", self.number(Class::Import, import)),
            Link::Glob(import) => format!("glob {}", self.number(Class::Import, import)),
            Link::Crate(import) => format!("crate {}", self.number(Class::Import, import)),
            Link::MacroUse => "macro_use".to_owned(),
            Link::MacroExport => "macro_export".to_owned(),
        });
        format!("{} for {vis} by {}", self.def(meaning.def), chain.collect::<Vec<_>>().join(", "))
    }

    fn modules(&self, all: &[(Def, Vec<Named>)], def_of: &dyn Fn(ModuleId) -> Def) -> BTreeMap<String, Vec<String>> {
        let line = |named: &Named| {
            let rival = named.rival.as_ref().map(|rival| self.meaning(rival, def_of));
            let meaning = self.meaning(&named.meaning, def_of);
            format!("{} {:?}: {meaning} {rival:?}", self.word(named.key.name), named.space)
        };
        let all = all.iter().map(|(module, names)| {
            let mut lines: Vec<_> = names.iter().map(line).collect();
            lines.sort_unstable();
            (self.def(*module), lines)
        });
        all.collect()
    }

    fn imports(&self, all: impl Iterator<Item = (u32, [Option<Def>; 3])>) -> BTreeMap<String, Vec<String>> {
        let all = all.map(|(number, found)| {
            let found = found.iter().map(|def| def.map_or("nothing".to_owned(), |def| self.def(def)));
            (self.number(Class::Import, number), found.collect())
        });
        all.collect()
    }

    fn complaints<'f>(
        &self,
        faults: impl Iterator<Item = &'f Fault>,
        lints: impl Iterator<Item = &'f (Lint, Name)>,
    ) -> BTreeMap<String, Vec<String>> {
        let mut faults: Vec<_> = faults.map(|fault| format!("{:?} {}", fault.what, self.word(fault.name))).collect();
        let mut lints: Vec<_> = lints.map(|&(lint, name)| format!("{lint:?} {}", self.word(name))).collect();
        faults.sort_unstable();
        lints.sort_unstable();
        [("faults".to_owned(), faults), ("lints".to_owned(), lints)].into()
    }
}

/// Compares what all names mean in the end, and what every call was.
fn compare_all(krate: &mut Crate<'_, Alone<'_, '_>>, theirs: &Theirs<'_, '_>) {
    let (modules, imports): (_, Vec<_>) = (krate.names.modules(), krate.names.imports().collect());
    let pairs = std::mem::replace(&mut krate.names.world.numbers, Pairs::new([]));
    let ours = Shown { world: &krate.names.world.world, pairs: Some(&pairs) };
    let others = Shown { world: &theirs.names.world, pairs: None };
    let (our_def, their_def) = (|module| krate.names.def_of(module), |module| theirs.names.def_of(module));
    let mut findings = Vec::new();
    let mut check = |class, ours: BTreeMap<String, Vec<String>>, theirs: BTreeMap<String, Vec<String>>| {
        for key in ours.keys().chain(theirs.keys().filter(|key| !ours.contains_key(*key))) {
            let [one, other] = [&ours, &theirs].map(|all| all.get(key).map(Vec::as_slice).unwrap_or_default());
            if one != other {
                let only = |one: &[String], other: &[String]| {
                    one.iter().filter(|line| !other.contains(line)).take(4).cloned().collect::<Vec<_>>()
                };
                findings.push((class, format!("{key}: {:?}, and {:?} in rustc", only(one, other), only(other, one))));
            }
        }
    };
    // The compiler adds a constant to a macro crate that lists its functions.
    let is_harness = |named: &Named| {
        let def = named.meaning.def;
        let is_ours = others.world.is_foreign(def) || pairs.back.contains_key(&(Class::Def, def.number));
        others.word(named.key.name) == "_" && !is_ours
    };
    let mut their_modules = theirs.modules.to_vec();
    if theirs.names.world.tcx.crate_types().contains(&CrateType::ProcMacro) {
        their_modules.iter_mut().for_each(|(_, names)| names.retain(|named| !is_harness(named)));
    }
    check("other names alone", ours.modules(&modules, &our_def), others.modules(&their_modules, &their_def));
    check("another import alone", ours.imports(imports.into_iter()), others.imports(theirs.imports.iter().copied()));
    check(
        "other complaints alone",
        ours.complaints(krate.names.faults.iter(), krate.names.lints.iter()),
        others.complaints(theirs.faults[0].iter(), theirs.lints[0].iter()),
    );

    let mut calls: Vec<_> = pairs.there.iter().filter(|((class, _), _)| *class == Class::Call).collect();
    calls.sort_unstable();
    let mut contexts = std::mem::replace(&mut krate.names.world.contexts, Pairs::new([]));
    for (&(_, here), &(_, there)) in calls {
        let (here, there) = (Expansion(here), Expansion(there));
        let show = |shown: &Shown, contexts: &Contexts, call: Expansion| {
            let origin = contexts.origin(call);
            let home = match origin.home {
                Home::Macro(def) => shown.def(def),
                Home::Module(_) => "no macro".to_owned(),
            };
            let parent = shown.number(Class::Call, origin.parent.0);
            (origin.how, home, parent, origin.is_local_inside)
        };
        let (one, other) = (show(&ours, &krate.names.contexts, here), show(&others, &theirs.names.contexts, there));
        let [one_site, other_site] = [(&krate.names.contexts, here), (&theirs.names.contexts, there)]
            .map(|(all, call)| all.hygiene.call_of(call));
        // Of most calls, only a part of who wrote them counts.
        let is_same = contexts.are(one_site, other_site)
            || matches!(krate.names.contexts.origin(here).home, Home::Macro(def) if !krate.needs_writer(def))
                && contexts.are(
                    krate.names.contexts.hygiene.of_macros(one_site),
                    theirs.names.contexts.hygiene.of_macros(other_site),
                );
        if one != other || !is_same {
            let site = krate.names.world.ids[&there].expn_data().call_site;
            let place = krate.names.world.world.tcx.sess.source_map().span_to_diagnostic_string(site);
            let what = |contexts: &Contexts, site| {
                let mut all = Vec::new();
                let mut site = site;
                while let Some((before, call, how)) = contexts.hygiene.without_last(site) {
                    all.push(format!("{how:?} {}", call.0));
                    site = before;
                }
                all
            };
            let sites = [what(&krate.names.contexts, one_site), what(&theirs.names.contexts, other_site)];
            findings
                .push(("another origin alone", format!("at {place}: {one:?}, and {other:?} in rustc, by {sites:?}")));
        }
    }
    findings.truncate(20);
    krate.names.world.result.findings = findings;
    krate.names.world.numbers = pairs;
}

/// Those of a list that do not belong to what Scalpel leaves out for now. `first` is the number of the first one, and
/// `list` says which of the four lists in [`Meanings::unwritten`] it is.
fn written<'a, T>(all: &'a [T], first: usize, meanings: &'a Meanings, list: usize) -> impl Iterator<Item = &'a T> {
    let mut unwritten = meanings.unwritten.iter().map(move |parts| &parts[list]).peekable();
    all.iter().zip(first..).filter_map(move |(one, at)| {
        while unwritten.next_if(|part| part.end <= at).is_some() {}
        (!unwritten.peek().is_some_and(|part| part.contains(&at))).then_some(one)
    })
}

/// Whether the derives of the compiler wrote the same text. How many there are, or what only one of both has.
fn compare_derived(krate: &mut Crate<'_, Alone<'_, '_>>, theirs: &[(ExpnId, String)]) -> Result<usize, String> {
    let mut ours = krate.derived(|world, krate| {
        let (tcx, world) = (world.world.tcx, &world.world);
        if world.is_foreign(krate) {
            format!(":: {}", tcx.crate_name(world.def_id(krate).krate))
        } else {
            "crate".into()
        }
    });
    let world = &krate.names.world.world;
    if world.wrong == Some(Wrong::Derives) {
        ours.iter_mut().for_each(|text| *text = text.replace("& self", "self"));
    }
    let edition = edition(world.tcx.sess.edition());
    let text = |(_, text): &(ExpnId, String)| {
        let text = Text::from_str(text);
        plain(lex(&text, edition).view(&text), |_| unreachable!("rustc writes the name"))
    };
    let mut theirs: Vec<_> = theirs.iter().map(text).collect();
    // In a type with a call, rustc already shows what the call made. Scalpel looks at it later.
    let call = |text: &str| [" ! (", " ! [", " ! {"].iter().filter_map(|call| text.find(call)).min();
    let (with_calls, mut ours): (Vec<_>, Vec<_>) = ours.into_iter().partition(|text| call(text).is_some());
    for text in &with_calls {
        let before = &text[..call(text).unwrap_or(0)];
        let before = &before[..before.rfind('<').unwrap_or(0)];
        let Some(at) = theirs.iter().position(|theirs| theirs.starts_with(before)) else {
            return Err(format!("{text:?}, and nothing like it in rustc"));
        };
        theirs.swap_remove(at);
    }
    ours.sort_unstable();
    theirs.sort_unstable();
    match (0..ours.len().max(theirs.len())).find(|&at| ours.get(at) != theirs.get(at)) {
        None => Ok(ours.len() + with_calls.len()),
        Some(at) => Err(format!("{:?}, and {:?} in rustc", ours.get(at), theirs.get(at))),
    }
}

/// Compares what each name in a signature or body means, and where each jump leads. Returns what Scalpel took to find out.
fn compare_bodies(krate: &mut Crate<'_, Alone<'_, '_>>, theirs: &Theirs<'_, '_>) -> (Duration, Option<OurMeanings>) {
    let before = [krate.names.faults.len(), krate.names.lints.len()];
    let start = Instant::now();
    let found = krate.bodies();
    let spent = start.elapsed();
    let found = match found {
        Ok(found) => found,
        Err(why) => {
            krate.names.world.result.left = Some(format!("{why:?} in a body"));
            return (spent, None);
        }
    };
    let mut pairs = std::mem::replace(&mut krate.names.world.numbers, Pairs::new([]));
    let one_findings = std::mem::take(&mut krate.names.world.result.findings);
    let literals = krate.names.world.literals;
    let derived = compare_derived(krate, &theirs.events.derived);
    let (one, other) = (&krate.names.world.world, &theirs.names.world);
    let mut is_same = |ours: Def, theirs: Def| {
        ours.kind == theirs.kind
            && match ours.kind {
                DefKind::Primitive | DefKind::Builtin | DefKind::OpenCrate => {
                    one.words.text(Name(ours.number)) == other.words.text(Name(theirs.number))
                }
                DefKind::Tool | DefKind::OfTool | DefKind::Helper | DefKind::EarlyHelper | DefKind::Error => true,
                _ if one.is_foreign(ours) || other.is_foreign(theirs) => {
                    one.is_foreign(ours) && other.is_foreign(theirs) && one.def_id(ours) == other.def_id(theirs)
                }
                DefKind::UnitConstructor | DefKind::TupleConstructor => {
                    pairs.are((Class::Constructor, ours.number), (Class::Constructor, theirs.number))
                }
                _ => pairs.are((Class::Def, ours.number), (Class::Def, theirs.number)),
            }
    };
    let place = |node| theirs.events.text_of(one.tcx, node);
    let mut findings = one_findings;
    if let Err(what) = &derived {
        findings.push(("another derive alone", what.clone()));
    }
    if findings.is_empty() && literals != theirs.events.literals.len() {
        let what = format!("{literals}, and {} in rustc", theirs.events.literals.len());
        findings.push(("other literals alone", what));
    }
    let mut names = 0;
    let (mut ours, mut others) = (found.paths.iter(), written(&theirs.meanings.paths, 0, theirs.meanings, 0));
    loop {
        // After the first difference, nothing says what belongs together.
        let what = match (ours.next(), others.next()) {
            (None, None) => break,
            (Some(&(_, ours)), Some(&(_, other))) if ours.left == other.left && is_same(ours.def, other.def) => {
                names += 1;
                continue;
            }
            (Some(&(node, ours)), Some(&(there, theirs))) => {
                let text = krate.text_of(node);
                format!("{text} is {ours:?}, and {} is {theirs:?} in rustc", place(there))
            }
            (Some(&(node, ours)), None) => format!("{} is {ours:?}, and nothing in rustc", krate.text_of(node)),
            (None, Some(&(there, theirs))) => format!("nothing, and {} is {theirs:?} in rustc", place(there)),
        };
        let before = found.paths[..names].iter().rev().take(5).map(|&(node, _)| krate.text_of(node));
        let before: Vec<_> = before.collect();
        findings.push(("another name alone", format!("after {names}, the last ones {before:?}: {what}")));
        break;
    }
    let mut targets = Pairs::new([]);
    let (mut ours, mut others) = (found.jumps.iter(), written(&theirs.meanings.labels, 0, theirs.meanings, 1));
    loop {
        let (ours, theirs) = match (ours.next(), others.next()) {
            (None, None) => break,
            (Some(&(_, None)), Some(&(_, None))) => continue,
            (Some(&(_, Some(ours))), Some(&(_, Some(theirs)))) if targets.are(ours, theirs) => continue,
            different => different,
        };
        let [here, there] = [ours.map(|jump| krate.text_of(jump.0).to_owned()), theirs.map(|jump| place(jump.0))];
        findings.push(("another jump alone", format!("{here:?} is {ours:?}, and {there:?} is {theirs:?} in rustc")));
        break;
    }
    let (faults, lints) = (&krate.names.faults[before[0]..], &krate.names.lints[before[1]..]);
    let ours = Shown { world: one, pairs: None }.complaints(faults.iter(), lints.iter());
    let others = Shown { world: other, pairs: None }.complaints(
        written(theirs.faults[1], theirs.faults[0].len(), theirs.meanings, 2),
        written(theirs.lints[1], theirs.lints[0].len(), theirs.meanings, 3),
    );
    if ours != others && findings.is_empty() {
        findings.push(("other complaints alone", format!("in bodies {ours:?}, and {others:?} in rustc")));
    }
    let all = found.lifetimes.iter().map(|&(node, lifetime)| (krate.text_of(node).to_owned(), lifetime));
    let lifetimes = lifetimes::Found { lifetimes: all.collect(), faults: found.faults.clone() };
    krate.names.world.numbers = pairs;
    let result = &mut krate.names.world.result;
    let is_same = findings.is_empty();
    // Nothing reads the types of a crate with wrong names.
    let is_right = is_same && krate.names.faults.is_empty() && found.faults.is_empty();
    result.lifetimes = is_same.then_some(lifetimes);
    result.names = names + found.jumps.len();
    result.derived = derived.unwrap_or(0);
    result.findings = findings;
    (spent, is_right.then_some(found))
}
