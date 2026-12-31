//! Macros that are written as rules, `macro_rules!` and `macro` (plan §9.4).
//!
//! [`define`] reads the definition once: each left side becomes a list of [`Step`]s, each right side a list of [`Op`]s over
//! tokens that are ready to be copied. An [`Expander`] then takes the tokens of a call and appends to an [`Output`] what the
//! first rule that fits makes of them.
//!
//! Which definitions and calls are right, which rule is taken, and which tokens come out with which spacing and hygiene is
//! as in rustc, see `rustc_expand/src/mbe/`; each part of this module names its files. Of the positions, only those of the
//! tokens themselves are kept: rustc sometimes moves a `$x:tt` to where the macro wrote `$x`, to report errors there.
//!
//! As everywhere in this crate, there are no error messages. A [`Miss`] sends the crate to rustc.

mod define;
mod follow;
mod matcher;
mod transcribe;

use std::ops::Range;

use crate::hygiene::{Context, Expansion, Hygiene, Transparency};
use crate::lex::Edition;
use crate::parse::{Gate, Tree};
use crate::token::{Fragment, Kind, MADE, Mark, Sources, Spacing, Stream, Texts, Token, View};

pub use define::{Definition, define};

/// What a `$x` in a left side takes.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Takes {
    /// `$x:tt`, one token or everything between two brackets.
    Tree,
    Ident,
    Lifetime,
    /// Something that needs the parser.
    Fragment(Fragment),
}

/// What stands behind `$(…)`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Often {
    /// `*`
    Any,
    /// `+`
    Some,
    /// `?`
    Maybe,
}

/// One step of a left side. The steps of a repetition follow its [`Step::Start`].
#[derive(Clone, Copy, Debug)]
enum Step {
    /// The next token has to be this one. Its text, if it matters, starts here in [`Macro::texts`].
    Token { token: Token, text: u32 },
    /// `$(`. It can be left out unless the sign is `+`, and then goes on at `behind`.
    ///
    /// If it `is_whole`, it is `$($x:tt)*` before a bracket that closes, and the right side has nothing but `$($x)*` for
    /// it. Then all trees up to that bracket can be taken as one round with one `$x`.
    Start { repeat: u16, often: Often, behind: u32, is_whole: bool },
    /// The end of a repetition without a separator. It starts again at `first` unless the sign is `?`.
    Again { repeat: u16, often: Often, first: u32 },
    /// The end of a repetition with a separator. The next step belongs to it, and is skipped if this one ends it.
    Separator { token: Token, text: u32 },
    /// The separator was there.
    AfterSeparator { repeat: u16, first: u32 },
    /// `$x:…`.
    Variable { variable: u16, takes: Takes },
    /// The end of the left side.
    End,
}

/// What happens between two steps that need a token.
#[derive(Clone, Copy, Debug)]
enum Passed {
    /// A repetition starts, maybe without a round.
    Start(u16),
    Round(u16),
}

/// A way from a step that needs no token to one that needs one, or is the end.
#[derive(Clone, Copy, Debug)]
struct Way {
    step: u32,
    /// A range of [`Macro::passed`].
    passed: (u32, u32),
}

/// One step of a right side. Tokens are given by their number in [`Macro::template`].
#[derive(Clone, Debug)]
enum Op {
    Copy {
        from: u32,
        to: u32,
    },
    /// A bracket that has more than ready tokens before its partner.
    Open(u32),
    Close(u32),
    /// `$x`. The token is the `$`, for its place and hygiene.
    Put {
        variable: u16,
        at: u32,
    },
    /// `$(`, and which variables say how often.
    Repeat {
        variables: Range<u32>,
        needs_one: bool,
        behind: u32,
    },
    /// The end of a repetition.
    Next {
        first: u32,
        separator: Option<u32>,
    },
    /// A name that no variable has, so that `$` stands before it. It is a keyword that has to get `r#`, or lose it.
    Name {
        at: u32,
        is_raw: bool,
    },
    /// `${count(…)}` and `${index(…)}`.
    Number {
        what: Number,
        at: u32,
    },
    /// `${concat(…)}`, or `${concat_str(…)}` if it makes a string.
    Concat {
        pieces: Range<u32>,
        is_string: bool,
        at: u32,
    },
    /// rustc reports an error if it gets here.
    Wrong,
}

#[derive(Clone, Copy, Debug)]
enum Number {
    Count {
        variable: u16,
        depth: u32,
    },
    /// Of the repetition so many levels further out.
    Index(u32),
    Len(u32),
}

/// A part of `${concat(…)}`.
#[derive(Clone, Copy, Debug)]
enum Piece {
    /// A range of [`Macro::texts`].
    Text(u32, u32),
    Variable(u16),
}

struct Rule {
    /// The first of its steps.
    left: u32,
    right: Range<u32>,
    variables: Range<u32>,
    repeats: u16,
    /// The kind that the first token of a call must have, if there is only one.
    first: Option<Kind>,
    /// How many steps there are before the first repetition or the end.
    straight: u32,
    /// How many of these take the same as those of the rule before, and how many variables are among them. If that rule
    /// has failed, this one can go on behind them, or it fails as well.
    shared: u32,
    shared_variables: u32,
}

/// A `$x` that a left side declares.
#[derive(Debug)]
struct Variable {
    takes: Takes,
    /// The repetitions that it stands in, from outside to inside, as a range of [`Macro::chains`].
    chain: Range<u32>,
}

/// A definition that is right.
pub struct Macro {
    /// That of the file where it stands, or of the macro that wrote it.
    pub edition: Edition,
    pub transparency: Transparency,
    /// Unstable syntax in it, and the byte where it stands.
    pub gates: Vec<(Gate, u32)>,
    rules: Vec<Rule>,
    steps: Vec<Step>,
    /// For each step that needs no token a range of `ways`, with all of them. It is empty for the others, and if there are
    /// too many.
    ways_of: Vec<(u32, u32)>,
    ways: Vec<Way>,
    passed: Vec<Passed>,
    ops: Vec<Op>,
    /// The tokens of the right sides. All marks but those of separators have the edition of this macro already.
    template: Stream,
    /// Whether all tokens there have the same context, as in a file.
    is_plain: bool,
    variables: Vec<Variable>,
    chains: Vec<u16>,
    /// The variables that [`Op::Repeat`] speaks of.
    lengths: Vec<u16>,
    pieces: Vec<Piece>,
    /// Texts of tokens in left sides.
    texts: String,
}

impl Macro {
    pub fn rules(&self) -> usize {
        self.rules.len()
    }

    fn chain(&self, variable: &Variable) -> &[u16] {
        &self.chains[variable.chain.start as usize..variable.chain.end as usize]
    }
}

/// Why a call has no result.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Miss {
    /// No rule takes these tokens.
    NoRule,
    /// The tokens before this one fit a rule in more than one way.
    Ambiguous { rule: u32, token: u32 },
    /// No such fragment starts at this token.
    Fragment { rule: u32, token: u32 },
    /// The rule fits, but its right side makes no sense for these tokens, as with two repetitions of different length.
    Right { rule: u32 },
    /// A repetition in `$($($x:vis),*)*` takes nothing again and again. rustc never ends here, so do not ask it.
    Endless { rule: u32, token: u32 },
    /// Something that only rustc knows how to take.
    Unknown,
}

/// What macros have made so far.
pub struct Output {
    pub tokens: Stream,
    /// Text of tokens that stand in no file, from [`MADE`] on.
    pub text: String,
}

/// The name in the attribute that documentation becomes. Each [`Output`] starts with it.
const DOC: &str = "doc";

impl Default for Output {
    fn default() -> Output {
        Output { tokens: Stream::default(), text: DOC.to_owned() }
    }
}

impl Output {
    /// What one call made, as the parser or another macro reads it.
    pub fn view<'t>(&'t self, tokens: Range<usize>, texts: Texts<'t>) -> View<'t> {
        self.tokens.view(tokens, Sources { texts, made: &self.text })
    }

    /// Adds text and returns the position where it starts.
    pub(crate) fn add(&mut self, text: &str) -> u32 {
        add(&mut self.text, text)
    }
}

fn add(all: &mut String, text: &str) -> u32 {
    all.push_str(text);
    MADE + (all.len() - text.len()) as u32
}

/// Where the result of a call goes.
struct Target<'o> {
    tokens: &'o mut Stream,
    text: &'o mut String,
    hygiene: &'o mut Hygiene,
}

impl Target<'_> {
    /// Adds text and returns the position where it starts.
    fn add(&mut self, text: &str) -> u32 {
        add(self.text, text)
    }
}

/// What one call made.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Made {
    /// The number of the rule, from 0 on.
    pub rule: u32,
    /// Where the tokens are in [`Output::tokens`]. The last one is [`crate::token::Kind::Eof`].
    pub tokens: Range<usize>,
}

/// Takes calls apart and makes their results. It has nothing but memory that the next call uses again.
#[derive(Default)]
pub struct Expander {
    /// The tokens of the call, with attributes in place of documentation.
    input: Stream,
    /// Whether there is a `k#name` among them.
    has_forced: bool,
    /// Tokens of `input` that were cut in two, as they were before.
    cut: Vec<(u32, Token, u32)>,
    tree: Tree,
    /// Unstable syntax in the fragments of the last call, and the byte where it stands.
    pub gates: Vec<(Gate, u32)>,
    threads: matcher::Threads,
    /// Only for tests: always tries all rules from the start and all ways at once, as rustc does.
    only_threads: bool,
    /// The tokens where the straight steps of the last rule start, as far as it fits, and the one behind them.
    places: Vec<u32>,
    /// The last token where a `$x` took nothing, and how often that was so.
    empty: (u32, u32),
    found: matcher::Found,
    loops: Vec<(u32, u32)>,
    /// Where the brackets are that are still open in the result.
    open: Vec<usize>,
    contexts: transcribe::Contexts,
}

impl Expander {
    /// Takes the tokens of a call, for [`Expander::expand`]. They can be some that a macro made.
    pub fn read(&mut self, call: Call) {
        matcher::read(call, &mut self.input);
        self.has_forced = self.input.list.iter().any(|token| token.kind == Kind::ForcedKeyword);
        self.cut.clear();
    }

    /// Applies a macro to the tokens that were read last. The expansion has to be a new one, with the call and the edition
    /// of the macro. What the call makes is appended to `output`. If it makes nothing, no tokens are added.
    pub fn expand(
        &mut self,
        rules: &Macro,
        texts: Texts,
        expansion: Expansion,
        hygiene: &mut Hygiene,
        output: &mut Output,
    ) -> Result<Made, Miss> {
        self.gates.clear();
        if self.has_forced || !hygiene.has_room() {
            return Err(Miss::Unknown);
        }
        let rule = self.find(rules, Sources { texts, made: &output.text })?;
        let before = (output.tokens.len(), output.text.len());
        let mut target = Target { tokens: &mut output.tokens, text: &mut output.text, hygiene };
        match self.make(rules, rule, texts, expansion, &mut target) {
            Ok(()) => {
                let end = Mark::new(Context::ROOT, rules.edition, Spacing::Alone);
                output.tokens.push(Token::EOF, 0, end);
                Ok(Made { rule, tokens: before.0..output.tokens.len() })
            }
            Err(miss) => {
                output.tokens.truncate(before.0);
                output.text.truncate(before.1);
                Err(miss)
            }
        }
    }
}

/// The tokens that a macro is called with.
#[derive(Clone, Copy)]
pub struct Call<'c> {
    pub tokens: View<'c>,
    pub from: u32,
    pub to: u32,
    /// That of all tokens without a mark.
    pub edition: Edition,
}

/// The name in a name or lifetime, without `r#` and the like.
pub(crate) fn bare(text: &str) -> &str {
    let text = text.strip_prefix('\'').unwrap_or(text);
    text.strip_prefix("r#").or_else(|| text.strip_prefix("k#")).unwrap_or(text)
}

/// How a token of a file stands to the next one.
fn spacing_in_file(tokens: View, at: u32) -> Spacing {
    let next = tokens.list[at as usize + 1];
    if !tokens.touches_next(at) || next.kind == Kind::Eof {
        Spacing::Alone
    } else if next.kind.is_sign() {
        Spacing::Joint
    } else {
        Spacing::JointHidden
    }
}

/// The mark of a token, also of one in a file.
pub(crate) fn mark_of(tokens: View, at: u32, edition: Edition) -> Mark {
    let in_file = || Mark::new(Context::ROOT, edition, spacing_in_file(tokens, at));
    tokens.marks.get(at as usize).copied().unwrap_or_else(in_file)
}

#[cfg(test)]
mod tests;
