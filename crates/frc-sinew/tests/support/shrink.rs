//! Makes a function that fails smaller, for as long as it still fails.
//!
//! It works on the text of the body and changes lines without a thought for what they mean: the parser, the verifier and
//! whoever knows about the failure turn away what makes no sense.

use frc_sinew::ops::{Effect, Op};
use frc_sinew::{Body, Numbered, parse, print, verify};

/// A function with a signature, whose arguments are scalars.
#[derive(Clone, PartialEq, Eq)]
struct Text {
    /// Everything before the blocks except for the signature.
    head: Vec<String>,
    /// The signature: what stands before the arguments, and what stands behind the arrow.
    convention: String,
    params: Vec<String>,
    result: String,
    args: Vec<u128>,
    blocks: Vec<Chunk>,
}

#[derive(Clone, PartialEq, Eq)]
struct Chunk {
    /// Other blocks call it by this number, even when some before it are gone.
    name: u32,
    cleanup: bool,
    lines: Vec<String>,
}

/// One way to make it smaller: the change number `n`, which may be impossible, or nothing if there are no more.
type Way = fn(&Text, usize) -> Option<Option<Text>>;

/// The smallest function that was found, with its arguments. The one given has to fail.
pub fn shrink(body: &Body, args: &[u128], mut fails: impl FnMut(&Body, &[u128]) -> bool) -> (Body, Vec<u128>) {
    let mut best = Text::of(body, args);
    let mut found = (body.clone(), args.to_vec());
    let ways: [Way; 9] = [
        Text::end_early,
        Text::go_one_way,
        Text::without_line,
        Text::with_zero,
        Text::with_operand,
        Text::without_param,
        Text::with_first_arg,
        Text::without_arg,
        Text::as_one_block,
    ];
    loop {
        let size = best.size();
        for way in ways {
            let mut n = 0;
            while let Some(changed) = way(&best, n) {
                // Values that nobody needs can matter as well, since they take registers from others.
                let forms = |text: Text| [text.tidy(true), text.tidy(false), text];
                let smaller = changed.into_iter().flat_map(forms).find_map(|text| {
                    let body = (text != best).then(|| text.body()).flatten()?;
                    fails(&body, &text.args).then_some((text, body))
                });
                match smaller {
                    Some((text, body)) => {
                        found = (body, text.args.clone());
                        best = text;
                    }
                    None => n += 1,
                }
            }
        }
        if best.size() >= size {
            return found;
        }
    }
}

/// The words of a line that are a letter and a number, with their places.
fn labels(line: &str, letter: char) -> Vec<(usize, usize, u32)> {
    let mut all = Vec::new();
    let mut at = 0;
    for word in line.split_inclusive(|c: char| !c.is_ascii_alphanumeric()) {
        let name = word.trim_end_matches(|c: char| !c.is_ascii_alphanumeric());
        if let Some(number) = name.strip_prefix(letter).and_then(|number| number.parse().ok()) {
            all.push((at, at + name.len(), number));
        }
        at += word.len();
    }
    all
}

fn rename(line: &mut String, letter: char, to: impl Fn(u32) -> u32) {
    for (from, end, number) in labels(line, letter).into_iter().rev() {
        line.replace_range(from..end, &format!("{letter}{}", to(number)));
    }
}

/// The number, the type and the operation of a line that computes something.
fn result(line: &str) -> Option<(u32, &str, &str)> {
    let (value, rest) = line.strip_prefix('v')?.split_once(": ")?;
    let (ty, rest) = rest.split_once(" = ")?;
    Some((value.parse().ok()?, ty, rest))
}

/// The values that a line needs.
fn operands(line: &str) -> Vec<u32> {
    let rest = result(line).map_or(line, |(.., rest)| rest);
    labels(rest, 'v').into_iter().map(|(.., number)| number).collect()
}

/// An edge in a line: where it stands, its block and its arguments.
struct Leads {
    from: usize,
    end: usize,
    to: u32,
    args: Vec<u32>,
}

fn edges(line: &str) -> Vec<Leads> {
    let mut all = Vec::new();
    for (from, open, to) in labels(line, 'b') {
        if let Some(length) = line[open..].strip_prefix('(').and_then(|rest| rest.find(')')) {
            let end = open + length + 2;
            let args = labels(&line[open..end], 'v').into_iter().map(|(.., number)| number).collect();
            all.push(Leads { from, end, to, args });
        }
    }
    all
}

fn edge(to: u32, args: &[u32]) -> String {
    format!("b{to}({})", args.iter().map(|arg| format!("v{arg}")).collect::<Vec<_>>().join(" "))
}

/// Whether nothing is missing when nobody needs the result.
fn is_pure(operation: &str) -> bool {
    let name = operation.split(['.', ' ']).next().unwrap_or_default();
    let effect = Op::named(name).map(|op| op.row().effect);
    matches!(effect, Some(Effect::Nothing | Effect::Guarded | Effect::Reads))
}

impl Text {
    fn of(body: &Body, args: &[u128]) -> Text {
        let text = print(body, &Numbered);
        let mut all = Text {
            head: Vec::new(),
            convention: String::new(),
            params: Vec::new(),
            result: String::new(),
            args: args.to_vec(),
            blocks: Vec::new(),
        };
        for line in text.lines().filter(|line| !line.is_empty()) {
            if let Some(line) = line.strip_prefix("  ") {
                all.blocks.last_mut().expect("a block").lines.push(line.to_owned());
            } else if let Some(name) = line.strip_suffix(':').and_then(|line| line.strip_prefix('b')) {
                let (name, cleanup) = name.strip_suffix(" cleanup").map_or((name, false), |name| (name, true));
                let name = name.parse().expect("the number of a block");
                all.blocks.push(Chunk { name, cleanup, lines: Vec::new() });
            } else if let Some((params, result)) = line.strip_prefix("signature ").and_then(|x| x.split_once(") -> ")) {
                let (convention, params) = params.split_once('(').expect("the arguments of a signature");
                all.convention = convention.to_owned();
                all.params = params.split(", ").filter(|param| !param.is_empty()).map(str::to_owned).collect();
                all.result = result.to_owned();
            } else {
                all.head.push(line.to_owned());
            }
        }
        all
    }

    fn size(&self) -> usize {
        self.params.len() + self.blocks.iter().map(|block| 1 + block.lines.len()).sum::<usize>()
    }

    /// The body, if there is one with this text that is sound.
    fn body(&self) -> Option<Body> {
        let mut text = String::new();
        // The state and the links stand before the signature, everything else behind it.
        let is_first = |line: &&String| !(line.starts_with("slot") || line.starts_with("scope"));
        let signature = format!("signature {}({}) -> {}", self.convention, self.params.join(", "), self.result);
        let rest = self.head.iter().filter(|line| !is_first(line));
        for line in self.head.iter().filter(is_first).chain([&signature]).chain(rest) {
            text.push_str(line);
            text.push('\n');
        }
        let place = |name: u32| self.blocks.iter().position(|block| block.name == name).map(|at| at as u32);
        for (n, block) in self.blocks.iter().enumerate() {
            text.push_str(&format!("b{n}{}:\n", if block.cleanup { " cleanup" } else { "" }));
            for line in &block.lines {
                let mut line = line.clone();
                rename(&mut line, 'b', |name| place(name).unwrap_or(u32::MAX));
                text.push_str(&format!("  {line}\n"));
            }
        }
        parse(&text, &mut Numbered).ok().filter(|body| verify(body).is_ok())
    }

    /// Without blocks that no edge leads to, and without values that nobody needs. If not `all` of those, the values that
    /// only they needed stay.
    fn tidy(&self, is_all: bool) -> Text {
        let mut all = self.clone();
        loop {
            let size = all.size();
            let mut reached = vec![all.blocks[0].name];
            let mut at = 0;
            while let Some(name) = reached.get(at).copied() {
                let lines = all.blocks.iter().filter(|block| block.name == name).flat_map(|block| &block.lines);
                for edge in lines.flat_map(|line| edges(line)) {
                    if !reached.contains(&edge.to) {
                        reached.push(edge.to);
                    }
                }
                at += 1;
            }
            all.blocks.retain(|block| reached.contains(&block.name));

            let used: Vec<u32> = all.lines().flat_map(|line| operands(line)).collect();
            let is_unused = |line: &String| result(line).is_some_and(|(value, ..)| !used.contains(&value));
            let mut params = Vec::new();
            for (n, block) in all.blocks.iter_mut().enumerate() {
                let is_param = |line: &String| result(line).is_some_and(|(.., what)| what.starts_with("param "));
                let is_idle = |line: &String| {
                    is_unused(line) && !is_param(line) && result(line).is_some_and(|(.., what)| is_pure(what))
                };
                block.lines.retain(|line| !is_idle(line));
                if n != 0 {
                    let place = block.lines.iter().position(|line| is_param(line) && is_unused(line));
                    params.extend(place.map(|place| (n, place)));
                }
            }
            for (block, param) in params.into_iter().filter(|_| is_all) {
                all.drop_param(block, param);
            }
            if all.size() == size || !is_all {
                return all;
            }
        }
    }

    fn lines(&self) -> impl Iterator<Item = &String> {
        self.blocks.iter().flat_map(|block| &block.lines)
    }

    /// The block and the place in it of a line.
    fn line(&self, mut n: usize) -> Option<(usize, usize)> {
        for (block, chunk) in self.blocks.iter().enumerate() {
            if n < chunk.lines.len() {
                return Some((block, n));
            }
            n -= chunk.lines.len();
        }
        None
    }

    /// The block and the number of a parameter.
    fn param(&self, mut n: usize) -> Option<(usize, usize)> {
        for (block, chunk) in self.blocks.iter().enumerate() {
            let count = chunk.lines.iter().take_while(|line| line.contains(" = param ")).count();
            if n < count {
                return Some((block, n));
            }
            n -= count;
        }
        None
    }

    /// Takes a parameter away from a block, and its argument from all edges.
    fn drop_param(&mut self, block: usize, param: usize) {
        let chunk = &mut self.blocks[block];
        chunk.lines.remove(param);
        for (n, line) in chunk.lines.iter_mut().enumerate().skip(param) {
            let Some(at) = line.find(" = param ") else { break };
            line.replace_range(at.., &format!(" = param {n}"));
        }
        let name = chunk.name;
        for line in self.blocks.iter_mut().flat_map(|block| &mut block.lines) {
            for mut found in edges(line).into_iter().rev().filter(|edge| edge.to == name) {
                if param < found.args.len() {
                    found.args.remove(param);
                }
                line.replace_range(found.from..found.end, &edge(name, &found.args));
            }
        }
    }

    fn replace(&mut self, value: u32, by: u32) {
        for line in self.blocks.iter_mut().flat_map(|block| &mut block.lines) {
            let start = line.find(" = ").unwrap_or(0);
            let mut rest = line.split_off(start);
            rename(&mut rest, 'v', |number| if number == value { by } else { number });
            line.push_str(&rest);
        }
    }

    // ---------------------------------------------------------------- the ways

    /// Returns a value as soon as it is there.
    fn end_early(&self, n: usize) -> Option<Option<Text>> {
        let (block, at) = self.line(n)?;
        let Some((value, ty, _)) = result(&self.blocks[block].lines[at]) else { return Some(None) };
        let mut all = self.clone();
        all.result = ty.to_owned();
        for line in all.blocks.iter_mut().flat_map(|block| &mut block.lines) {
            if line.starts_with("return") {
                "unreachable".clone_into(line);
            }
        }
        let lines = &mut all.blocks[block].lines;
        lines.truncate(at + 1);
        lines.push(format!("return v{value}"));
        Some(Some(all))
    }

    /// Follows only one of the edges at the end of a block.
    fn go_one_way(&self, mut n: usize) -> Option<Option<Text>> {
        for (block, chunk) in self.blocks.iter().enumerate() {
            let last = chunk.lines.last()?;
            let edges = edges(last);
            if edges.len() < 2 {
                continue;
            }
            if let Some(edge) = edges.get(n) {
                let mut all = self.clone();
                *all.blocks[block].lines.last_mut()? = format!("jump {}", &last[edge.from..edge.end]);
                return Some(Some(all));
            }
            n -= edges.len();
        }
        None
    }

    fn without_line(&self, n: usize) -> Option<Option<Text>> {
        let (block, at) = self.line(n)?;
        let mut all = self.clone();
        let line = all.blocks[block].lines.remove(at);
        // Without a parameter, the others would have wrong numbers.
        Some(result(&line).is_none_or(|(.., what)| !what.starts_with("param ")).then_some(all))
    }

    /// Takes zero for a value.
    fn with_zero(&self, n: usize) -> Option<Option<Text>> {
        let (block, at) = self.line(n)?;
        let mut all = self.clone();
        let line = &mut all.blocks[block].lines[at];
        let Some((value, ty, what)) = result(line) else { return Some(None) };
        if what.starts_with("param ") {
            return Some(None);
        }
        *line = format!("v{value}: {ty} = const 0");
        Some(Some(all))
    }

    /// Takes the first operand with the same type for a value.
    fn with_operand(&self, n: usize) -> Option<Option<Text>> {
        let (block, at) = self.line(n)?;
        let line = &self.blocks[block].lines[at];
        let Some((value, ty, _)) = result(line) else { return Some(None) };
        let types: Vec<_> = self.lines().filter_map(|line| result(line)).collect();
        let fits = |operand: &u32| types.iter().any(|(value, of, _)| value == operand && *of == ty);
        let by = operands(line).into_iter().find(fits);
        Some(by.map(|by| {
            let mut all = self.clone();
            all.replace(value, by);
            all
        }))
    }

    /// Takes zero for a parameter of a block.
    fn without_param(&self, n: usize) -> Option<Option<Text>> {
        let (block, param) = self.param(n)?;
        let Some((value, ty, _)) = result(&self.blocks[block].lines[param]).filter(|_| block != 0) else {
            return Some(None);
        };
        let zero = format!("v{value}: {ty} = const 0");
        let mut all = self.clone();
        all.drop_param(block, param);
        all.insert_behind_params(block, zero);
        Some(Some(all))
    }

    fn insert_behind_params(&mut self, block: usize, line: String) {
        let lines = &mut self.blocks[block].lines;
        let at = lines.iter().take_while(|line| line.contains(" = param ")).count();
        lines.insert(at, line);
    }

    /// Takes what the first edge hands on for a parameter of a block.
    fn with_first_arg(&self, n: usize) -> Option<Option<Text>> {
        let (block, param) = self.param(n)?;
        let chunk = &self.blocks[block];
        let first = self.lines().flat_map(|line| edges(line)).find(|edge| edge.to == chunk.name);
        let (Some((value, ..)), Some(edge)) = (result(&chunk.lines[param]), first) else { return Some(None) };
        let by = edge.args.get(param).copied().filter(|by| *by != value);
        Some(by.map(|by| {
            let mut all = self.clone();
            all.drop_param(block, param);
            all.replace(value, by);
            all
        }))
    }

    /// Writes an argument of the function into it.
    fn without_arg(&self, n: usize) -> Option<Option<Text>> {
        let (_, param) = self.param(n).filter(|(block, _)| *block == 0)?;
        let (value, ty, _) = result(&self.blocks[0].lines[param])?;
        let known = format!("v{value}: {ty} = const {}", self.args[param]);
        let mut all = self.clone();
        all.args.remove(param);
        all.params.remove(param);
        all.drop_param(0, param);
        all.insert_behind_params(0, known);
        Some(Some(all))
    }

    /// Puts a block behind the only one that leads to it.
    fn as_one_block(&self, n: usize) -> Option<Option<Text>> {
        let chunk = self.blocks.get(n + 1)?;
        let leads = |block: &Chunk| {
            block.lines.iter().flat_map(|line| edges(line)).filter(|edge| edge.to == chunk.name).count()
        };
        if self.blocks.iter().map(leads).sum::<usize>() != 1 {
            return Some(None);
        }
        let from = self.blocks.iter().position(|block| leads(block) == 1)?;
        let last = self.blocks[from].lines.last()?;
        if from == n + 1 || !last.starts_with("jump ") {
            return Some(None);
        }
        let args = edges(last).pop()?.args;
        let mut all = self.clone();
        let lines = all.blocks.remove(n + 1).lines;
        let from = if from > n { from - 1 } else { from };
        all.blocks[from].lines.pop();
        let mut params = Vec::new();
        for line in lines {
            match result(&line) {
                Some((value, _, what)) if what.starts_with("param ") => params.push(value),
                _ => all.blocks[from].lines.push(line),
            }
        }
        for (value, by) in params.into_iter().zip(args) {
            all.replace(value, by);
        }
        Some(Some(all))
    }
}
