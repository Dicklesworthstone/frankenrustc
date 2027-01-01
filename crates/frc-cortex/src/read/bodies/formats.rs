//! What `format_args!` stands for.
//!
//! After `rustc_ast_lowering/src/format.rs` at 6f5af70d5 (MIT or Apache-2.0), which encodes a format as bytes. Here only
//! their number counts, because it is a part of their type.

use frc_scalpel::format::{Align, Argument, Count, Hex, How, Piece, Sign as Plus};

use super::*;

/// How a value is shown, or that it is a width or a precision.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Use {
    Shown(How),
    Number,
}

/// A format whose arguments may be formats themselves, before these are a part of it.
struct Format<'a> {
    pieces: Vec<Piece>,
    arguments: Vec<There<'a>>,
}

/// A long text is written in several parts.
const LONGEST: usize = u16::MAX as usize;

impl<'a, O: Library, A: Abroad, L: Loader> Bodies<'a, '_, '_, O, A, L> {
    pub(super) fn format(&mut self, pieces: &[Piece], arguments: Vec<At<'a>>) -> Reads<ExprId> {
        let has_arguments = !arguments.is_empty();
        let mut format = self.settled(pieces, arguments)?;
        self.flatten(&mut format)?;
        self.take_in_literals(&mut format)?;
        let Format { pieces, arguments } = format;
        if pieces.iter().all(|piece| matches!(piece, Piece::Text(_))) {
            let callee =
                self.of_format("format_arguments", if has_arguments { "from_str_nonconst" } else { "from_str" })?;
            let text = self.add(Expr::Literal(Literal::Str));
            return Ok(self.add(Expr::Call(callee, vec![text])));
        }

        let (size, uses) = encoded(&pieces);
        if uses.len() > LONGEST {
            return Err("too many arguments of a format");
        }
        // `super let args = (&a, &b); super let args = [new_display(args.0), new_debug(args.1)];`
        let mut statements = Vec::new();
        let mut last = None;
        if !arguments.is_empty() {
            let mut all = Vec::with_capacity(arguments.len());
            for argument in arguments {
                let value = self.expr_there(argument)?;
                all.push(self.add(Expr::Borrow(value, false)));
            }
            let all = self.add(Expr::Tuple(all));
            let (pat, values) = self.new_binding(Binding::Move);
            statements.push(Statement::new(pat, all));
            let mut all = Vec::with_capacity(uses.len());
            for (argument, how) in uses {
                let callee = self.of_format("format_argument", name_of(how))?;
                let on = self.mention(values);
                let (name, number) = self.field_name(&argument.to_string());
                let value = self.add(Expr::Field(on, name, number));
                all.push(self.add(Expr::Call(callee, vec![value])));
            }
            let all = self.add(Expr::Array(all));
            let (pat, values) = self.new_binding(Binding::Move);
            statements.push(Statement::new(pat, all));
            last = Some(values);
        }
        // `unsafe { new(b"…", &args) }`
        let callee = self.of_format("format_arguments", "new")?;
        let size = self.to.types.length(size);
        let bytes = self.add(Expr::Literal(Literal::Bytes(size)));
        let values = match last {
            Some(values) => self.mention(values),
            None => self.add(Expr::Array(Vec::new())),
        };
        let values = self.add(Expr::Borrow(values, false));
        let value = Some(self.add(Expr::Call(callee, vec![bytes, values])));
        let inner = self.add_block(Block { statements: Vec::new(), value });
        if statements.is_empty() {
            return Ok(inner);
        }
        Ok(self.add_block(Block { statements, value: Some(inner) }))
    }

    fn settled(&self, pieces: &[Piece], arguments: Vec<At<'a>>) -> Reads<Format<'a>> {
        let arguments = arguments.into_iter().map(|at| self.there(at)).collect::<Reads<_>>()?;
        Ok(Format { pieces: pieces.to_vec(), arguments })
    }

    /// `<Type>::name` for one of the types behind formats.
    fn of_format(&mut self, of: &str, name: &str) -> Reads<ExprId> {
        let of = self.lang(of)?;
        let of = self.open_type(of);
        let (name, lookup) = (self.of.outside.name(name), self.of.outside.lookup(name, &[]));
        Ok(self.add(Expr::Path(Path::Member { of, name, args: Vec::new(), lookup })))
    }

    /// An argument without parentheses and `&`.
    fn bare(&self, there: &There<'a>) -> Reads<There<'a>> {
        let mut there = there.clone();
        while let There::Node(at) = there
            && (at.kind() == NodeKind::Paren || at.kind() == NodeKind::AddrOf && !at.has(tree::RAW | tree::PIN))
        {
            let [inner] = self.parts(at)?;
            there = self.there(inner)?;
        }
        Ok(there)
    }

    /// Takes in the formats that are arguments: `"a {}", format_args!("b {}", c)` is `"a b {}", c`.
    fn flatten(&self, format: &mut Format<'a>) -> Reads<()> {
        let mut at = 0;
        while let Some(piece) = format.pieces.get(at) {
            let inner = match piece {
                Piece::Argument(Argument { what, how: How::Display | How::Debug, .. }) => {
                    let what = *what;
                    let is_it = |piece: &&Piece| matches!(piece, Piece::Argument(other) if other.what == what);
                    match self.bare(&format.arguments[what as usize])? {
                        There::Format(pieces, arguments) if format.pieces.iter().filter(is_it).count() == 1 => {
                            Some((what, pieces, arguments))
                        }
                        _ => None,
                    }
                }
                _ => None,
            };
            let Some((what, pieces, arguments)) = inner else {
                at += 1;
                continue;
            };
            let mut inner = self.settled(pieces, arguments)?;
            let more = inner.arguments.len() as u32;
            format.arguments.splice(what as usize..=what as usize, inner.arguments);
            renumber(&mut format.pieces, |number| if number > what { number - 1 + more } else { number });
            renumber(&mut inner.pieces, |number| number + what);
            format.pieces.splice(at..=at, inner.pieces);
            // The same place again: it can be another format.
        }
        Ok(())
    }

    /// Takes in the literals that are arguments: `"{} {}", "a", b` is `"a {}", b`.
    fn take_in_literals(&self, format: &mut Format<'a>) -> Reads<()> {
        let mut is_gone = vec![false; format.arguments.len()];
        for piece in &mut format.pieces {
            if let Piece::Argument(argument) = piece
                && is_usual(argument)
                && argument.how == How::Display
                && let Some(text) = self.text_of(&self.bare(&format.arguments[argument.what as usize])?)?
            {
                is_gone[argument.what as usize] = true;
                *piece = Piece::Text(text);
            }
        }
        renumber(&mut format.pieces, |number| {
            is_gone[number as usize] = false;
            number
        });
        let places = is_gone.iter().scan(0, |next, &is_gone| {
            let place = *next;
            *next += u32::from(!is_gone);
            Some(place)
        });
        let places: Vec<u32> = places.collect();
        let mut gone = is_gone.iter();
        format.arguments.retain(|_| gone.next() == Some(&false));
        renumber(&mut format.pieces, |number| places[number as usize]);
        Ok(())
    }

    /// What a literal shows, if it can become a part of the text.
    fn text_of(&self, there: &There<'a>) -> Reads<Option<String>> {
        Ok(match there {
            There::Node(at) if at.kind() == NodeKind::Literal => {
                let (tokens, token) = at.token();
                match literal::value(tokens, token) {
                    Some(Meaning::Text(text)) => Some(text.into_owned()),
                    Some(Meaning::Int(number, ty)) => is_small(number, ty).then(|| number.to_string()),
                    None if tokens.list[token as usize].is_unknown() => return Err("a text that nobody knows here"),
                    _ => None,
                }
            }
            There::Value(Value::Text(text)) => Some(text.clone()),
            There::Value(Value::Number(number)) => Some(number.to_string()),
            There::Value(Value::TextOf(file)) => {
                // Only its length counts, unless it is written in several parts.
                let size = self.of.outside.size_of(file).ok_or("a file that cannot be read")?;
                if size > LONGEST {
                    return Err("a long file as a part of a format");
                }
                Some("\0".repeat(size))
            }
            There::Value(Value::Unknown) => return Err("a text that nobody knows here"),
            _ => None,
        })
    }
}

/// Whether an integer fits its type. Without a suffix, it is one of `i32`.
fn is_small(number: u128, ty: &str) -> bool {
    let bits = match ty {
        "" => 31,
        "isize" => 63,
        "usize" => 64,
        _ if ty.starts_with('f') => return false,
        _ => match ty[1..].parse::<u32>() {
            Ok(bits) => bits - u32::from(ty.starts_with('i')),
            Err(_) => return false,
        },
    };
    bits == 128 || number >> bits == 0
}

fn renumber(pieces: &mut [Piece], mut change: impl FnMut(u32) -> u32) {
    for piece in pieces {
        let Piece::Argument(argument) = piece else { continue };
        argument.what = change(argument.what);
        for count in [&mut argument.width, &mut argument.precision] {
            if let Some(Count::Of(what)) = count {
                *what = change(*what);
            }
        }
    }
}

/// Whether nothing is said about how an argument is shown but the trait.
fn is_usual(of: &Argument<u32>) -> bool {
    let Argument { fill, align, sign, is_alternate, has_zeros, hex, width, precision, .. } = of;
    fill.is_none()
        && align.is_none()
        && sign.is_none()
        && !is_alternate
        && !has_zeros
        && hex.is_none()
        && width.is_none()
        && precision.is_none()
}

/// How many bytes a format with arguments has, and how each of them is used.
fn encoded(pieces: &[Piece]) -> (usize, Vec<(u32, Use)>) {
    let mut uses: Vec<(u32, Use)> = Vec::new();
    let mut place = |argument: u32, how: Use| {
        uses.iter().position(|&known| known == (argument, how)).unwrap_or_else(|| {
            uses.push((argument, how));
            uses.len() - 1
        })
    };
    // The zero at the end.
    let mut size = 1;
    let mut text = String::new();
    let mut next = 0;
    for (n, piece) in pieces.iter().enumerate() {
        let of = match piece {
            Piece::Text(more) => {
                text.push_str(more);
                if !matches!(pieces.get(n + 1), Some(Piece::Text(_))) {
                    size += size_of_text(&text);
                    text.clear();
                }
                continue;
            }
            Piece::Argument(of) => of,
        };
        let at = place(of.what, Use::Shown(of.how));
        size += 1;
        if flags(of) != 0x6000_0020 {
            size += 4;
            for count in [of.width, of.precision].into_iter().flatten() {
                let is_said = match count {
                    Count::Is(number) => number != 0,
                    Count::Of(what) => {
                        place(what, Use::Number);
                        true
                    }
                };
                size += 2 * usize::from(is_said);
            }
        }
        size += 2 * usize::from(at != next);
        next = at + 1;
    }
    (size, uses)
}

/// Each part has its length in front of it, in one byte or in three.
fn size_of_text(mut text: &str) -> usize {
    let mut size = 0;
    while !text.is_empty() {
        let length = text.floor_char_boundary(LONGEST);
        size += length + if length < 0x80 { 1 } else { 3 };
        text = &text[length..];
    }
    size
}

fn flags(of: &Argument<u32>) -> u32 {
    let align = match of.align {
        Some(Align::Left) => 0,
        Some(Align::Right) => 1,
        Some(Align::Center) => 2,
        None => 3,
    };
    of.fill.unwrap_or(' ') as u32
        | u32::from(of.sign == Some(Plus::Plus)) << 21
        | u32::from(of.sign == Some(Plus::Minus)) << 22
        | u32::from(of.is_alternate) << 23
        | u32::from(of.has_zeros) << 24
        | u32::from(of.hex == Some(Hex::Lower)) << 25
        | u32::from(of.hex == Some(Hex::Upper)) << 26
        | u32::from(of.width.is_some()) << 27
        | u32::from(of.precision.is_some()) << 28
        | align << 29
}

fn name_of(how: Use) -> &'static str {
    match how {
        Use::Number => "from_usize",
        Use::Shown(How::Display) => "new_display",
        Use::Shown(How::Debug) => "new_debug",
        Use::Shown(How::LowerExp) => "new_lower_exp",
        Use::Shown(How::UpperExp) => "new_upper_exp",
        Use::Shown(How::Octal) => "new_octal",
        Use::Shown(How::Pointer) => "new_pointer",
        Use::Shown(How::Binary) => "new_binary",
        Use::Shown(How::LowerHex) => "new_lower_hex",
        Use::Shown(How::UpperHex) => "new_upper_hex",
    }
}
