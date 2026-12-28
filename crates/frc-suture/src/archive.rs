//! Static archives (`.a`, `.rlib`), read in place, in the forms of GNU and BSD, and thin ones.
//!
//! All forms share the header of a member and differ in how they write long names. An archive does not say which form it
//! has, so each member is taken as it comes. The index of symbols at the start is skipped: whoever wants to know what a
//! member defines has to read its symbols anyway.

use crate::object::{Fault, part};

/// A file in an archive.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Member<'a> {
    /// The name of the file. In a thin archive this is a path that starts at the folder of the archive.
    pub name: &'a [u8],
    /// How long it is.
    pub size: u64,
    /// Its contents. A thin archive does not have them.
    pub bytes: Option<&'a [u8]>,
}

/// The members of an archive in their order, without the index of symbols and the table of names.
pub fn members(file: &[u8]) -> Result<Vec<Member<'_>>, Fault> {
    use Fault::{Broken, Unsupported};
    let is_thin = match file.first_chunk() {
        Some(b"!<arch>\n") => false,
        Some(b"!<thin>\n") => true,
        _ => return Err(Unsupported("not an archive")),
    };
    let mut members = Vec::new();
    let mut long_names: &[u8] = &[];
    let mut at = 8;
    while at < file.len() as u64 {
        let head = part(file, at, 60).ok_or(Broken("the archive ends inside of a header"))?;
        if !head.ends_with(b"`\n") {
            return Err(Broken("no header where one should be"));
        }
        let size = number(&head[48..58]).ok_or(Broken("a member without a size"))?;
        let start = at + 60;
        let field = head[..16].trim_ascii_end();

        // The members with a meaning of their own have their contents in thin archives too.
        let is_table = matches!(field, b"/" | b"/SYM64/" | b"//");
        let bytes = if is_thin && !is_table {
            None
        } else {
            Some(part(file, start, size).ok_or(Broken("a member is longer than the archive"))?)
        };
        // They start at even places. The last one may lack the byte that fills the gap.
        at = (start + bytes.map_or(0, |_| size)).next_multiple_of(2);
        if is_table {
            if field == b"//" {
                long_names = bytes.unwrap_or_default();
            }
            continue;
        }
        let mut member = Member { name: field, size, bytes };
        if let Some(len) = field.strip_prefix(b"#1/") {
            // BSD: the name comes first in the contents, filled up with zeros.
            let (Some(len), Some(bytes)) = (number(len), bytes) else {
                return Err(Broken("a long name without a length"));
            };
            let name = part(bytes, 0, len).ok_or(Broken("a name is longer than its member"))?;
            let end = name.iter().position(|&byte| byte == 0).unwrap_or(name.len());
            member = Member { name: &name[..end], size: size - len, bytes: Some(&bytes[len as usize..]) };
        } else if let Some(offset) = field.strip_prefix(b"/") {
            // GNU: the name is in the table, where it ends with `/` and a new line.
            if offset.contains(&b':') {
                return Err(Unsupported("a thin archive of members of archives"));
            }
            let rest = number(offset).and_then(|offset| long_names.get(usize::try_from(offset).ok()?..));
            let rest = rest.ok_or(Broken("a long name that does not exist"))?;
            let line = rest.split(|&byte| byte == b'\n').next().unwrap_or_default();
            member.name = line.strip_suffix(b"/").ok_or(Broken("a long name without an end"))?;
        } else if let Some(name) = field.strip_suffix(b"/") {
            member.name = name;
        }
        if !matches!(member.name, b"__.SYMDEF" | b"__.SYMDEF SORTED" | b"__.SYMDEF_64" | b"__.SYMDEF_64 SORTED") {
            members.push(member);
        }
    }
    Ok(members)
}

/// A decimal number with spaces behind it.
fn number(field: &[u8]) -> Option<u64> {
    let digits = field.trim_ascii_end();
    if digits.is_empty() || !digits.iter().all(u8::is_ascii_digit) {
        return None;
    }
    str::from_utf8(digits).ok()?.parse().ok()
}
