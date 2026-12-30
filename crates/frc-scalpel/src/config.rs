//! What a crate is compiled for, as `cfg` asks for it (plan §9.6).

use std::collections::HashMap;

/// The settings that rustc gets from `--cfg` and from the target.
#[derive(Clone, Default, Debug)]
pub struct Config {
    /// For each name the values that it has. `None` is for the name alone, as in `cfg(unix)`.
    known: HashMap<Box<str>, Vec<Option<Box<str>>>>,
    /// That of the language, for `cfg(version("1.90"))`.
    version: [u16; 3],
}

impl Config {
    pub fn new(version: [u16; 3]) -> Config {
        Config { known: HashMap::new(), version }
    }

    pub fn set(&mut self, name: &str, value: Option<&str>) {
        let values = self.known.entry(name.into()).or_default();
        if !values.iter().any(|known| known.as_deref() == value) {
            values.push(value.map(Into::into));
        }
    }

    pub fn has(&self, name: &str, value: Option<&str>) -> bool {
        self.known.get(name).is_some_and(|values| values.iter().any(|known| known.as_deref() == value))
    }

    /// Whether the language has this version. No version has a name that is none.
    ///
    /// After `parse_version` in `rustc_attr_parsing/src/attributes/util.rs` at 6f5af70d5 (MIT or Apache-2.0).
    pub(crate) fn is_at_least(&self, version: &str) -> bool {
        let mut wanted = [0; 3];
        let mut parts = version.splitn(3, '.');
        for (at, wanted) in wanted.iter_mut().enumerate() {
            match parts.next().map(str::parse::<u16>) {
                Some(Ok(number)) => *wanted = number,
                None if at == 2 => {}
                _ => return false,
            }
        }
        self.version >= wanted
    }
}
