//! What a JSON or TOML file says.

use std::borrow::Cow;
use std::collections::BTreeMap;

/// A value that may borrow from the text it was read from.
#[derive(Clone, Debug, PartialEq)]
pub enum Value<'a> {
    /// `null` in JSON. TOML has none.
    Nothing,
    Bool(bool),
    /// A number, or a date in TOML, as the file writes it.
    Word(Cow<'a, str>),
    Text(Cow<'a, str>),
    List(Vec<Value<'a>>),
    /// Ordered by name, as in Cargo's own tables.
    Table(Table<'a>),
}

pub type Table<'a> = BTreeMap<Cow<'a, str>, Value<'a>>;

impl<'a> Value<'a> {
    /// The value at the end of a path of names.
    pub fn at(&self, path: &[&str]) -> Option<&Value<'a>> {
        path.iter().try_fold(self, |value, name| value.table()?.get(*name))
    }

    pub fn text(&self) -> Option<&str> {
        if let Value::Text(text) = self { Some(text) } else { None }
    }

    pub fn bool(&self) -> Option<bool> {
        if let Value::Bool(yes) = self { Some(*yes) } else { None }
    }

    /// A whole decimal number. TOML allows `_` between its digits.
    pub fn number(&self) -> Option<i64> {
        if let Value::Word(word) = self { word.replace('_', "").parse().ok() } else { None }
    }

    pub fn list(&self) -> Option<&[Value<'a>]> {
        if let Value::List(list) = self { Some(list) } else { None }
    }

    pub fn table(&self) -> Option<&Table<'a>> {
        if let Value::Table(table) = self { Some(table) } else { None }
    }

    /// The texts of a list. Nothing if it is no list, or has anything else in it.
    pub fn texts(&self) -> Option<Vec<String>> {
        self.list()?.iter().map(|value| value.text().map(str::to_owned)).collect()
    }

    /// The same without the text it was read from.
    pub fn into_owned(self) -> Value<'static> {
        let owned = |text: Cow<'a, str>| Cow::Owned(text.into_owned());
        match self {
            Value::Nothing => Value::Nothing,
            Value::Bool(yes) => Value::Bool(yes),
            Value::Word(word) => Value::Word(owned(word)),
            Value::Text(text) => Value::Text(owned(text)),
            Value::List(list) => Value::List(list.into_iter().map(Value::into_owned).collect()),
            Value::Table(table) => {
                Value::Table(table.into_iter().map(|(name, value)| (owned(name), value.into_owned())).collect())
            }
        }
    }
}
