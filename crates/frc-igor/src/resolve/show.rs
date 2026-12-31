//! What Scalpel found, written so that a person can check it (`FRC_IGOR_SHOW_NAMES`).
//!
//! A place is `line:column`, and that of a call behind `in` for everything that the call wrote.

use frc_scalpel::names::{Answer, Def, DefKind, Link, Name, Resolved, Space};
use rustc_hir::def_id::{DefId, LOCAL_CRATE};
use rustc_span::Span;

use super::bodies::Meanings;
use super::outside::node_of;
use super::{Line, Resolve, Shown};

impl Resolve<'_> {
    /// Notes a call, unless its macro has to wait.
    pub(super) fn show_call(&mut self, path: &rustc_ast::Path, answer: Answer) {
        if self.shown.is_none() || answer == Answer::NotYet {
            return;
        }
        let call = format!("call {} {}", self.place(path.span), rustc_ast_pretty::pprust::path_to_string(path));
        self.shown.as_mut().expect("it was there").push((call, answer));
    }

    pub(super) fn show_calls(&mut self) -> Vec<String> {
        let calls = self.shown.take().unwrap_or_default();
        let show = |(call, answer)| match answer {
            Answer::Found(def) => format!("{call} = {}", self.path_of(def)),
            _ => format!("{call} = nothing"),
        };
        calls.into_iter().map(show).collect()
    }

    pub(super) fn show_import(&self, number: u32, found: [Option<Def>; 3]) -> String {
        let found = Space::ALL.iter().zip(found).filter_map(|(space, def)| Some((space, def?)));
        let found: Vec<_> = found.map(|(space, def)| format!("{space:?} {}", self.path_of(def))).collect();
        format!("import {} = {}", self.place_of_node(number), found.join(", "))
    }

    pub(super) fn show_name(&self, module: Def, (name, space, shown, rival): &Line) -> String {
        let name = self.names.world.words.text(Name(*name));
        let rival = rival.as_ref().map(|rival| format!(", or {}", self.show_shown(rival))).unwrap_or_default();
        format!("name {}: {space:?} {name} = {}{rival}", self.path_of(module), self.show_shown(shown))
    }

    pub(super) fn show_opened(&self, module: Def, names: usize) -> String {
        format!("opened {} with {names} names", self.path_of(module))
    }

    /// The paths and jumps in signatures and bodies. Nobody needs to read what `u8` is, or that a new variable is itself.
    pub(super) fn show_meanings(&self, Meanings { paths, labels, .. }: &Meanings) -> Vec<String> {
        let place = |node| self.place(self.events.spans[&node]);
        let paths = paths.iter().filter_map(|&(node, Resolved { def, left })| {
            let meaning = match def.kind {
                DefKind::Primitive if left == 0 => return None,
                DefKind::Local | DefKind::TypeParam | DefKind::ConstantParam if def.number == node * 2 => return None,
                DefKind::Local => format!("variable {}", place(def.number / 2)),
                DefKind::SelfType | DefKind::SelfParam | DefKind::SelfConstructor => {
                    format!("{:?} {}", def.kind, self.path_of(def))
                }
                _ => self.path_of(def),
            };
            let left = if left == 0 { String::new() } else { format!(", {left} left") };
            Some(format!("path {} {} = {meaning}{left}", place(node), self.written(node)))
        });
        let jumps = labels.iter().map(|&(node, target)| {
            format!("jump {} {} = {}", place(node), self.written(node), target.map_or("nothing".into(), place))
        });
        paths.chain(jumps).collect()
    }

    fn written(&self, node: u32) -> String {
        self.tcx.sess.source_map().span_to_snippet(self.events.spans[&node]).unwrap_or_default().replace('\n', " ")
    }

    fn show_shown(&self, Shown { def, vis, chain }: &Shown) -> String {
        let mut text = self.path_of(*def);
        for link in chain {
            text += &match *link {
                Link::Single(node) => format!(" by {}", self.place_of_node(node)),
                Link::Glob(node) => format!(" by * {}", self.place_of_node(node)),
                Link::Crate(node) => format!(" by crate {}", self.place_of_node(node)),
                Link::MacroUse => " by macro_use".to_owned(),
                Link::MacroExport => " by macro_export".to_owned(),
            };
        }
        match vis {
            Some(module) => format!("{text} for {}", self.path_of(*module)),
            None => text,
        }
    }

    fn path_of(&self, def: Def) -> String {
        let id: DefId = match def.kind {
            DefKind::Primitive | DefKind::Builtin | DefKind::OpenCrate => {
                return format!("{:?} {}", def.kind, self.names.world.words.text(Name(def.number)));
            }
            DefKind::Tool | DefKind::OfTool | DefKind::Helper | DefKind::EarlyHelper | DefKind::Error => {
                return format!("{:?}", def.kind);
            }
            _ => match node_of(def) {
                Some(node) => self.defs[&node.as_u32()].to_def_id(),
                None => self.names.world.def_id(def),
            },
        };
        let krate = if id.krate == LOCAL_CRATE { "crate".into() } else { self.tcx.crate_name(id.krate).to_string() };
        krate + &self.tcx.def_path(id).to_string_no_crate_verbose()
    }

    fn place_of_node(&self, node: u32) -> String {
        self.defs.get(&node).map_or("nowhere".to_owned(), |&def| self.place(self.tcx.source_span(def)))
    }

    fn place(&self, span: Span) -> String {
        let map = self.tcx.sess.source_map();
        let calls = span.macro_backtrace().map(|call| call.call_site);
        let places = std::iter::once(span).chain(calls).map(|span| {
            let start = map.lookup_char_pos(span.lo());
            format!("{}:{}", start.line, start.col.0 + 1)
        });
        places.collect::<Vec<_>>().join(" in ")
    }
}
