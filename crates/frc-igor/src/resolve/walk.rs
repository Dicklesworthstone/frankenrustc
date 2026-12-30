//! Tells Scalpel what a piece of the crate declares, in the order in which rustc's resolver looks at it.
//!
//! After `rustc_resolve/src/def_collector.rs` and `rustc_resolve/src/build_reduced_graph.rs` at 6f5af70d5 (MIT or
//! Apache-2.0).

use frc_scalpel::hygiene::Context;
use frc_scalpel::names::{
    Constructor, Def, DefKind, Ident, Names, Place, Space, Tree, TreeKind, Uses, Vis, WrittenVis,
};
use rustc_ast::attr::{contains_name, find_by_name};
use rustc_ast::token::TokenKind;
use rustc_ast::tokenstream::TokenTree;
use rustc_ast::visit::{self, AssocCtxt, Visitor, WalkItemKind};
use rustc_ast::{self as ast, AssocItemKind, ForeignItemKind, ItemKind, NodeId, StmtKind, UseTreeKind, VisibilityKind};
use rustc_attr_ir::{Attribute, AttributeKind, MacroUseArgs};
use rustc_attr_parsing::AttributeParser;
use rustc_hir::def::CtorKind;
use rustc_span::{Span, sym};

use super::Wrong;
use super::outside::{Outside, local};

pub struct Walk<'a, 'tcx> {
    pub names: &'a mut Names<Outside<'tcx>>,
    pub place: Place,
    /// Whether this is an attribute of a module or of the crate.
    pub in_attribute: bool,
}

/// A visibility with its path, which [`WrittenVis`] only borrows.
enum OwnedVis {
    Public,
    Inherited,
    In(Vec<Ident>),
}

impl OwnedVis {
    fn written(&self) -> WrittenVis<'_> {
        match self {
            OwnedVis::Public => WrittenVis::Public,
            OwnedVis::Inherited => WrittenVis::Inherited,
            OwnedVis::In(path) => WrittenVis::In(path),
        }
    }
}

impl Walk<'_, '_> {
    fn context(&mut self, span: Span) -> Context {
        self.names.world.context(span.ctxt(), &mut self.names.contexts)
    }

    fn ident(&mut self, ident: rustc_span::Ident) -> Ident {
        self.names.world.ident(ident, &mut self.names.contexts)
    }

    fn written_vis(&mut self, vis: &ast::Visibility) -> OwnedVis {
        match &vis.kind {
            _ if self.names.world.wrong == Some(Wrong::Vis) => OwnedVis::Public,
            VisibilityKind::Public => OwnedVis::Public,
            VisibilityKind::Inherited => OwnedVis::Inherited,
            VisibilityKind::Restricted { path, .. } => {
                OwnedVis::In(self.names.world.path(path, &mut self.names.contexts))
            }
        }
    }

    fn vis(&mut self, vis: &ast::Visibility) -> Vis {
        let vis = self.written_vis(vis);
        self.names.visibility(&self.place, vis.written())
    }

    /// A call that makes no item of the module, or something in an enum or trait.
    fn call(&mut self, node: NodeId, declares: bool) {
        let expansion = self.names.world.call(node.placeholder_to_expn_id(), &mut self.names.contexts);
        if self.in_attribute {
            self.names.attribute_call(&self.place, expansion);
        } else {
            self.names.call(&self.place, expansion, declares);
        }
    }

    fn item_call(&mut self, node: NodeId) {
        let expansion = self.names.world.call(node.placeholder_to_expn_id(), &mut self.names.contexts);
        self.names.item_call(&mut self.place, expansion);
    }

    fn declare(&mut self, name: rustc_span::Ident, space: Space, def: Def, vis: Vis) {
        let name = self.ident(name);
        self.names.declare(&self.place, name, space, def, vis);
    }

    fn structure(&mut self, name: rustc_span::Ident, node: NodeId, vis: Vis, open: bool, data: &ast::VariantData) {
        let name = self.ident(name);
        let is_variant = matches!(self.names.def_of(self.place.module).kind, DefKind::Enum);
        // What is in a variant can be seen wherever the variant can.
        let fields = if is_variant { &[][..] } else { data.fields() };
        let fields: Vec<_> = fields.iter().map(|field| self.written_vis(&field.vis)).collect();
        let fields: Vec<_> = fields.iter().map(OwnedVis::written).collect();
        let constructor =
            CtorKind::from_ast(data).map(|(_, node)| Constructor { def: local(DefKind::Item, node), fields: &fields });
        self.names.structure(&self.place, name, local(DefKind::Item, node), vis, open, constructor);
    }

    fn open_module(&mut self, item: &ast::Item, name: rustc_span::Ident, kind: DefKind, vis: Vis) {
        let (name, context) = (self.ident(name), self.context(item.span));
        let no_prelude = kind == DefKind::Module && contains_name(&item.attrs, sym::no_implicit_prelude);
        self.place = self.names.open_module(&self.place, name, local(kind, item.id), vis, context, no_prelude);
    }

    /// Everything but macros. Afterwards, [`Walk::place`] is where the parts of the item stand.
    fn item(&mut self, item: &ast::Item) {
        let vis = self.vis(&item.vis);
        let def = local(DefKind::Item, item.id);
        match &item.kind {
            ItemKind::Use(tree) => {
                let written = self.tree(tree, item.id);
                if contains_name(&item.attrs, sym::prelude_import) {
                    self.names.use_prelude(&self.place, &written);
                } else {
                    self.names.use_item(&self.place, &written, vis);
                }
            }
            ItemKind::ExternCrate(original, name) => {
                let original = original.map(|original| self.names.world.name(original));
                let name = self.ident(*name);
                let session = self.names.world.tcx.sess;
                let macros = match AttributeParser::parse_limited_sym(session, &item.attrs, &[sym::macro_use]) {
                    Some(Attribute::Parsed(AttributeKind::MacroUse { arguments, .. })) => Some(match arguments {
                        MacroUseArgs::UseAll => None,
                        MacroUseArgs::UseSpecific(names) => {
                            Some(names.iter().map(|&name| self.ident(name)).collect::<Vec<_>>())
                        }
                    }),
                    _ => None,
                };
                let macros = macros.as_ref().map(Option::as_deref);
                self.names.extern_crate(&self.place, original, name, vis, macros, item.id.as_u32());
            }
            ItemKind::Mod(_, name, _) => self.open_module(item, *name, DefKind::Module, vis),
            ItemKind::Enum(name, ..) => self.open_module(item, *name, DefKind::Enum, vis),
            ItemKind::Trait(item_trait) => self.open_module(item, item_trait.ident, DefKind::Trait, vis),
            ItemKind::Const(item) => self.declare(item.ident, Space::Values, def, vis),
            ItemKind::Delegation(item) => self.declare(item.ident, Space::Values, def, vis),
            ItemKind::Static(item) => self.declare(item.ident, Space::Values, def, vis),
            ItemKind::Fn(function) => {
                self.declare(function.ident, Space::Values, def, vis);
                if let Some((name, uses)) = as_macro(item, function.ident) {
                    let name = self.ident(name);
                    self.names.procedural_macro(&self.place, name, local(DefKind::Macro(uses), item.id), vis);
                }
            }
            ItemKind::TyAlias(item) => self.declare(item.ident, Space::Types, def, vis),
            ItemKind::TraitAlias(item) => self.declare(item.ident, Space::Types, def, vis),
            ItemKind::Struct(name, _, data) => {
                self.structure(*name, item.id, vis, contains_name(&item.attrs, sym::non_exhaustive), data);
            }
            ItemKind::Union(name, ..) => self.declare(*name, Space::Types, def, vis),
            ItemKind::Impl(_)
            | ItemKind::ForeignMod(_)
            | ItemKind::GlobalAsm(_)
            | ItemKind::ConstBlock(_)
            | ItemKind::TestBinderConstraints(_) => {}
            ItemKind::MacroDef(..) | ItemKind::MacCall(_) | ItemKind::DelegationMac(_) => {
                unreachable!("calls and macros are looked at elsewhere")
            }
        }
    }

    fn tree(&mut self, tree: &ast::UseTree, node: NodeId) -> Tree {
        let path = self.names.world.path(&tree.prefix, &mut self.names.contexts);
        let kind = match &tree.kind {
            UseTreeKind::Simple(rename) => TreeKind::Simple(rename.map(|rename| self.ident(rename))),
            &UseTreeKind::Glob(star) => TreeKind::Glob(self.context(star)),
            UseTreeKind::Nested { items, .. } => {
                TreeKind::Nested(items.iter().map(|item| self.tree(&item.inner, item.id)).collect())
            }
        };
        let is_wrong = self.names.world.wrong == Some(Wrong::Chain);
        Tree { path, kind, context: self.context(tree.span()), number: node.as_u32() + u32::from(is_wrong) }
    }

    fn macro_def(&mut self, item: &ast::Item, name: rustc_span::Ident, definition: &ast::MacroDef) {
        // The compiler's own crates have macros that the compiler expands. What their rules say means nothing.
        let session = self.names.world.tcx.sess;
        let attribute = AttributeParser::parse_limited_sym(session, &item.attrs, &[sym::rustc_builtin_macro]);
        let facts = attribute.map(|attribute| self.names.world.facts_of(name.name, &[attribute])).unwrap_or_default();
        let builtin = facts.builtin.and_then(|builtin| self.names.world.builtins.get(&builtin).copied());
        let def = local(DefKind::Macro(builtin.unwrap_or_else(|| uses(definition))), item.id);
        self.names.world.add_macro(def, facts);
        let name = self.ident(name);
        if definition.macro_rules {
            let is_exported = contains_name(&item.attrs, sym::macro_export);
            let mut after = self.place;
            self.names.macro_rules(&mut after, name, def, is_exported);
            visit::walk_item(self, item);
            self.place = after;
        } else {
            let vis = self.vis(&item.vis);
            self.names.macro_item(&self.place, name, def, vis);
            visit::walk_item(self, item);
        }
    }

    fn field(&mut self, field: &ast::FieldDef) {
        if field.is_placeholder {
            self.call(field.id, false);
        } else {
            self.vis(&field.vis);
            visit::walk_field_def(self, field);
        }
    }

    /// The attributes of a module or of the crate, which come after everything in it.
    fn own_attributes(&mut self, attributes: &[ast::Attribute]) {
        let before = std::mem::replace(&mut self.in_attribute, true);
        attributes.iter().for_each(|attribute| self.visit_attribute(attribute));
        self.in_attribute = before;
    }
}

/// How a macro can be called, from the start of its rules: `(…) => …`, `attr (…) (…) => …` or `derive () (…) => …`.
fn uses(definition: &ast::MacroDef) -> Uses {
    let mut uses = Uses(0);
    let mut at_rule = true;
    for tree in definition.body.tokens.iter() {
        let how = match tree {
            TokenTree::Token(token, _) if at_rule => match token.ident().map(|(name, _)| name.name) {
                Some(sym::attr) => Uses::ATTRIBUTE,
                Some(sym::derive) => Uses::DERIVE,
                _ => continue,
            },
            TokenTree::Delimited(..) if at_rule => Uses::CALL,
            TokenTree::Token(token, _) => {
                at_rule = matches!(token.kind, TokenKind::Semi | TokenKind::Comma);
                continue;
            }
            TokenTree::Delimited(..) => continue,
        };
        uses = uses.and(how);
        at_rule = false;
    }
    if uses == Uses(0) { Uses::CALL } else { uses }
}

/// The macro that a function of a macro crate stands for.
fn as_macro(item: &ast::Item, name: rustc_span::Ident) -> Option<(rustc_span::Ident, Uses)> {
    if contains_name(&item.attrs, sym::proc_macro) {
        return Some((name, Uses::CALL));
    }
    if contains_name(&item.attrs, sym::proc_macro_attribute) {
        return Some((name, Uses::ATTRIBUTE));
    }
    let derive = find_by_name(&item.attrs, sym::proc_macro_derive)?;
    Some((derive.meta_item_list()?.first()?.ident()?, Uses::DERIVE))
}

/// `#[macro_use]`, or its old name.
fn keeps_rules(attributes: &[ast::Attribute]) -> bool {
    attributes.iter().any(|attribute| attribute.has_name(sym::macro_use) || attribute.has_name(sym::macro_escape))
}

impl<'ast> Visitor<'ast> for Walk<'_, '_> {
    fn visit_item(&mut self, item: &'ast ast::Item) {
        let in_attribute = std::mem::take(&mut self.in_attribute);
        match &item.kind {
            ItemKind::MacCall(_) => self.item_call(item.id),
            ItemKind::MacroDef(name, definition) => self.macro_def(item, *name, definition),
            kind => {
                let outside = self.place;
                self.item(item);
                if let ItemKind::Mod(..) = kind {
                    self.visit_vis(&item.vis);
                    kind.walk(&item.attrs, item.span, item.id, &item.vis, (), self);
                    self.own_attributes(&item.attrs);
                } else {
                    visit::walk_item(self, item);
                }
                let inside = std::mem::replace(&mut self.place, outside);
                let is_module = matches!(kind, ItemKind::Mod(..));
                if is_module && (keeps_rules(&item.attrs) || self.names.world.wrong == Some(Wrong::Rules)) {
                    self.names.keep_rules(&mut self.place, &inside);
                }
            }
        }
        self.in_attribute = in_attribute;
    }

    fn visit_block(&mut self, block: &'ast ast::Block) {
        let outside = self.place;
        if block.stmts.iter().any(|stmt| matches!(stmt.kind, StmtKind::Item(_) | StmtKind::MacCall(_))) {
            let context = self.context(block.span);
            self.place = self.names.open_block(&self.place, context);
        }
        visit::walk_block(self, block);
        self.place = outside;
    }

    fn visit_stmt(&mut self, stmt: &'ast ast::Stmt) {
        match stmt.kind {
            StmtKind::MacCall(_) => self.item_call(stmt.id),
            _ => visit::walk_stmt(self, stmt),
        }
    }

    fn visit_foreign_item(&mut self, item: &'ast ast::ForeignItem) {
        let (name, space) = match &item.kind {
            ForeignItemKind::Static(item) => (item.ident, Space::Values),
            ForeignItemKind::Fn(item) => (item.ident, Space::Values),
            ForeignItemKind::TyAlias(item) => (item.ident, Space::Types),
            ForeignItemKind::MacCall(_) => return self.call(item.id, true),
        };
        let vis = self.vis(&item.vis);
        self.declare(name, space, local(DefKind::Item, item.id), vis);
        visit::walk_item(self, item);
    }

    fn visit_variant(&mut self, variant: &'ast ast::Variant) {
        if variant.is_placeholder {
            return self.call(variant.id, true);
        }
        let vis = self.vis(&variant.vis);
        let is_open = contains_name(&variant.attrs, sym::non_exhaustive);
        self.structure(variant.ident, variant.id, vis, is_open, &variant.data);
        visit::walk_variant(self, variant);
    }

    fn visit_assoc_item(&mut self, item: &'ast ast::AssocItem, context: AssocCtxt) {
        let (name, space) = match &item.kind {
            AssocItemKind::Fn(item) => (item.ident, Space::Values),
            AssocItemKind::Delegation(item) => (item.ident, Space::Values),
            AssocItemKind::Const(item) => (item.ident, Space::Values),
            AssocItemKind::Type(item) => (item.ident, Space::Types),
            AssocItemKind::MacCall(_) => return self.call(item.id, context == AssocCtxt::Trait),
            AssocItemKind::DelegationMac(_) => unreachable!("rustc has expanded it"),
        };
        let vis = self.vis(&item.vis);
        if context == AssocCtxt::Trait {
            self.declare(name, space, local(DefKind::Member, item.id), vis);
        }
        visit::walk_assoc_item(self, item, context);
    }

    fn visit_variant_data(&mut self, data: &'ast ast::VariantData) {
        data.fields().iter().for_each(|field| self.field(field));
    }

    fn visit_field_def(&mut self, field: &'ast ast::FieldDef) {
        self.field(field);
    }

    fn visit_crate(&mut self, krate: &'ast ast::Crate) {
        if krate.is_placeholder {
            return self.call(krate.id, true);
        }
        krate.items.iter().for_each(|item| self.visit_item(item));
        self.own_attributes(&krate.attrs);
    }

    fn visit_attribute(&mut self, attribute: &'ast ast::Attribute) {
        if let ast::AttrKind::Normal(normal) = &attribute.kind
            && rustc_attr_parsing::is_builtin_attr(&normal.item)
        {
            let name = self.ident(normal.item.path.segments[0].ident);
            self.names.attribute(&self.place, name);
        }
        visit::walk_attribute(self, attribute);
    }

    fn visit_expr(&mut self, expr: &'ast ast::Expr) {
        match expr.kind {
            ast::ExprKind::MacCall(_) => self.call(expr.id, false),
            _ => visit::walk_expr(self, expr),
        }
    }

    fn visit_pat(&mut self, pat: &'ast ast::Pat) {
        match pat.kind {
            ast::PatKind::MacCall(_) => self.call(pat.id, false),
            _ => visit::walk_pat(self, pat),
        }
    }

    fn visit_ty(&mut self, ty: &'ast ast::Ty) {
        match ty.kind {
            ast::TyKind::MacCall(_) => self.call(ty.id, false),
            _ => visit::walk_ty(self, ty),
        }
    }

    fn visit_arm(&mut self, arm: &'ast ast::Arm) {
        if arm.is_placeholder { self.call(arm.id, false) } else { visit::walk_arm(self, arm) }
    }

    fn visit_expr_field(&mut self, field: &'ast ast::ExprField) {
        if field.is_placeholder { self.call(field.id, false) } else { visit::walk_expr_field(self, field) }
    }

    fn visit_pat_field(&mut self, field: &'ast ast::PatField) {
        if field.is_placeholder { self.call(field.id, false) } else { visit::walk_pat_field(self, field) }
    }

    fn visit_param(&mut self, param: &'ast ast::Param) {
        if param.is_placeholder { self.call(param.id, false) } else { visit::walk_param(self, param) }
    }

    fn visit_generic_param(&mut self, param: &'ast ast::GenericParam) {
        if param.is_placeholder { self.call(param.id, false) } else { visit::walk_generic_param(self, param) }
    }

    fn visit_where_predicate(&mut self, predicate: &'ast ast::WherePredicate) {
        if predicate.is_placeholder {
            self.call(predicate.id, false);
        } else {
            visit::walk_where_predicate(self, predicate);
        }
    }
}
