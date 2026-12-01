//! The top-level items of a source file, as written: declarations and type aliases.

use crate::ast::decl::UDecl;
use crate::ast::spanned::Spanned;
use crate::diagnostic::Diagnostic;
use crate::id::Tid;
use crate::typ::UTyp;
use share::Ctx;

/// A top-level item, as written.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Item {
    /// A protocol or function declaration.
    Decl(UDecl),
    /// `type Name = T;`
    TypeAlias(TypeAlias),
}

/// `type Name = T;`: a name for a type, expanded wherever the name is used.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TypeAlias {
    /// The alias's name, a type name.
    pub name: Spanned<Tid>,
    /// The aliased type.
    pub typ: Spanned<UTyp>,
}

/// Separates `items` into the declarations and the type aliases, each kept in source order.
pub fn split(items: Vec<Spanned<Item>>) -> (Vec<Spanned<UDecl>>, Vec<Spanned<TypeAlias>>) {
    let mut decls = Vec::new();
    let mut aliases = Vec::new();
    for item in items {
        let span = item.span;
        match item.node {
            Item::Decl(decl) => decls.push(Spanned::new(decl, span)),
            Item::TypeAlias(alias) => aliases.push(Spanned::new(alias, span)),
        }
    }
    (decls, aliases)
}

/// A module's type aliases by name, free of cycles, so expanding an alias always ends.
#[derive(Debug, Clone, Default, PartialEq, Eq, PartialOrd, Ord)]
pub struct TypeAliases(Ctx<Tid, UTyp>);

impl TypeAliases {
    /// The aliases `aliases` declare. A later alias of the same name replaces an earlier one.
    ///
    /// # Errors
    /// One diagnostic per cycle among the aliases (E0011).
    pub fn new(aliases: &[Spanned<TypeAlias>]) -> Result<Self, Vec<Diagnostic>> {
        let cycles = crate::semantic::check_type_alias_cycles(aliases);
        if !cycles.is_empty() {
            return Err(cycles);
        }
        let mut by_name = Ctx::new();
        for alias in aliases {
            by_name.insert(&alias.node.name.node, &alias.node.typ.node);
        }
        Ok(TypeAliases(by_name))
    }

    /// The type `name` aliases, if `name` is an alias.
    pub fn get(&self, name: &Tid) -> Option<&UTyp> {
        self.0.get(name)
    }
}
