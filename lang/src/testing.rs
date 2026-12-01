//! Helpers for tests across the workspace that build syntax by hand. Compiled only for tests
//! (`cfg(test)` or the `testing` feature): each value gets the empty span `0..0`, which
//! diagnostics read as "no location", so production code must not create one.

use crate::ast::arg::{Arg, CArg, UArg};
use crate::ast::phase::Phase;
use crate::ast::spanned::Spanned;
use crate::id::{Tid, Vid};
use crate::typ::TypeVar;
use crate::typ::{CTyp, Qualifier, UTyp};

/// `node` with the empty span `0..0`.
pub const fn dummy<T>(node: T) -> Spanned<T> {
    Spanned { node, span: 0..0 }
}

/// A parsed `instance` argument named `id` of type `typ`, with empty spans.
pub fn instance_arg(id: &str, typ: UTyp) -> UArg {
    Arg {
        qualifier: Some(dummy(Qualifier::Instance)),
        id: dummy(Vid::new(id)),
        typ: dummy(typ),
    }
}

/// A concrete `instance` argument named `id` of type `typ`, with empty spans.
pub fn concrete_instance_arg(id: &str, typ: CTyp) -> CArg {
    Arg {
        qualifier: Qualifier::Instance,
        id: dummy(Vid::new(id)),
        typ: dummy(typ),
    }
}

/// A type variable named `id` of kind `kind`, with an empty span.
pub fn typevar<P: Phase>(id: &Tid, kind: &P::Kind) -> TypeVar<P> {
    TypeVar {
        id: dummy(id.clone()),
        kind: kind.clone(),
    }
}
