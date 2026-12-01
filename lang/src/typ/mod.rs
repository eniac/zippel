//! The `lang`-level type system: source types, kinds, qualifiers, and type inference.
//!
//! Parsed types are [`UTyp`](crate::typ::UTyp) (symbolic sizes, a source
//! position on every part); concretization lowers them to [`CTyp`](crate::typ::CTyp), with
//! numeric sizes and no positions. The IR-level counterpart is `backend::ATyp`.

/// Bridge from source types to the `arkworks`-flavoured base types.
pub mod ark;
mod ctyp;
mod distribution;
/// Kind-directed type inference (`TypeTable`, `TypeError`).
pub mod infer;
pub mod instantiate;
mod kind;
/// Least-upper bounds joining operand types of binary operations.
pub mod lub;
mod nothing;
mod poly;
mod qualifier;
/// Substitutions for type aliases and symbolic sizes.
pub mod subst;
mod typevar;
/// Kind-aware unification of source types.
pub mod unify;

use crate::ast::Size;
use crate::ast::item::TypeAliases;
pub use crate::ast::range::{CRange, Range, RangeError, RangeTraversal};
use crate::ast::spanned::Spanned;
use crate::id::Tid;

pub use ark::Ark;
pub use ctyp::{CTyp, CTyps};
pub use distribution::Distribution;
pub use infer::{TypeError, TypeTable};
pub use kind::{CKind, Kind, UKind};
pub use lub::LubError;
pub use nothing::Nothing;
pub use poly::{PolyShapeError, PolyTyp};
pub use qualifier::Qualifier;
pub use subst::SizeSubsts;
pub use typevar::{CTypeVar, CTypeVars, TypeVar, TypeVars, UTypeVar, UTypeVars};

use share::Ctx;
use std::fmt;

/// A type as written, with symbolic sizes and the source position of each part.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum UTyp {
    /// Polynomial over base type T, in the encoding [`PolyTyp`] names (source `Uni<F, D>`,
    /// `Mle<F, N>` or `Poly<F, V, D>`).
    Poly(Tid, PolyTyp<Spanned<Size>>),
    /// Vector of the given length and element type
    Vec(Box<Spanned<UTyp>>, Spanned<Size>),
    /// Tid type [Tid]
    Base(Tid),
    /// Fin within range
    Fin(Range<Size>),
    /// Unit type (verify/protocol return)
    Unit,
    /// Boolean type (result of `==`)
    Bool,
    /// Record type with named fields
    Record(Ctx<Spanned<String>, Spanned<UTyp>>),
}

impl UTyp {
    /// This type with every size evaluated at `sizes` and every alias in `aliases` expanded.
    ///
    /// # Errors
    /// A size does not evaluate under `sizes`.
    pub fn concretize(
        &self,
        sizes: &Ctx<Tid, usize>,
        aliases: &TypeAliases,
    ) -> Result<CTyp, crate::ast::EvalError> {
        Ok(match self {
            UTyp::Poly(b, shape) => {
                CTyp::Poly(b.clone(), shape.clone().try_map(|s| s.node.eval(sizes))?)
            }
            UTyp::Vec(elem, n) => CTyp::Vec(
                Box::new(elem.node.concretize(sizes, aliases)?),
                n.node.eval(sizes)?,
            ),
            UTyp::Base(b) => match aliases.get(b) {
                Some(aliased) => aliased.concretize(sizes, aliases)?,
                None => CTyp::Base(b.clone()),
            },
            UTyp::Fin(r) => CTyp::Fin(r.concretize(sizes)?),
            UTyp::Unit => CTyp::Unit,
            UTyp::Bool => CTyp::Bool,
            UTyp::Record(fields) => CTyp::Record(
                fields
                    .iter()
                    .map(|(name, t)| Ok((name.node.clone(), t.node.concretize(sizes, aliases)?)))
                    .collect::<Result<Ctx<_, _>, crate::ast::EvalError>>()?,
            ),
        })
    }
}

impl UTyp {
    /// Calls `f` on every size in this type, including those of the aliases in `aliases` it
    /// names.
    pub fn for_each_size(&self, aliases: &TypeAliases, f: &mut dyn FnMut(&Size)) {
        match self {
            UTyp::Poly(_, shape) => shape.sizes().into_iter().for_each(|s| f(&s.node)),
            UTyp::Vec(elem, n) => {
                elem.node.for_each_size(aliases, f);
                f(&n.node);
            }
            UTyp::Fin(range) => range.bounds().for_each(|s| f(&s.node)),
            UTyp::Record(fields) => fields
                .iter()
                .for_each(|(_, t)| t.node.for_each_size(aliases, f)),
            UTyp::Base(b) => {
                if let Some(aliased) = aliases.get(b) {
                    aliased.for_each_size(aliases, f);
                }
            }
            UTyp::Unit | UTyp::Bool => {}
        }
    }
}

/// Zippel type syntax, e.g. `Uni<F, 3>`, `Mle<F, 2>`, `Poly<F, 2, 3>`, `[F; 4]`, `{a: F, b: G}`.
impl fmt::Display for UTyp {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            UTyp::Poly(b, PolyTyp::Uni { degree }) => write!(f, "Uni<{b}, {}>", degree.node),
            UTyp::Poly(b, PolyTyp::Mle { vars }) => write!(f, "Mle<{b}, {}>", vars.node),
            UTyp::Poly(b, PolyTyp::General { vars, degree }) => {
                write!(f, "Poly<{b}, {}, {}>", vars.node, degree.node)
            }
            UTyp::Base(base) => write!(f, "{base}"),
            UTyp::Vec(t, n) => write!(f, "[{t}; {}]", n.node),
            UTyp::Fin(r) => write!(f, "Fin<{r}>"),
            UTyp::Unit => f.write_str("Unit"),
            UTyp::Bool => f.write_str("Bool"),
            UTyp::Record(fields) => {
                f.write_str("{")?;
                for (i, (name, typ)) in fields.iter().enumerate() {
                    if i > 0 {
                        f.write_str(", ")?;
                    }
                    write!(f, "{}: {typ}", name.node)?;
                }
                f.write_str("}")
            }
        }
    }
}
