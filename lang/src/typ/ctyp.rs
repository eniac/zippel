//! Concrete types: what concretization produces and type inference, Graph IR lowering and the
//! backend read. Computed rather than written, so no part carries a source position; the
//! written form, with positions, is [`UTyp`].

use std::fmt;

use crate::ast::range::{CRange, RangeError};
use crate::ast::spanned::Spanned;
use crate::id::{Tid, TidSubst};
use crate::typ::kind::CKind;
use crate::typ::poly::PolyTyp;
use share::Ctx;

/// A concrete type.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum CTyp {
    /// Polynomial over a base type, in the encoding [`PolyTyp`] names.
    Poly(Tid, PolyTyp<usize>),
    /// Vector of the given length.
    Vec(Box<CTyp>, usize),
    /// A base type (a type variable's name).
    Base(Tid),
    /// An integer in the given range.
    Fin(CRange),
    /// Unit type (verify/protocol return).
    Unit,
    /// Boolean type (result of `==`).
    Bool,
    /// Record type with named fields.
    Record(Ctx<String, CTyp>),
    /// Internal type of an integer literal outside the finite-index range (or negated): it
    /// embeds into whichever scalar field the context selects, modulo its prime, and is never
    /// an index. No source syntax produces it.
    FieldLiteral,
}

impl CTyp {
    /// The base type `b`.
    pub fn base(b: &Tid) -> Self {
        CTyp::Base(b.clone())
    }
    /// A vector of `n` elements of type `elem`.
    pub fn vec(elem: &CTyp, n: usize) -> Self {
        CTyp::Vec(Box::new(elem.clone()), n)
    }
    /// An integer in `range`.
    pub fn fin(range: CRange) -> Self {
        CTyp::Fin(range)
    }
    /// The unit type.
    pub fn unit() -> Self {
        CTyp::Unit
    }
    /// The boolean type.
    pub fn bool() -> Self {
        CTyp::Bool
    }
    /// A univariate polynomial of degree at most `degree` over base type `b`.
    pub fn uni(b: &Tid, degree: usize) -> Self {
        CTyp::Poly(b.clone(), PolyTyp::Uni { degree })
    }
    /// A multilinear polynomial in `vars` variables over base type `b`.
    pub fn mle(b: &Tid, vars: usize) -> Self {
        CTyp::Poly(b.clone(), PolyTyp::Mle { vars })
    }
    /// A general polynomial in `vars` variables of degree at most `degree` in each, over base
    /// type `b`.
    pub fn poly(b: &Tid, vars: usize, degree: usize) -> Self {
        CTyp::Poly(b.clone(), PolyTyp::General { vars, degree })
    }

    /// Splits a vector type into its element type and length.
    ///
    /// # Panics
    /// Panics if `self` is not a [`CTyp::Vec`]; callers must have established the shape
    /// already.
    pub fn into_vec(self) -> (CTyp, usize) {
        match self {
            CTyp::Vec(elem, n) => (*elem, n),
            _ => unreachable!("into_vec on a non-vector type"),
        }
    }

    /// Resolves this type to the scalar-kinded [`Tid`] it can be treated as, if any.
    ///
    /// A [`CTyp::Base`] resolves to itself when its kind in `ctx` is scalar-shaped. An integer
    /// [`CTyp::Fin`] or [`CTyp::FieldLiteral`] has no base tag of its own, so it resolves to
    /// the unique `Field` in `ctx`, or, when no field is present, to the unique `Scalar` kind.
    /// Ambiguity (several candidates) and any other type shape yield `None`.
    pub fn to_scalar(&self, ctx: &Ctx<Tid, CKind>) -> Option<Tid> {
        match self {
            CTyp::Base(b) => ctx.get(b).is_some_and(CKind::is_scalar).then(|| b.clone()),
            CTyp::Fin(_) | CTyp::FieldLiteral => {
                let unique = |pred: fn(&CKind) -> bool| {
                    let found: Vec<Tid> = ctx
                        .iter()
                        .filter(|(_, k)| pred(k))
                        .map(|(b, _)| b.clone())
                        .collect();
                    (found.len() == 1).then(|| found[0].clone())
                };
                let fields_present = ctx.iter().any(|(_, k)| matches!(k, CKind::Field));
                if fields_present {
                    unique(|k| matches!(k, CKind::Field))
                } else {
                    unique(|k| matches!(k, CKind::Scalar(_)))
                }
            }
            _ => None,
        }
    }

    /// Whether a value of this type holds a polynomial whose encoding satisfies `f`, directly
    /// or in a vector or record.
    pub fn any_poly(&self, f: &impl Fn(&PolyTyp<usize>) -> bool) -> bool {
        match self {
            CTyp::Poly(_, shape) => f(shape),
            CTyp::Vec(elem, _) => elem.any_poly(f),
            CTyp::Record(fields) => fields.iter().any(|(_, t)| t.any_poly(f)),
            CTyp::Base(_) | CTyp::Fin(_) | CTyp::Unit | CTyp::Bool | CTyp::FieldLiteral => false,
        }
    }

    /// Checks every integer range in this type.
    ///
    /// # Errors
    /// The first malformed range.
    pub fn check_ranges(&self) -> Result<(), RangeError> {
        match self {
            CTyp::Fin(r) => r.check(),
            CTyp::Vec(elem, _) => elem.check_ranges(),
            CTyp::Record(fields) => fields.iter().try_for_each(|(_, t)| t.check_ranges()),
            CTyp::Poly(..) | CTyp::Base(_) | CTyp::Unit | CTyp::Bool | CTyp::FieldLiteral => Ok(()),
        }
    }
}

impl TidSubst for CTyp {
    fn map_tids(&mut self, f: &dyn Fn(&Tid) -> Option<Tid>) {
        match self {
            CTyp::Poly(b, _) | CTyp::Base(b) => {
                if let Some(t) = f(b) {
                    *b = t;
                }
            }
            CTyp::Vec(elem, _) => elem.map_tids(f),
            CTyp::Record(fields) => fields.modify(|_, t| t.map_tids(f)),
            CTyp::Fin(_) | CTyp::Unit | CTyp::Bool | CTyp::FieldLiteral => {}
        }
    }
}

/// Zippel type syntax, e.g. `Uni<F, 3>`, `Mle<F, 2>`, `Poly<F, 2, 3>`, `[F; 4]`, `{a: F, b: G}`.
impl fmt::Display for CTyp {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            CTyp::Poly(b, PolyTyp::Uni { degree }) => write!(f, "Uni<{b}, {degree}>"),
            CTyp::Poly(b, PolyTyp::Mle { vars }) => write!(f, "Mle<{b}, {vars}>"),
            CTyp::Poly(b, PolyTyp::General { vars, degree }) => {
                write!(f, "Poly<{b}, {vars}, {degree}>")
            }
            CTyp::Base(base) => write!(f, "{base}"),
            CTyp::Vec(t, n) => write!(f, "[{t}; {n}]"),
            CTyp::Fin(r) => write!(f, "Fin<{r}>"),
            CTyp::Unit => f.write_str("Unit"),
            CTyp::Bool => f.write_str("Bool"),
            CTyp::FieldLiteral => f.write_str("field literal"),
            CTyp::Record(fields) => {
                f.write_str("{")?;
                for (i, (name, typ)) in fields.iter().enumerate() {
                    if i > 0 {
                        f.write_str(", ")?;
                    }
                    write!(f, "{name}: {typ}")?;
                }
                f.write_str("}")
            }
        }
    }
}

/// The types of several expressions (a call's arguments), each with the span of its
/// expression.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct CTyps(pub Vec<Spanned<CTyp>>);

impl CTyps {
    /// Number of types in the sequence.
    pub fn len(&self) -> usize {
        self.0.len()
    }
    /// Iterates over the spanned types in order.
    pub fn iter(&self) -> std::slice::Iter<'_, Spanned<CTyp>> {
        self.0.iter()
    }
    /// Whether the sequence is empty.
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
}

impl IntoIterator for CTyps {
    type Item = Spanned<CTyp>;
    type IntoIter = std::vec::IntoIter<Spanned<CTyp>>;

    fn into_iter(self) -> Self::IntoIter {
        self.0.into_iter()
    }
}

impl FromIterator<Spanned<CTyp>> for CTyps {
    fn from_iter<I: IntoIterator<Item = Spanned<CTyp>>>(iter: I) -> Self {
        CTyps(iter.into_iter().collect())
    }
}

impl TidSubst for CTyps {
    fn map_tids(&mut self, f: &dyn Fn(&Tid) -> Option<Tid>) {
        self.0.iter_mut().for_each(|t| t.node.map_tids(f));
    }
}

impl fmt::Display for CTyps {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        crate::display::sep(f, &self.0, ", ")
    }
}
