use crate::ast::phase::{Concrete, Parsed, Phase};
use crate::ast::range::RangeError;
use crate::ast::size::EvalError;
use crate::ast::spanned::Spanned;
use crate::id::{Tid, TidSubst};
use crate::typ::kind::CKind;
use share::Ctx;
use std::fmt;

/// A type variable with an associated kind, in the representation of phase `N`.
/// The `id` carries its own source span so error reports can point at the
/// typevar name without needing a separate span parameter.
#[derive(PartialEq, Eq, PartialOrd, Ord, Debug, Clone)]
pub struct TypeVar<P: Phase> {
    /// The type variable's name, together with the source span it was declared at.
    pub id: Spanned<Tid>,
    /// The kind constraining what this variable may be instantiated with.
    pub kind: P::Kind,
}

/// A type variable as written.
pub type UTypeVar = TypeVar<Parsed>;
/// A type variable after concretization.
pub type CTypeVar = TypeVar<Concrete>;

/// A collection of type variables, in the representation of phase `N`.
#[derive(PartialEq, Eq, PartialOrd, Ord, Debug, Clone)]
pub struct TypeVars<P: Phase>(pub Vec<Spanned<TypeVar<P>>>);

/// Type variables as written.
pub type UTypeVars = TypeVars<Parsed>;
/// Type variables after concretization.
pub type CTypeVars = TypeVars<Concrete>;

impl<P: Phase> TypeVars<P> {
    /// Drops the type variable named `id`, if present.
    ///
    /// Used when a size or base type variable becomes bound and must no longer be
    /// quantified over.
    pub fn remove(&mut self, id: &Tid) {
        self.0.retain(|tvar| &tvar.node.id.node != id);
    }

    /// Iterates over the type variables, discarding their spans.
    pub fn iter(&self) -> impl Iterator<Item = &TypeVar<P>> {
        self.0.iter().map(|s| &s.node)
    }

    /// Collects the names of the type variables, in declaration order.
    pub fn ids(&self) -> Vec<Tid> {
        self.0
            .iter()
            .map(|tvar| tvar.node.id.node.clone())
            .collect()
    }

    /// Returns `true` if a type variable named `id` is declared here.
    pub fn contains(&self, id: &Tid) -> bool {
        self.0.iter().any(|tvar| &tvar.node.id.node == id)
    }
    /// Builds the kind context `kctx` for these type variables.
    ///
    /// This is how a declaration's quantifier list becomes the kind context threaded
    /// through inference and through `ATyp::from_ctyp`.
    pub fn to_ctx(&self) -> Ctx<Tid, P::Kind> {
        self.0
            .iter()
            .map(|tvar| (tvar.node.id.node.clone(), tvar.node.kind.clone()))
            .collect()
    }
}

impl<P: Phase> IntoIterator for TypeVars<P> {
    type Item = Spanned<TypeVar<P>>;
    type IntoIter = std::vec::IntoIter<Spanned<TypeVar<P>>>;

    fn into_iter(self) -> Self::IntoIter {
        self.0.into_iter()
    }
}

impl<P: Phase> FromIterator<Spanned<TypeVar<P>>> for TypeVars<P> {
    fn from_iter<I: IntoIterator<Item = Spanned<TypeVar<P>>>>(iter: I) -> Self {
        TypeVars(iter.into_iter().collect())
    }
}

impl<P: Phase, const L: usize> From<[Spanned<TypeVar<P>>; L]> for TypeVars<P> {
    fn from(arr: [Spanned<TypeVar<P>>; L]) -> Self {
        TypeVars(arr.into_iter().collect())
    }
}

impl UTypeVars {
    /// Every type variable with its kind concretized at `sizes`.
    ///
    /// # Errors
    /// A size in a kind does not evaluate under `sizes`.
    pub fn concretize(&self, sizes: &Ctx<Tid, usize>) -> Result<CTypeVars, EvalError> {
        self.0
            .iter()
            .map(|tv| {
                let kind = tv.node.kind.concretize(sizes)?;
                Ok(Spanned::new(
                    TypeVar {
                        id: tv.node.id.clone(),
                        kind,
                    },
                    tv.span.clone(),
                ))
            })
            .collect()
    }
}

impl CTypeVars {
    /// Checks every range in the kinds.
    ///
    /// # Errors
    /// The first malformed range.
    pub fn check_ranges(&self) -> Result<(), RangeError> {
        self.iter().try_for_each(|tv| CKind::check_ranges(&tv.kind))
    }
}

impl<P: Phase> TidSubst for TypeVar<P> {
    fn map_tids(&mut self, f: &dyn Fn(&Tid) -> Option<Tid>) {
        if let Some(t) = f(&self.id.node) {
            self.id.node = t;
        }
    }
}

impl<P: Phase> TidSubst for TypeVars<P> {
    fn map_tids(&mut self, f: &dyn Fn(&Tid) -> Option<Tid>) {
        self.0.iter_mut().for_each(|tvar| tvar.node.map_tids(f));
    }
}

/// `id: kind`
impl<P: Phase> fmt::Display for TypeVar<P> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {}", self.id.node, self.kind)
    }
}

impl<P: Phase> fmt::Display for TypeVars<P> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        crate::display::sep(f, &self.0, ", ")
    }
}
