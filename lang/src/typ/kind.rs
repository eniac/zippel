use crate::id::Tid;
use share::Set;
use share::traversal::ToTraversal1;
use std::fmt;

use crate::ast::Size;
use crate::ast::range::{CRange, Range};
use crate::ast::spanned::Spanned;

/// The kinds of type variables, parameterized by size type N
#[derive(PartialEq, Eq, PartialOrd, Ord, Debug, Clone)]
pub enum Kind<N> {
    /// Unconstrained finite field type variable
    Field,
    /// Unconstrained group type variable
    Group,
    /// Scalar of groups
    Scalar(Set<Spanned<Tid>>),
    /// Pairing-friendly groups
    Pairing(Spanned<Tid>, Spanned<Tid>),
    /// Range of numbers
    Range(Range<N>),
    /// Externally-provided size parameter (value provided during concretize)
    SizeVar,
}

/// Symbolically-sized kind (used during parsing)
pub type UKind = Kind<Size>;

/// The kind of a type variable after concretization: group references are names and a
/// range is a [`CRange`]; computed, so it carries no source positions.
#[derive(PartialEq, Eq, PartialOrd, Ord, Debug, Clone)]
pub enum CKind {
    /// Unconstrained finite field type variable
    Field,
    /// Unconstrained group type variable
    Group,
    /// Scalar field of the named groups
    Scalar(Set<Tid>),
    /// Pairing-friendly groups
    Pairing(Tid, Tid),
    /// Range of numbers
    Range(CRange),
    /// Externally-provided size parameter (value provided during concretize)
    SizeVar,
}

impl CKind {
    /// Returns `true` if a type variable of this kind resolves to a scalar-field element.
    ///
    /// Both an unconstrained `Field` and the scalar field `Scalar(groups)` of a set of groups
    /// collapse to `ABase::Scalar` during `ATyp::from_ctyp`.
    pub fn is_scalar(&self) -> bool {
        matches!(self, CKind::Field | CKind::Scalar(_))
    }
    /// Returns `true` if this kind is a pairing over exactly the two given type identifiers,
    /// in either order.
    ///
    /// Pairings are unordered here: the source group roles are distinguished later, when
    /// `ATyp::from_ctyp` searches the `kctx` to route one `Tid` to `G1` and the other to `G2`.
    pub fn is_pairing(&self, a: &Tid, b: &Tid) -> bool {
        match self {
            CKind::Pairing(x, y) => (x == a && y == b) || (y == a && x == b),
            _ => false,
        }
    }

    /// If this kind is a pairing that mentions `a`, returns its two source-group identifiers
    /// in declaration order; otherwise returns `None`.
    ///
    /// Used to recover a group's pairing partner from the kind context.
    pub fn get_pairing_of(&self, a: &Tid) -> Option<(Tid, Tid)> {
        match self {
            CKind::Pairing(x, y) if x == a || y == a => Some((x.clone(), y.clone())),
            _ => None,
        }
    }

    /// Checks the range of a range kind.
    ///
    /// # Errors
    /// The range is malformed.
    pub fn check_ranges(&self) -> Result<(), crate::ast::RangeError> {
        match self {
            CKind::Range(r) => r.check(),
            _ => Ok(()),
        }
    }
}

impl fmt::Display for CKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            CKind::Field => f.write_str("Field"),
            CKind::Group => f.write_str("Group"),
            CKind::Scalar(groups) => {
                f.write_str("Scalar<")?;
                crate::display::sep(f, groups.iter(), ", ")?;
                f.write_str(">")
            }
            CKind::Pairing(g1, g2) => write!(f, "Pairing<{g1}, {g2}>"),
            CKind::Range(r) => write!(f, "{r}"),
            CKind::SizeVar => f.write_str("Size"),
        }
    }
}

impl<N> Kind<N> {
    /// Returns `true` if a type variable of this written kind is an elliptic-curve group,
    /// whether an unconstrained `Group` or one half of a `Pairing` (the declaration checks ask
    /// this of the kinds that group references name).
    pub fn is_group(&self) -> bool {
        matches!(self, Kind::Group | Kind::Pairing(_, _))
    }
}

impl UKind {
    /// This kind with every size evaluated at `sizes`.
    ///
    /// # Errors
    /// A size does not evaluate under `sizes`.
    pub fn concretize(
        &self,
        sizes: &share::Ctx<Tid, usize>,
    ) -> Result<CKind, crate::ast::EvalError> {
        Ok(match self {
            Kind::Field => CKind::Field,
            Kind::Group => CKind::Group,
            Kind::Scalar(groups) => CKind::Scalar(groups.iter().map(|g| g.node.clone()).collect()),
            Kind::Pairing(a, b) => CKind::Pairing(a.node.clone(), b.node.clone()),
            Kind::Range(r) => CKind::Range(r.concretize(sizes)?),
            Kind::SizeVar => CKind::SizeVar,
        })
    }
}

impl UKind {
    /// Calls `f` on every size written in this kind.
    pub fn for_each_size(&self, f: &mut dyn FnMut(&Size)) {
        let _ = self.clone().traverse1(&mut |size| {
            f(&size);
            Ok::<_, std::convert::Infallible>(size)
        });
    }
}

/// Traversal over the size parameter N
impl<N: Clone> ToTraversal1<N> for Kind<N> {
    type Output<Z> = Kind<Z>;
    fn traverse1<Z: Clone, E>(self, f: &mut dyn FnMut(N) -> Result<Z, E>) -> Result<Kind<Z>, E> {
        match self {
            Kind::Field => Ok(Kind::Field),
            Kind::Group => Ok(Kind::Group),
            Kind::Scalar(s) => Ok(Kind::Scalar(s)),
            Kind::Pairing(a, b) => Ok(Kind::Pairing(a, b)),
            Kind::Range(r) => Ok(Kind::Range(r.traverse1(f)?)),
            Kind::SizeVar => Ok(Kind::SizeVar),
        }
    }
}

impl<N: fmt::Display> fmt::Display for Kind<N> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Kind::Field => f.write_str("Field"),
            Kind::Group => f.write_str("Group"),
            Kind::Scalar(groups) => {
                f.write_str("Scalar<")?;
                crate::display::sep(f, groups.iter().map(|t| &t.node), ", ")?;
                f.write_str(">")
            }
            Kind::Pairing(g1, g2) => write!(f, "Pairing<{}, {}>", g1.node, g2.node),
            Kind::Range(r) => write!(f, "{r}"),
            Kind::SizeVar => f.write_str("Size"),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn scalar2(a: &str, b: &str) -> CKind {
        CKind::Scalar(Set::from([Tid::new(a), Tid::new(b)]))
    }
    fn pairing(a: &str, b: &str) -> CKind {
        CKind::Pairing(Tid::new(a), Tid::new(b))
    }
    fn range(start: usize, step: usize, end: usize) -> CKind {
        CKind::Range(CRange::from_raw(start, step, end))
    }

    #[test]
    fn group_and_pairing_kinds_are_groups() {
        use crate::testing::dummy;
        let pairing = UKind::Pairing(dummy(Tid::new("G1")), dummy(Tid::new("G2")));
        assert!(UKind::Group.is_group());
        assert!(pairing.is_group());
        assert!(!UKind::Field.is_group());
        assert!(!UKind::Scalar(Set::from([dummy(Tid::new("G"))])).is_group());
        assert!(!UKind::SizeVar.is_group());
    }

    #[test]
    fn test_kind_relations() {
        let f = CKind::Field;
        let g = CKind::Group;
        let s = scalar2("A", "B");
        let p = pairing("G1", "G2");
        let sv = CKind::SizeVar;
        let r = range(1, 1, 5);

        assert!(f.is_scalar());

        assert!(!g.is_scalar());

        assert!(s.is_scalar());

        assert!(!p.is_scalar());

        assert!(!sv.is_scalar());

        assert!(!r.is_scalar());

        // pairing relations
        let t_g1 = Tid::new("G1");
        let t_g2 = Tid::new("G2");
        let t_g3 = Tid::new("G3");
        assert!(p.is_pairing(&t_g1, &t_g2));
        assert!(p.is_pairing(&t_g2, &t_g1));
        assert!(!p.is_pairing(&t_g1, &t_g3));
        assert!(!g.is_pairing(&t_g1, &t_g2));

        assert_eq!(p.get_pairing_of(&t_g1), Some((t_g1.clone(), t_g2.clone())));
        assert_eq!(p.get_pairing_of(&t_g2), Some((t_g1.clone(), t_g2.clone())));
        assert_eq!(p.get_pairing_of(&t_g3), None);
        assert_eq!(g.get_pairing_of(&t_g1), None);
    }
}
