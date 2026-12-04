//! Sparse multivariate polynomials: a sum of monomials ([`Term`]s) with coefficients. Every
//! constructor canonicalizes, so terms are sorted, merged and non-zero, and structural
//! equality is equality of polynomials. Also: such a polynomial with some of its variables
//! fixed.

use crate::Field;
use crate::poly::canonical;
use std::ops::Range;

use super::fixed_index_for_var;

/// A monomial, as `(variable, power)` pairs sorted by variable, each variable once and with a
/// non-zero power; the constant monomial has none.
#[derive(Debug, Clone, Default, Hash, PartialEq, Eq, PartialOrd, Ord)]
pub struct Term(Vec<(usize, usize)>);

impl Term {
    /// The monomial with these powers, in any order; powers of one variable add up.
    pub fn new(powers: Vec<(usize, usize)>) -> Self {
        Self(canonical(
            powers,
            |(var, _)| var,
            |(_, sum), (_, power)| *sum += power,
            |&(_, power)| power != 0,
        ))
    }

    /// The `(variable, power)` pairs, by variable.
    pub fn powers(&self) -> &[(usize, usize)] {
        &self.0
    }

    /// The total degree.
    pub fn degree(&self) -> usize {
        self.0.iter().map(|&(_, power)| power).sum()
    }

    fn evaluate<F: Field>(&self, point: &[F]) -> F {
        self.0
            .iter()
            .map(|&(var, power)| point[var].pow(power as u64))
            .product()
    }
}

/// A sparse multivariate polynomial over `num_vars` variables: `(coefficient, term)` pairs
/// sorted by term, each term once and with a non-zero coefficient.
#[derive(Debug, Clone, Default, Hash, PartialEq, Eq)]
pub struct Multivariate<F> {
    num_vars: usize,
    terms: Vec<(F, Term)>,
}

impl<F: Field> Multivariate<F> {
    /// The polynomial over `num_vars` variables with these terms, in any order; coefficients
    /// of one term add up.
    ///
    /// # Panics
    /// Panics if a term has a variable outside `0..num_vars`.
    pub fn new(num_vars: usize, terms: Vec<(F, Term)>) -> Self {
        assert!(
            terms
                .iter()
                .all(|(_, t)| t.0.last().is_none_or(|&(var, _)| var < num_vars)),
            "a term's variable is outside 0..{num_vars}"
        );
        Self {
            num_vars,
            terms: canonical(
                terms,
                |(_, t)| t,
                |(sum, _), (c, _)| *sum += c,
                |(c, _)| !c.is_zero(),
            ),
        }
    }

    /// The number of variables.
    pub fn num_vars(&self) -> usize {
        self.num_vars
    }

    /// The `(coefficient, term)` pairs, by term.
    pub fn terms(&self) -> &[(F, Term)] {
        &self.terms
    }

    /// Whether this is the zero polynomial.
    pub fn is_zero(&self) -> bool {
        self.terms.is_empty()
    }

    /// The total degree; 0 for the zero polynomial.
    pub fn degree(&self) -> usize {
        self.terms
            .iter()
            .map(|(_, t)| t.degree())
            .max()
            .unwrap_or(0)
    }

    /// The value at `point`, one coordinate per variable.
    pub fn evaluate(&self, point: &[F]) -> F {
        self.terms.iter().map(|(c, t)| *c * t.evaluate(point)).sum()
    }

    /// The product, every pair of terms multiplied out.
    ///
    /// # Panics
    /// Panics if the two have different numbers of variables.
    pub fn mul(&self, other: &Self) -> Self {
        assert_eq!(
            self.num_vars, other.num_vars,
            "multiplying polynomials in different variables"
        );
        let terms = self
            .terms
            .iter()
            .flat_map(|(a, s)| {
                other.terms.iter().map(move |(b, t)| {
                    (*a * b, Term::new(s.0.iter().chain(&t.0).copied().collect()))
                })
            })
            .collect();
        Self::new(self.num_vars, terms)
    }

    /// The sum.
    ///
    /// # Panics
    /// Panics if the two have different numbers of variables.
    pub fn add(&self, other: &Self) -> Self {
        assert_eq!(
            self.num_vars, other.num_vars,
            "adding polynomials in different variables"
        );
        Self::new(
            self.num_vars,
            self.terms.iter().chain(&other.terms).cloned().collect(),
        )
    }

    /// The same polynomial with `f` applied to every coefficient; `f` must map zero to zero.
    pub(super) fn map_coeffs(&self, f: impl Fn(F) -> F) -> Self {
        Self::new(
            self.num_vars,
            self.terms.iter().map(|(c, t)| (f(*c), t.clone())).collect(),
        )
    }
}

/// `p` with every variable outside `free` fixed to the next value of `fixed` (see
/// [`fixed_index_for_var`]), the free ones renumbered from 0 in order: a fixed variable's
/// power goes into its term's coefficient.
pub(super) fn restrict<F: Field>(
    p: &Multivariate<F>,
    free: &Range<usize>,
    fixed: &[F],
) -> Multivariate<F> {
    let terms = p
        .terms
        .iter()
        .map(|(coefficient, term)| {
            let mut coefficient = *coefficient;
            let mut rest = Vec::with_capacity(term.0.len());
            for &(var, power) in &term.0 {
                match fixed_index_for_var(free, var) {
                    Some(i) => coefficient *= fixed[i].pow(power as u64),
                    None => rest.push((var - free.start, power)),
                }
            }
            (coefficient, Term::new(rest))
        })
        .collect();
    Multivariate::new(free.len(), terms)
}
