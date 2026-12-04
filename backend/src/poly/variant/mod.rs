//! Polynomials as runtime values: univariate (dense or sparse coefficients), multilinear
//! (dense or sparse evaluation tables) and general sparse multivariate.
//!
//! - `uni`: the univariate encodings and their algorithms.
//! - `mle`: the dense MLE encoding, and the evaluation-table algorithms behind both MLE
//!   encodings.
//! - `multivariate`: the sparse multivariate encoding, and fixing its variables.
//! - `arith`: arithmetic, dispatched on what a polynomial is (univariate, multilinear,
//!   multivariate) rather than on how it is stored.

mod arith;
mod error;
mod mle;
mod multivariate;
mod uni;

use crate::Field;
use std::borrow::Cow;
use std::fmt;
use std::ops::Range;

pub use error::{PolyError, PolyKind, PolyShape};
pub use mle::{DenseMle, SparseMle};
pub(crate) use mle::{Table, dense_sum, sum as mle_sum, sum_outside as mle_sum_outside, table_len};
pub use multivariate::{Multivariate, Term};
pub(crate) use uni::add_scaled;
pub use uni::{DenseUni, SparseUni};

/// Polynomial types supported by the backend. `Eq` is structural (the same encoding with the
/// same contents); the language's `==` compares polynomials instead
/// ([`VirtualPolynomial::same_polynomial`](crate::VirtualPolynomial::same_polynomial)).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PolyVariant<F: Field> {
    /// Dense univariate polynomial
    DenseUni(DenseUni<F>),
    /// Sparse univariate polynomial
    SparseUni(SparseUni<F>),
    /// Dense multilinear extension
    DenseMle(DenseMle<F>),
    /// Sparse multivariate polynomial
    SparseMultivariate(Multivariate<F>),
    /// Sparse multilinear extension. A sum of MLEs, and a restriction of a sparse one, is
    /// encoded by its density (see `mle::from_entries`); a restriction of a dense one stays
    /// dense.
    SparseMle(SparseMle<F>),
}

/// Checks a restriction's shape: `free` lies inside `0..num_vars` (it may be empty), and
/// `fixed_len` values fix every other variable.
pub(crate) fn check_free_range(
    num_vars: usize,
    free: &Range<usize>,
    fixed_len: usize,
) -> Result<(), PolyError> {
    if free.start > free.end || free.end > num_vars || fixed_len != num_vars - free.len() {
        return Err(PolyError::DimensionMismatch {
            expected: num_vars.saturating_sub(free.len()),
            actual: fixed_len,
        });
    }
    Ok(())
}

/// The position of variable `var` among the fixed values of a restriction, which list the
/// variables before `free` and then those after it; `None` for a free variable.
fn fixed_index_for_var(free: &Range<usize>, var: usize) -> Option<usize> {
    if var < free.start {
        Some(var)
    } else if var >= free.end {
        Some(free.start + (var - free.end))
    } else {
        None
    }
}

impl<F: Field> PolyVariant<F> {
    /// Create a polynomial from coefficients (univariate)
    pub fn from_coeffs(coeffs: Vec<F>) -> Self {
        PolyVariant::DenseUni(DenseUni::new(coeffs))
    }

    /// The multilinear extension of `f: {0,1}^num_vars → F` given as its full
    /// evaluation table: `evals[i]` is `f` at the point whose coordinate `k` is
    /// bit `k` of `i` (LSB-first).
    ///
    /// # Panics
    /// If `evals.len()` is not `2^num_vars` (asserted by [`DenseMle::new`]).
    pub fn dense_mle(num_vars: usize, evals: Vec<F>) -> Self {
        PolyVariant::DenseMle(DenseMle::new(num_vars, evals))
    }

    /// The multilinear extension of `f: {0,1}^num_vars → F` given by its
    /// non-zero entries as `(index, value)` pairs, indexed as in
    /// [`Self::dense_mle`]; unlisted indices are zero and an index listed twice
    /// takes the sum.
    ///
    /// # Panics
    /// If an index is not below `2^num_vars`, as [`Self::dense_mle`] panics on a
    /// table of the wrong length.
    pub fn sparse_mle(num_vars: usize, entries: Vec<(usize, F)>) -> Self {
        PolyVariant::SparseMle(SparseMle::new(num_vars, entries))
    }

    /// The constant `c` in `num_vars` variables: a table of one value in none (as `mle([c])`
    /// is), a univariate polynomial in one, else a sparse multivariate polynomial of one
    /// constant term.
    pub fn constant(c: F, num_vars: usize) -> Self {
        match num_vars {
            0 => Self::dense_mle(0, vec![c]),
            1 => PolyVariant::DenseUni(DenseUni::new(vec![c])),
            _ => PolyVariant::SparseMultivariate(Multivariate::new(
                num_vars,
                vec![(c, Term::default())],
            )),
        }
    }

    /// What this polynomial is, its contents borrowed: operations defined per kind match on
    /// this rather than on the five stored encodings.
    pub(crate) fn kind(&self) -> Kind<'_, F> {
        match self {
            PolyVariant::DenseUni(p) => Kind::Uni(Coefficients::Dense(p)),
            PolyVariant::SparseUni(p) => Kind::Uni(Coefficients::Sparse(p)),
            PolyVariant::DenseMle(mle) => Kind::Mle(mle.num_vars(), Table::Dense(mle.evals())),
            PolyVariant::SparseMle(mle) => Kind::Mle(mle.num_vars(), Table::Sparse(mle.entries())),
            PolyVariant::SparseMultivariate(p) => Kind::Multivariate(p),
        }
    }

    /// A polynomial in at most one variable as univariate coefficients (an MLE in one
    /// variable is the line through its two values).
    ///
    /// # Panics
    /// Panics if it has more than one variable.
    pub fn to_univariate(&self) -> Cow<'_, DenseUni<F>> {
        assert!(self.num_vars() <= 1, "{self} has more than one variable");
        match self.kind() {
            Kind::Uni(coefficients) => coefficients.dense(),
            Kind::Mle(num_vars, table) => Cow::Owned(arith::line(num_vars, table)),
            Kind::Multivariate(p) => Cow::Owned(DenseUni::new(p.terms().iter().fold(
                Vec::new(),
                |mut coeffs, (c, term)| {
                    let power = term.powers().first().map_or(0, |&(_, power)| power);
                    if coeffs.len() <= power {
                        coeffs.resize(power + 1, F::zero());
                    }
                    coeffs[power] += *c;
                    coeffs
                },
            ))),
        }
    }

    /// Get the degree of the polynomial
    pub fn degree(&self) -> usize {
        match self {
            PolyVariant::DenseUni(p) => p.degree(),
            PolyVariant::SparseUni(p) => p.degree(),
            PolyVariant::DenseMle(_) | PolyVariant::SparseMle(_) => {
                usize::from(self.num_vars() > 0)
            }
            PolyVariant::SparseMultivariate(p) => p.degree(),
        }
    }

    /// An upper bound on the degree in each variable. An MLE has degree at
    /// most 1 in each variable.
    pub fn individual_degree_bound(&self) -> usize {
        match self {
            PolyVariant::DenseUni(p) => p.degree(),
            PolyVariant::SparseUni(p) => p.degree(),
            PolyVariant::DenseMle(_) | PolyVariant::SparseMle(_) => {
                usize::from(self.num_vars() > 0)
            }
            PolyVariant::SparseMultivariate(p) => p
                .terms()
                .iter()
                .flat_map(|(_, t)| t.powers().iter().map(|&(_, power)| power))
                .max()
                .unwrap_or(0),
        }
    }

    /// The number of variables: 1 for a univariate polynomial.
    pub fn num_vars(&self) -> usize {
        match self {
            PolyVariant::DenseUni(_) | PolyVariant::SparseUni(_) => 1,
            PolyVariant::DenseMle(mle) => mle.num_vars(),
            PolyVariant::SparseMle(mle) => mle.num_vars(),
            PolyVariant::SparseMultivariate(p) => p.num_vars(),
        }
    }

    /// Check if polynomial is zero
    pub fn is_zero(&self) -> bool {
        match self {
            PolyVariant::DenseUni(p) => p.is_zero(),
            PolyVariant::SparseUni(p) => p.is_zero(),
            PolyVariant::DenseMle(mle) => mle.evals().iter().all(|v| v.is_zero()),
            PolyVariant::SparseMultivariate(p) => p.is_zero(),
            PolyVariant::SparseMle(mle) => mle.entries().is_empty(),
        }
    }

    /// The constant this polynomial is, if it is one by its form: a polynomial in no
    /// variables, or a univariate or multivariate one of degree 0.
    pub fn to_scalar(&self) -> Option<F> {
        let num_vars = self.num_vars();
        (num_vars == 0 || self.degree() == 0).then(|| {
            self.evaluate(&vec![F::zero(); num_vars])
                .expect("a point in its variables")
        })
    }

    /// The same polynomial in the dense encoding of its kind; a sparse multivariate polynomial,
    /// which has none, as itself.
    #[cfg(test)]
    pub(crate) fn to_dense(&self) -> Self {
        match self {
            PolyVariant::SparseUni(p) => PolyVariant::DenseUni(p.to_dense()),
            PolyVariant::SparseMle(mle) => {
                Self::dense_mle(mle.num_vars(), mle::to_dense(mle.num_vars(), mle.entries()))
            }
            _ => self.clone(),
        }
    }

    /// Evaluate at a point with one coordinate per variable (one for the
    /// univariate encodings).
    ///
    /// # Errors
    /// Returns [`PolyError::DimensionMismatch`] if `point` does not have
    /// exactly [`Self::num_vars`] coordinates.
    pub fn evaluate(&self, point: &[F]) -> Result<F, PolyError> {
        let expected = self.num_vars();
        if point.len() != expected {
            return Err(PolyError::DimensionMismatch {
                expected,
                actual: point.len(),
            });
        }
        Ok(match self.kind() {
            Kind::Uni(Coefficients::Dense(p)) => p.evaluate(&point[0]),
            Kind::Uni(Coefficients::Sparse(p)) => p.evaluate(&point[0]),
            Kind::Mle(_, table) => mle::evaluate(table, point),
            Kind::Multivariate(p) => p.evaluate(point),
        })
    }

    /// The polynomial with every variable outside `free` fixed to the next value of `fixed`
    /// (the variables before `free`, then those after it), the free ones renumbered from 0
    /// in order. It keeps its kind: a univariate polynomial is itself, a multivariate one
    /// multivariate, and an MLE an MLE (a sparse table's result encoded by its density, a dense
    /// table's dense).
    /// Fixing every variable gives the value, as a constant in no variables.
    ///
    /// # Errors
    /// Returns [`PolyError::DimensionMismatch`] unless `free` lies inside the polynomial's
    /// variables and `fixed` has one value for each of the others.
    pub fn restrict(&self, free: Range<usize>, fixed: &[F]) -> Result<Self, PolyError> {
        let num_vars = self.num_vars();
        check_free_range(num_vars, &free, fixed.len())?;
        if free.is_empty() {
            return Ok(Self::constant(self.evaluate(fixed)?, 0));
        }
        Ok(match self.kind() {
            // One variable, and it is free.
            Kind::Uni(_) => self.clone(),
            Kind::Mle(_, table) => mle::restrict(num_vars, table, &free, fixed),
            Kind::Multivariate(p) => {
                PolyVariant::SparseMultivariate(multivariate::restrict(p, &free, fixed))
            }
        })
    }

    /// Appends the transcript encoding, which depends on the polynomial and not on how it is
    /// stored: the number of variables, then
    /// - in one variable, its coefficients (a one-variable MLE too);
    /// - in two or more variables, or none, a constant as one monomial; otherwise an MLE's
    ///   evaluation table, or a multivariate polynomial's monomials.
    ///
    /// Coefficients and evaluations are written by [`write_basis`]. A multilinear polynomial
    /// in two or more variables stored as monomials is written as monomials, so it matches
    /// its table only when both are constants.
    pub fn write_bytes(&self, out: &mut Vec<u8>) {
        let n = self.num_vars();
        match self.kind() {
            Kind::Uni(Coefficients::Dense(p)) => {
                write_basis(
                    out,
                    COEFFICIENTS,
                    n,
                    Table::Dense(p.coeffs()),
                    p.coeffs().len(),
                );
            }
            Kind::Uni(Coefficients::Sparse(p)) => {
                let len = p.terms().last().map_or(0, |(d, _)| d + 1);
                write_basis(out, COEFFICIENTS, n, Table::Sparse(p.terms()), len);
            }
            Kind::Mle(..) | Kind::Multivariate(_) if n == 1 => {
                let p = self.to_univariate();
                write_basis(
                    out,
                    COEFFICIENTS,
                    n,
                    Table::Dense(p.coeffs()),
                    p.coeffs().len(),
                );
            }
            Kind::Mle(n, table) => match table.constant(table_len(n)) {
                Some(c) => write_monomials(out, &Multivariate::new(n, vec![(c, Term::default())])),
                None => write_basis(out, EVALUATIONS, n, table, table_len(n)),
            },
            Kind::Multivariate(p) => write_monomials(out, p),
        }
    }
}

/// Transcript tags of the bases a polynomial is written in.
const COEFFICIENTS: u8 = 0;
const EVALUATIONS: u8 = 1;
const MONOMIALS: u8 = 2;

fn u64_le(out: &mut Vec<u8>, x: usize) {
    out.extend((x as u64).to_le_bytes());
}

/// Writes `tag`, `num_vars` and a basis' `len` values, stored as `table`: all of them when
/// that takes no more bytes than the non-zero ones with their 8-byte indices, else those
/// pairs. The choice depends only on the values, so a table writes the same bytes stored dense
/// or sparse.
fn write_basis<F: Field>(
    out: &mut Vec<u8>,
    tag: u8,
    num_vars: usize,
    table: Table<'_, F>,
    len: usize,
) {
    let mut zero = Vec::new();
    F::zero().write_bytes(&mut zero);
    let width = zero.len();
    let count = match table {
        Table::Dense(values) => values.iter().filter(|v| !v.is_zero()).count(),
        Table::Sparse(entries) => entries.len(),
    };
    out.push(tag);
    u64_le(out, num_vars);
    if len.saturating_mul(width) <= count.saturating_mul(width + 8) {
        out.push(0);
        u64_le(out, len);
        out.reserve(len * width);
        match table {
            Table::Dense(values) => values.iter().for_each(|v| v.write_bytes(out)),
            Table::Sparse(entries) => {
                let mut next = 0;
                for (i, v) in entries {
                    (next..*i).for_each(|_| out.extend(&zero));
                    v.write_bytes(out);
                    next = i + 1;
                }
                (next..len).for_each(|_| out.extend(&zero));
            }
        }
    } else {
        out.push(1);
        u64_le(out, count);
        out.reserve(count * (width + 8));
        let mut write = |i: usize, v: &F| {
            u64_le(out, i);
            v.write_bytes(out);
        };
        match table {
            Table::Dense(values) => values
                .iter()
                .enumerate()
                .filter(|(_, v)| !v.is_zero())
                .for_each(|(i, v)| write(i, v)),
            Table::Sparse(entries) => entries.iter().for_each(|(i, v)| write(*i, v)),
        }
    }
}

/// Writes a polynomial's monomials, by term.
fn write_monomials<F: Field>(out: &mut Vec<u8>, p: &Multivariate<F>) {
    out.push(MONOMIALS);
    u64_le(out, p.num_vars());
    u64_le(out, p.terms().len());
    for (c, term) in p.terms() {
        c.write_bytes(out);
        u64_le(out, term.powers().len());
        for &(var, power) in term.powers() {
            u64_le(out, var);
            u64_le(out, power);
        }
    }
}

impl PolyShape {
    /// The kind and number of variables of `p`, as an error reports it.
    pub(crate) fn of<F: Field>(p: &PolyVariant<F>) -> Self {
        let kind = match p.kind() {
            Kind::Uni(_) => PolyKind::Univariate,
            Kind::Mle(..) => PolyKind::Multilinear,
            Kind::Multivariate(_) => PolyKind::Multivariate,
        };
        PolyShape {
            kind,
            num_vars: p.num_vars(),
        }
    }
}

/// A [`PolyVariant`] by kind, its contents borrowed ([`PolyVariant::kind`]).
pub(crate) enum Kind<'a, F: Field> {
    /// Univariate coefficients.
    Uni(Coefficients<'a, F>),
    /// A multilinear extension's variable count and table.
    Mle(usize, Table<'a, F>),
    /// Multivariate monomials.
    Multivariate(&'a Multivariate<F>),
}

/// A univariate polynomial's coefficients, by encoding.
#[derive(Clone, Copy)]
pub(crate) enum Coefficients<'a, F: Field> {
    /// All of them.
    Dense(&'a DenseUni<F>),
    /// The non-zero terms.
    Sparse(&'a SparseUni<F>),
}

impl<'a, F: Field> Coefficients<'a, F> {
    /// The dense coefficients, borrowed when already dense.
    pub(crate) fn dense(self) -> Cow<'a, DenseUni<F>> {
        match self {
            Coefficients::Dense(p) => Cow::Borrowed(p),
            Coefficients::Sparse(p) => Cow::Owned(p.to_dense()),
        }
    }
}

impl<F: Field> fmt::Display for PolyVariant<F> {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            PolyVariant::DenseUni(p) => write!(f, "Uni({:?})", p.coeffs()),
            PolyVariant::SparseUni(p) => write!(f, "SparseUni({:?})", p.to_dense().coeffs()),
            PolyVariant::DenseMle(mle) => write!(f, "Mle({:?})", mle.evals()),
            PolyVariant::SparseMultivariate(p) => write!(
                f,
                "SparseMultivariate(nvars={}, nterms={})",
                p.num_vars(),
                p.terms().len()
            ),
            PolyVariant::SparseMle(mle) => write!(
                f,
                "SparseMle(nvars={}, nnz={})",
                mle.num_vars(),
                mle.entries().len()
            ),
        }
    }
}
