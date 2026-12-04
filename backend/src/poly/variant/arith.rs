//! Arithmetic on [`PolyVariant`], by what each operand is: univariate, multilinear (either
//! table encoding, see `mle`) or sparse multivariate. A univariate result is dense.

use crate::Field;
use lang::ast::BinOp;
use rayon::prelude::*;

use super::{DenseUni, Kind, PolyError, PolyShape, PolyVariant, SparseUni, mle, mle::Table};

impl<F: Field> PolyVariant<F> {
    /// The sum of two polynomials of one kind: univariate (dense), MLE (encoded by density, see
    /// `mle::sum`) or sparse multivariate.
    ///
    /// # Errors
    /// Returns [`PolyError::Unsupported`] for operands of different kinds.
    ///
    /// # Panics
    /// Panics if two MLEs or two multivariate polynomials have different numbers of variables.
    pub fn poly_add(&self, other: &Self) -> Result<Self, PolyError> {
        Ok(match (self.kind(), other.kind()) {
            (Kind::Uni(a), Kind::Uni(b)) => PolyVariant::DenseUni(a.dense().add(&b.dense())),
            (Kind::Mle(n, a), Kind::Mle(m, b)) => {
                assert_eq!(n, m, "adding MLEs in different numbers of variables");
                mle::sum(n, F::zero(), &[(F::one(), a), (F::one(), b)])
            }
            (Kind::Multivariate(a), Kind::Multivariate(b)) => {
                PolyVariant::SparseMultivariate(a.add(b))
            }
            _ => {
                return Err(self.unsupported(BinOp::Add, other));
            }
        })
    }

    /// The same polynomial with `f` applied to every stored coefficient or
    /// evaluation, in the same encoding. `f` must map zero to zero, so
    /// unstored (zero) entries stay correct.
    fn map_values(&self, f: impl Fn(F) -> F + Sync + Send) -> Self {
        match self {
            PolyVariant::DenseUni(p) => {
                PolyVariant::from_coeffs(p.coeffs().par_iter().map(|&c| f(c)).collect())
            }
            PolyVariant::SparseUni(p) => PolyVariant::SparseUni(SparseUni::new(
                p.terms().iter().map(|&(d, c)| (d, f(c))).collect(),
            )),
            PolyVariant::DenseMle(mle) => PolyVariant::dense_mle(
                mle.num_vars(),
                mle.evals().par_iter().map(|&e| f(e)).collect(),
            ),
            PolyVariant::SparseMultivariate(p) => PolyVariant::SparseMultivariate(p.map_coeffs(f)),
            PolyVariant::SparseMle(mle) => PolyVariant::sparse_mle(
                mle.num_vars(),
                mle.entries().iter().map(|&(i, v)| (i, f(v))).collect(),
            ),
        }
    }

    /// The product of two univariate polynomials (by FFT when both are long, see
    /// [`DenseUni::mul`]).
    ///
    /// # Errors
    /// Returns [`PolyError::Unsupported`] unless both operands are univariate (a product with
    /// a multilinear factor is no longer multilinear, so a `VirtualPolynomial` keeps it as a
    /// product; multivariate ones do not multiply).
    pub fn poly_mul(&self, other: &Self) -> Result<Self, PolyError> {
        match (self.kind(), other.kind()) {
            (Kind::Uni(a), Kind::Uni(b)) => Ok(PolyVariant::DenseUni(a.dense().mul(&b.dense()))),
            _ => Err(self.unsupported(BinOp::Mul, other)),
        }
    }

    /// Multiply polynomial by scalar
    pub fn poly_mul_scalar(&self, scalar: F) -> Self {
        self.map_values(|v| v * scalar)
    }

    /// The quotient of two univariate polynomials, the remainder dropped.
    ///
    /// # Errors
    /// Returns [`PolyError::DivisionByZero`] if the divisor is the zero
    /// polynomial, and [`PolyError::Unsupported`] unless both operands are univariate.
    pub fn poly_div(&self, other: &Self) -> Result<Self, PolyError> {
        let (quotient, _) = self.uni_div_rem(other, BinOp::Div)?;
        Ok(PolyVariant::DenseUni(quotient))
    }

    /// The remainder of two univariate polynomials.
    ///
    /// # Errors
    /// As [`Self::poly_div`].
    pub fn poly_rem(&self, other: &Self) -> Result<Self, PolyError> {
        let (_, remainder) = self.uni_div_rem(other, BinOp::Rem)?;
        Ok(PolyVariant::DenseUni(remainder))
    }

    /// The quotient and remainder of two univariate polynomials, for `op` (`/` or `%`).
    fn uni_div_rem(
        &self,
        other: &Self,
        op: BinOp,
    ) -> Result<(DenseUni<F>, DenseUni<F>), PolyError> {
        match (self.kind(), other.kind()) {
            (Kind::Uni(a), Kind::Uni(b)) => a
                .dense()
                .div_rem(&b.dense())
                .ok_or(PolyError::DivisionByZero),
            _ => Err(self.unsupported(op, other)),
        }
    }

    /// The error for `self op other` when `op` is not defined on the two.
    fn unsupported(&self, op: BinOp, other: &Self) -> PolyError {
        PolyError::Unsupported {
            op,
            left: PolyShape::of(self),
            right: PolyShape::of(other),
        }
    }
}

/// The MLE `table` over `num_vars` (0 or 1) variables as a univariate polynomial: the
/// constant, or the line `f(0) + (f(1) - f(0))·x` through its two values.
pub(super) fn line<F: Field>(num_vars: usize, table: Table<'_, F>) -> DenseUni<F> {
    debug_assert!(num_vars <= 1, "a line has at most one variable");
    let mut at = [F::zero(); 2];
    match table {
        Table::Dense(values) => at[..values.len()].copy_from_slice(values),
        Table::Sparse(entries) => entries.iter().for_each(|&(i, v)| at[i] += v),
    }
    let [f0, f1] = at;
    if num_vars == 0 {
        DenseUni::new(vec![f0])
    } else {
        DenseUni::new(vec![f0, f1 - f0])
    }
}
