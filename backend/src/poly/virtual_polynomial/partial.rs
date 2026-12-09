//! Partial evaluation and partial sums of a [`VirtualPolynomial`]: fixing variables factor by
//! factor ([`VirtualPolynomial::restrict`]), and summing over every Boolean assignment to
//! the variables outside a range ([`VirtualPolynomial::sum_over_hypercube`]).

use crate::Field;
use crate::poly::variant::{
    DenseUni, Kind, Table, add_scaled, check_free_range, mle_sum_outside, table_len,
};
use crate::{PolyError, PolyVariant};
use rayon::prelude::*;
use std::collections::HashMap;
use std::ops::Range;

use super::{Shape, VirtualPolynomial};
use crate::poly::PARALLEL_GRAIN;

/// The points `0, 1, ..., degree` of the field.
fn naturals<F: Field>(degree: usize) -> Vec<F> {
    (0..=degree).map(|t| F::from(t as u64)).collect()
}

/// A multilinear factor's evaluation table as the one-variable sum reads it: at pairs of
/// indices that differ only in the kept variable's bit. A sparse table is looked up by
/// index.
enum PairedTable<'a, F> {
    Dense(&'a [F]),
    Sparse(HashMap<usize, F>),
}

impl<'a, F: Field> From<Table<'a, F>> for PairedTable<'a, F> {
    fn from(table: Table<'a, F>) -> Self {
        match table {
            Table::Dense(values) => PairedTable::Dense(values),
            Table::Sparse(entries) => PairedTable::Sparse(entries.iter().copied().collect()),
        }
    }
}

impl<F: Field> PairedTable<'_, F> {
    #[inline]
    fn pair(&self, (zero, one): (usize, usize)) -> (F, F) {
        match self {
            PairedTable::Dense(evals) => (evals[zero], evals[one]),
            PairedTable::Sparse(map) => {
                let at = |i| map.get(&i).copied().unwrap_or_else(F::zero);
                (at(zero), at(one))
            }
        }
    }
}

/// Adds, for each product (factor indices `products[j]`, sums at `offsets[j]..`), its value
/// at `t = 0..=k` (`k` factors) at tail pair `pair` into `acc`. Each factor is
/// `(1 - t)·f(0, b) + t·f(1, b)`, its values at successive `t` written to `vals` (stride
/// `points`) by repeated addition.
// Always inlined into the per-tail fold, the hot loop of a one-variable sum.
#[inline(always)]
fn add_products_at_tail<F: Field>(
    acc: &mut [F],
    vals: &mut [F],
    tables: &[PairedTable<F>],
    products: &[&[usize]],
    offsets: &[usize],
    points: usize,
    pair: (usize, usize),
) {
    for (table, vals) in tables.iter().zip(vals.chunks_exact_mut(points)) {
        let (v0, v1) = table.pair(pair);
        let step = v1 - v0;
        vals[0] = v0;
        for t in 1..points {
            vals[t] = vals[t - 1] + step;
        }
    }
    for (indices, &offset) in products.iter().zip(offsets) {
        for t in 0..=indices.len() {
            let value = match indices.split_first() {
                Some((&first, rest)) => rest
                    .iter()
                    .fold(vals[first * points + t], |v, &i| v * vals[i * points + t]),
                None => F::one(),
            };
            acc[offset + t] += value;
        }
    }
}

impl<F: Field> VirtualPolynomial<F> {
    /// The polynomial with every variable outside `free` fixed to the next value of `fixed`
    /// (the variables before `free`, then those after it), in the free variables, renumbered
    /// from 0. Restriction is a ring homomorphism, so each distinct factor is restricted once,
    /// in parallel, and the sum of products kept; each keeps its encoding (see
    /// [`PolyVariant::restrict`]). Fixing every variable gives the constant value.
    ///
    /// # Errors
    /// Returns [`PolyError::DimensionMismatch`] unless `free` lies inside the variables and
    /// `fixed` has one value for each of the others.
    pub(crate) fn restrict(&self, free: Range<usize>, fixed: &[F]) -> Result<Self, PolyError> {
        check_free_range(self.num_vars, &free, fixed.len())?;
        if free.is_empty() {
            return Ok(Self::constant(self.evaluate(fixed)?, 0));
        }
        if fixed.is_empty() {
            // Every variable stays free: the same polynomial, its factors shared.
            return Ok(self.clone());
        }
        let num_vars = free.len();
        self.map_factors(|poly| poly.restrict(free.clone(), fixed), num_vars)
    }

    /// This polynomial summed over every Boolean assignment to the variables outside `keep`,
    /// as a polynomial in the variables of `keep` (renumbered from 0): the sum, over those
    /// assignments `b`, of `self.restrict(keep, b)`. Keeping every variable gives the
    /// polynomial itself; keeping none, its sum over the hypercube as a constant in no
    /// variables.
    ///
    /// Encoding: a constant stays a constant; a sum of multilinear extensions
    /// (`Shape::MleSum`) is a multilinear extension, each table summed by its kept bits;
    /// with one variable kept, anything else is univariate coefficients (products of
    /// multilinear factors summed pair by pair of table entries, other polynomials evaluated
    /// at `t = 0..=degree` and interpolated); otherwise the sum of the restrictions.
    ///
    /// # Panics
    /// Panics unless `keep` lies inside the variables, or if `2^(num_vars - keep.len())`
    /// overflows.
    #[must_use]
    pub(crate) fn sum_over_hypercube(&self, keep: Range<usize>) -> Self {
        assert!(
            keep.start <= keep.end && keep.end <= self.num_vars,
            "keeping variables {keep:?} of {}",
            self.num_vars
        );
        let kept = keep.len();
        if kept == self.num_vars {
            return self.clone();
        }
        let tail_count = table_len(self.num_vars - kept);
        match self.shape() {
            // A constant has no encoding to keep, and conforms to every type: each of the
            // `tail_count` assignments adds it once.
            Shape::Constant(value) => Self::constant(value * F::from(tail_count as u64), kept),
            Shape::MleSum { constant, terms } => {
                Self::from_poly(mle_sum_outside(self.num_vars, constant, &terms, &keep))
            }
            Shape::MleProducts if kept == 1 => Self::from_poly(PolyVariant::DenseUni(
                DenseUni::new(self.line_sum_of_mle_products(keep.start)),
            )),
            Shape::Univariate | Shape::Mixed if kept == 1 => Self::from_poly(
                PolyVariant::DenseUni(DenseUni::new(self.line_sum_by_interpolation(keep.start))),
            ),
            Shape::Univariate | Shape::MleProducts | Shape::Mixed => {
                self.sum_of_restrictions(&keep, tail_count)
            }
        }
    }

    /// The sum of `self.restrict(keep, b)` over the `tail_count` Boolean assignments `b` to
    /// the variables outside `keep`.
    fn sum_of_restrictions(&self, keep: &Range<usize>, tail_count: usize) -> Self {
        let fixed_len = self.num_vars - keep.len();
        let restrictions: Vec<Self> = (0..tail_count)
            .into_par_iter()
            .map(|tail| {
                let fixed: Vec<F> = (0..fixed_len)
                    .map(|j| F::from(((tail >> j) & 1) as u64))
                    .collect();
                self.restrict(keep.clone(), &fixed)
                    .expect("one value for each variable outside the range")
            })
            .collect();
        Self::sum(&restrictions.iter().collect::<Vec<_>>())
    }

    /// The number of Boolean assignments to all variables but one.
    ///
    /// # Panics
    /// Panics if it overflows `usize`.
    fn tail_count(&self) -> usize {
        table_len(self.num_vars - 1)
    }

    /// The sum over the hypercube keeping only variable `var` (as univariate coefficients),
    /// when every factor is a multilinear extension: each product contributes `c · Π ((1 - t)·f(0, b) + t·f(1, b))` for every tail `b`.
    ///
    /// # Panics
    /// Panics if a factor is not a multilinear extension.
    fn line_sum_of_mle_products(&self, var: usize) -> Vec<F> {
        let tail_count = self.tail_count();
        let indexed = self.indexed();
        let tables: Vec<PairedTable<F>> = indexed
            .factors
            .par_iter()
            .map(|poly| {
                let Kind::Mle(_, table) = poly.kind() else {
                    panic!("{poly} is not a multilinear extension")
                };
                table.into()
            })
            .collect();
        // A product of `k` factors has degree `k` in `t`: sum it over the tails at
        // `t = 0..=k`, then interpolate once. All products share one pass over the tails.
        let products: Vec<&[usize]> = indexed
            .products
            .iter()
            .map(|(_, ix)| ix.as_slice())
            .collect();
        let offsets: Vec<usize> = products
            .iter()
            .scan(0, |next, ix| {
                let offset = *next;
                *next += ix.len() + 1;
                Some(offset)
            })
            .collect();
        let sums_len = offsets
            .last()
            .map_or(0, |o| o + products[products.len() - 1].len() + 1);
        let points = products.iter().map(|ix| ix.len()).max().unwrap_or(0) + 1;
        let free_bit = 1usize << var;
        let low_mask = free_bit - 1;
        let add_tail = |(mut acc, mut vals): (Vec<F>, Vec<F>), tail: usize| {
            let base = (tail & low_mask) | ((tail & !low_mask) << 1);
            add_products_at_tail(
                &mut acc,
                &mut vals,
                &tables,
                &products,
                &offsets,
                points,
                (base, base | free_bit),
            );
            (acc, vals)
        };
        let zeros = || {
            (
                vec![F::zero(); sums_len],
                vec![F::zero(); tables.len() * points],
            )
        };
        let sums = if tail_count <= PARALLEL_GRAIN {
            (0..tail_count).fold(zeros(), add_tail).0
        } else {
            (0..tail_count)
                .into_par_iter()
                .fold(zeros, add_tail)
                .map(|(acc, _)| acc)
                .reduce(
                    || vec![F::zero(); sums_len],
                    |mut a, b| {
                        add_scaled(&mut a, F::one(), &b);
                        a
                    },
                )
        };
        let mut total = Vec::new();
        for ((coefficient, indices), &offset) in indexed.products.iter().zip(&offsets) {
            let k = indices.len();
            let coeffs = DenseUni::interpolate(&naturals(k), &sums[offset..=offset + k])
                .expect("the points 0..=k are distinct");
            add_scaled(&mut total, *coefficient, coeffs.coeffs());
        }
        total
    }

    /// The sum over the hypercube keeping only variable `var` (as univariate coefficients),
    /// for any polynomial: the sum at `t = 0..=degree`, interpolated.
    fn line_sum_by_interpolation(&self, var: usize) -> Vec<F> {
        let tail_count = self.tail_count();
        let points = naturals(self.degree_bound());
        let evals: Vec<F> = points
            .iter()
            .map(|&t| {
                (0..tail_count)
                    .into_par_iter()
                    .map(|tail| {
                        let mut point: Vec<F> = (0..self.num_vars - 1)
                            .map(|j| F::from(((tail >> j) & 1) as u64))
                            .collect();
                        point.insert(var, t);
                        self.evaluate(&point)
                            .expect("a hypercube point has one coordinate per variable")
                    })
                    .sum()
            })
            .collect();
        DenseUni::interpolate(&points, &evals)
            .expect("the points 0..=degree are distinct")
            .into_coeffs()
    }
}
