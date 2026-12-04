//! Univariate polynomials by their coefficients: dense (every coefficient, lowest degree
//! first) or sparse (the non-zero `(degree, coefficient)` terms). Both encodings are
//! canonical, so structural equality is equality of polynomials within an encoding.

use crate::poly::{PARALLEL_GRAIN, canonical};
use crate::{DivisionByZero, Field};
use rayon::prelude::*;
use std::borrow::Borrow;
use std::collections::HashMap;

/// A univariate polynomial by all its coefficients, lowest degree first, with no trailing
/// zero: the zero polynomial has no coefficients.
#[derive(Debug, Clone, Hash, PartialEq, Eq)]
pub struct DenseUni<F> {
    coeffs: Vec<F>,
}

impl<F> Default for DenseUni<F> {
    fn default() -> Self {
        Self { coeffs: Vec::new() }
    }
}

/// A univariate polynomial by its non-zero terms, `(degree, coefficient)` in increasing
/// degree, each degree once.
#[derive(Debug, Clone, Hash, PartialEq, Eq)]
pub struct SparseUni<F> {
    terms: Vec<(usize, F)>,
}

impl<F> Default for SparseUni<F> {
    fn default() -> Self {
        Self { terms: Vec::new() }
    }
}

/// Coefficients above this many evaluate as parallel chunks.
const PARALLEL_EVALUATE: usize = 1 << 12;

/// Products with a factor of at most this many coefficients multiply term by term; above
/// it, through an FFT.
const SCHOOLBOOK_MUL: usize = 32;

impl<F: Field> DenseUni<F> {
    /// The polynomial with these coefficients, lowest degree first.
    pub fn new(mut coeffs: Vec<F>) -> Self {
        while coeffs.last().is_some_and(|c| c.is_zero()) {
            coeffs.pop();
        }
        Self { coeffs }
    }

    /// The coefficients, lowest degree first, without trailing zeros.
    pub fn coeffs(&self) -> &[F] {
        &self.coeffs
    }

    /// The coefficients, lowest degree first, without trailing zeros.
    pub fn into_coeffs(self) -> Vec<F> {
        self.coeffs
    }

    /// Whether this is the zero polynomial.
    pub fn is_zero(&self) -> bool {
        self.coeffs.is_empty()
    }

    /// The degree; 0 for the zero polynomial.
    pub fn degree(&self) -> usize {
        self.coeffs.len().saturating_sub(1)
    }

    /// The value at `x`, by Horner's rule (in parallel chunks for a long polynomial).
    pub fn evaluate(&self, x: &F) -> F {
        let horner = |coeffs: &[F]| coeffs.iter().rfold(F::zero(), |acc, c| acc * x + c);
        if self.coeffs.len() <= PARALLEL_EVALUATE {
            return horner(&self.coeffs);
        }
        let chunk = self.coeffs.len().div_ceil(rayon::current_num_threads());
        self.coeffs
            .par_chunks(chunk)
            .enumerate()
            .map(|(i, part)| horner(part) * x.pow((i * chunk) as u64))
            .sum()
    }

    /// The sum.
    pub fn add(&self, other: &Self) -> Self {
        let (long, short) = if self.coeffs.len() >= other.coeffs.len() {
            (self, other)
        } else {
            (other, self)
        };
        let mut coeffs = long.coeffs.clone();
        add_scaled(&mut coeffs, F::one(), &short.coeffs);
        Self::new(coeffs)
    }

    /// This polynomial raised to `exponent`, by repeated squaring ([`Self::mul`]).
    pub fn pow(&self, exponent: u64) -> Self {
        let mut result = Self::new(vec![F::one()]);
        let mut base = self.clone();
        let mut exponent = exponent;
        while exponent > 0 {
            if exponent & 1 == 1 {
                result = result.mul(&base);
            }
            exponent >>= 1;
            if exponent > 0 {
                base = base.mul(&base);
            }
        }
        result
    }

    /// The product: by FFT when both factors are long and the field has a domain for
    /// the product, else term by term.
    pub fn mul(&self, other: &Self) -> Self {
        if self.is_zero() || other.is_zero() {
            return Self::default();
        }
        let len = self.coeffs.len() + other.coeffs.len() - 1;
        let domain = len.next_power_of_two();
        if !multiplies_by_fft::<F>([self, other], len) {
            return self.schoolbook_mul(other);
        }
        let padded = |coeffs: &[F]| {
            let mut v = coeffs.to_vec();
            v.resize(domain, F::zero());
            F::fft(&mut v);
            v
        };
        let mut a = padded(&self.coeffs);
        let b = padded(&other.coeffs);
        a.par_iter_mut()
            .zip(b.par_iter())
            .for_each(|(x, y)| *x *= y);
        F::ifft(&mut a);
        a.truncate(len);
        Self::new(a)
    }

    fn schoolbook_mul(&self, other: &Self) -> Self {
        let mut coeffs = vec![F::zero(); self.coeffs.len() + other.coeffs.len() - 1];
        for (i, a) in self.coeffs.iter().enumerate() {
            for (j, b) in other.coeffs.iter().enumerate() {
                coeffs[i + j] += *a * b;
            }
        }
        Self::new(coeffs)
    }

    /// The quotient and remainder of division by `divisor`; `None` if it is zero.
    ///
    /// Long division visits only the divisor's non-zero coefficients, so dividing by a
    /// sparse polynomial such as `x^n - 1` is linear. A divisor with many non-zero
    /// coefficients and a long quotient divides by Newton iteration instead (`O(n log n)`
    /// with FFT multiplication), when the field has the FFT domains it needs.
    pub fn div_rem(&self, divisor: &Self) -> Option<(Self, Self)> {
        let lead_inv = divisor.coeffs.last()?.inverse()?;
        let d = divisor.degree();
        if self.coeffs.len() <= d {
            return Some((Self::default(), self.clone()));
        }
        let terms: Vec<(usize, F)> = divisor.coeffs[..d]
            .iter()
            .enumerate()
            .filter(|(_, c)| !c.is_zero())
            .map(|(i, c)| (i, *c))
            .collect();
        let quotient_len = self.coeffs.len() - d;
        let fft_len = (self.coeffs.len() + quotient_len).next_power_of_two();
        if terms.len() >= NEWTON_DIV
            && quotient_len >= NEWTON_DIV
            && fft_len.trailing_zeros() <= F::TWO_ADICITY
        {
            return Some(self.newton_div_rem(divisor, quotient_len));
        }
        let mut rem = self.coeffs.clone();
        let mut quotient = vec![F::zero(); quotient_len];
        for k in (0..quotient_len).rev() {
            let q = rem[k + d] * lead_inv;
            quotient[k] = q;
            for &(i, c) in &terms {
                rem[k + i] -= q * c;
            }
        }
        rem.truncate(d);
        Some((Self::new(quotient), Self::new(rem)))
    }

    /// Division by Newton iteration ("Modern Computer Algebra", algorithm 9.5): with
    /// `rev` reversing coefficients, `rev(q) = rev(self) · rev(divisor)^-1 mod x^k` for
    /// the quotient's length `k`, and the remainder is `self - q · divisor`.
    fn newton_div_rem(&self, divisor: &Self, k: usize) -> (Self, Self) {
        let reversed = |coeffs: &[F], len: usize| -> Vec<F> {
            coeffs.iter().rev().take(len).copied().collect()
        };
        let inv = Self::new(inverse_mod_xk(&reversed(&divisor.coeffs, k), k));
        let mut rev_q = Self::new(reversed(&self.coeffs, k)).mul(&inv).coeffs;
        rev_q.resize(k, F::zero());
        rev_q.reverse();
        let quotient = Self::new(rev_q);
        let mut rem = self.coeffs.clone();
        add_scaled(&mut rem, -F::one(), &quotient.mul(divisor).coeffs);
        (quotient, Self::new(rem))
    }

    /// The polynomial of degree below `points.len()` taking `evals[i]` at `points[i]`
    /// (Lagrange form, `O(n^2)`).
    ///
    /// # Errors
    /// [`DivisionByZero`] if the points are not distinct.
    ///
    /// # Panics
    /// Panics if the points are empty or of a different count than `evals`.
    pub fn interpolate(points: &[F], evals: &[F]) -> Result<Self, DivisionByZero> {
        let n = points.len();
        assert_eq!(n, evals.len(), "point/eval length mismatch");
        assert!(n > 0, "cannot interpolate empty point set");
        // Π (x - x_i), then each Lagrange basis polynomial as its quotient by (x - x_i).
        let mut vanishing = vec![F::one()];
        for &x in points {
            let mut next = vec![F::zero(); vanishing.len() + 1];
            for (i, &c) in vanishing.iter().enumerate() {
                next[i] -= c * x;
                next[i + 1] += c;
            }
            vanishing = next;
        }
        let mut coeffs = vec![F::zero(); n];
        for (i, &xi) in points.iter().enumerate() {
            let denom: F = points
                .iter()
                .enumerate()
                .filter(|&(j, _)| j != i)
                .map(|(_, &xj)| xi - xj)
                .product();
            let scale = evals[i] * denom.inverse().ok_or(DivisionByZero)?;
            // Synthetic division of `vanishing` by (x - xi), highest coefficient first.
            let mut carry = F::zero();
            for k in (0..n).rev() {
                carry = vanishing[k + 1] + xi * carry;
                coeffs[k] += carry * scale;
            }
        }
        Ok(Self::new(coeffs))
    }

    /// `Σ c · Π factors[i]` over `products`, each a coefficient and its factors' indices.
    /// Products whose factors are all long ([`multiplies_by_fft`]) are summed in evaluation
    /// form: each distinct factor is transformed once over a domain for the largest such
    /// product, the products summed pointwise, and one inverse FFT taken. The others
    /// multiply out factor by factor.
    pub(crate) fn sum_of_products<D: Borrow<Self>>(
        factors: &[D],
        products: &[(F, Vec<usize>)],
    ) -> Self {
        let factors: Vec<&Self> = factors.iter().map(Borrow::borrow).collect();
        let product_len = |indices: &[usize]| {
            indices
                .iter()
                .map(|&i| factors[i].coeffs.len() - 1)
                .sum::<usize>()
                + 1
        };
        let (by_fft, others): (Vec<_>, Vec<_>) = products
            .iter()
            .filter(|(_, indices)| indices.iter().all(|&i| !factors[i].is_zero()))
            .partition(|(_, indices)| {
                indices.len() >= 2
                    && multiplies_by_fft::<F>(
                        indices.iter().map(|&i| factors[i]),
                        product_len(indices),
                    )
            });
        // The FFT products' sum, in coefficient form; the others are added into it in place.
        let mut coeffs = match by_fft
            .iter()
            .map(|(_, indices)| product_len(indices).next_power_of_two())
            .max()
        {
            Some(domain) => fft_sum(&factors, &by_fft, domain),
            None => Vec::new(),
        };
        for (coeff, indices) in others {
            match indices.as_slice() {
                [] => add_scaled(&mut coeffs, *coeff, &[F::one()]),
                [i] => add_scaled(&mut coeffs, *coeff, &factors[*i].coeffs),
                [first, rest @ ..] => {
                    let term = rest
                        .iter()
                        .fold(factors[*first].clone(), |acc, &i| acc.mul(factors[i]));
                    add_scaled(&mut coeffs, *coeff, &term.coeffs);
                }
            }
        }
        Self::new(coeffs)
    }
}

/// `Σ c · Π factors[i]` over `products` (each factor long enough to multiply by FFT), in
/// coefficient form over `domain` points: each distinct factor transformed once, the
/// products summed pointwise, and one inverse FFT taken.
fn fft_sum<F: Field>(
    factors: &[&DenseUni<F>],
    products: &[&(F, Vec<usize>)],
    domain: usize,
) -> Vec<F> {
    let mut evals: HashMap<usize, Vec<F>> = HashMap::new();
    let mut acc: Option<Vec<F>> = None;
    for (coeff, indices) in products {
        for &i in indices {
            evals.entry(i).or_insert_with(|| {
                let mut v = factors[i].coeffs.clone();
                v.resize(domain, F::zero());
                F::fft(&mut v);
                v
            });
        }
        let (first, rest) = indices.split_first().expect("an FFT product has factors");
        let first: &[F] = &evals[first];
        let rest: Vec<&[F]> = rest.iter().map(|i| evals[i].as_slice()).collect();
        let product = |k: usize| rest.iter().fold(first[k], |t, f| t * f[k]);
        // The coefficient is tested once per product, not per point.
        if coeff.is_one() {
            accumulate(&mut acc, domain, product);
        } else {
            accumulate(&mut acc, domain, |k| product(k) * coeff);
        }
    }
    let mut acc = acc.expect("a domain comes from an FFT product");
    F::ifft(&mut acc);
    acc
}

/// Adds `term(k)` to point `k` of `acc`, which the first term fills (no zeroed buffer).
fn accumulate<F: Field>(
    acc: &mut Option<Vec<F>>,
    domain: usize,
    term: impl Fn(usize) -> F + Sync + Send,
) {
    match acc {
        None => *acc = Some((0..domain).into_par_iter().map(term).collect()),
        Some(acc) => acc
            .par_iter_mut()
            .enumerate()
            .for_each(|(k, a)| *a += term(k)),
    }
}

/// `acc += c · values`, coefficient by coefficient, `acc` growing to fit; in parallel from
/// [`PARALLEL_GRAIN`] coefficients. A coefficient of 1 or -1 adds or subtracts without
/// multiplying, decided once for the whole slice.
pub(crate) fn add_scaled<F: Field>(acc: &mut Vec<F>, c: F, values: &[F]) {
    if acc.len() < values.len() {
        acc.resize(values.len(), F::zero());
    }
    let acc = &mut acc[..values.len()];
    if c.is_one() {
        zip_apply(acc, values, |a, v| *a += v);
    } else if (-c).is_one() {
        zip_apply(acc, values, |a, v| *a -= v);
    } else {
        zip_apply(acc, values, |a, v| *a += c * v);
    }
}

/// `f(a, v)` for each pair of `acc` and `values`, in parallel from [`PARALLEL_GRAIN`] pairs.
fn zip_apply<F: Field>(acc: &mut [F], values: &[F], f: impl Fn(&mut F, &F) + Sync + Send) {
    if values.len() < PARALLEL_GRAIN {
        acc.iter_mut().zip(values).for_each(|(a, v)| f(a, v));
    } else {
        acc.par_iter_mut().zip(values).for_each(|(a, v)| f(a, v));
    }
}

/// Whether a product of `factors`, with `product_len` coefficients, multiplies by FFT: every
/// factor has more than [`SCHOOLBOOK_MUL`] coefficients and the field has a domain for the
/// product.
fn multiplies_by_fft<'a, F: Field + 'a>(
    factors: impl IntoIterator<Item = &'a DenseUni<F>>,
    product_len: usize,
) -> bool {
    factors.into_iter().all(|f| f.coeffs.len() > SCHOOLBOOK_MUL)
        && product_len.next_power_of_two().trailing_zeros() <= F::TWO_ADICITY
}

/// Divisors with at least this many non-zero coefficients, and quotients at least this long,
/// divide by Newton iteration.
const NEWTON_DIV: usize = 256;

/// `f^-1 mod x^k`, by Newton iteration `g ← g · (2 - f·g) mod x^2l`; `f[0]` is non-zero.
fn inverse_mod_xk<F: Field>(f: &[F], k: usize) -> Vec<F> {
    let truncated = |p: DenseUni<F>, len: usize| {
        let mut c = p.coeffs;
        c.resize(len, F::zero());
        c
    };
    let mut g = vec![
        f[0].inverse()
            .expect("a divisor's leading coefficient is non-zero"),
    ];
    let mut l = 1;
    while l < k {
        l = (2 * l).min(k);
        let g_poly = DenseUni::new(g);
        let fg = truncated(DenseUni::new(f[..f.len().min(l)].to_vec()).mul(&g_poly), l);
        let mut two_minus_fg: Vec<F> = fg.into_iter().map(|c| -c).collect();
        two_minus_fg[0] += F::one() + F::one();
        g = truncated(g_poly.mul(&DenseUni::new(two_minus_fg)), l);
    }
    g
}

impl<F: Field> SparseUni<F> {
    /// The polynomial with these terms, in any order; terms of one degree add up.
    pub fn new(terms: Vec<(usize, F)>) -> Self {
        Self {
            terms: canonical(
                terms,
                |(d, _)| d,
                |(_, sum), (_, c)| *sum += c,
                |(_, c)| !c.is_zero(),
            ),
        }
    }

    /// The non-zero terms, in increasing degree.
    pub fn terms(&self) -> &[(usize, F)] {
        &self.terms
    }

    /// Whether this is the zero polynomial.
    pub fn is_zero(&self) -> bool {
        self.terms.is_empty()
    }

    /// The degree; 0 for the zero polynomial.
    pub fn degree(&self) -> usize {
        self.terms.last().map_or(0, |&(d, _)| d)
    }

    /// The value at `x`.
    pub fn evaluate(&self, x: &F) -> F {
        self.terms.iter().map(|&(d, c)| c * x.pow(d as u64)).sum()
    }

    /// The same polynomial, dense.
    pub fn to_dense(&self) -> DenseUni<F> {
        let mut coeffs = vec![F::zero(); self.terms.last().map_or(0, |&(d, _)| d + 1)];
        for &(d, c) in &self.terms {
            coeffs[d] = c;
        }
        DenseUni { coeffs }
    }
}
