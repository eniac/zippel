//! [`VirtualPolynomial`]: a polynomial kept as a sum of products of
//! [`PolyVariant`] factors, the form sumcheck rounds work on without expanding it.

use crate::Field;
use crate::poly::variant::{DenseUni, Kind, Table, mle_sum};
use crate::{PolyError, PolyVariant};
use lang::typ::PolyTyp;
use rayon::prelude::*;
use std::borrow::Cow;
use std::collections::HashMap;
use std::fmt;
use std::ops::{Add, Mul, Sub};
use std::sync::Arc;

/// Partial evaluation and sumcheck round sums.
mod partial;

/// A product `c · Π f`: its coefficient and its factors.
type Product<F> = (F, Vec<Arc<PolyVariant<F>>>);

/// A polynomial in `num_vars` variables kept as a sum of products of [`PolyVariant`]
/// factors, `Σ c_i · Π_j f_ij`, the form sumcheck rounds work on without expanding it (after
/// HyperPlonk's virtual polynomial). Every factor is in the polynomial's variables. A factor
/// shared by several products is the same `Arc`, and operations on factors
/// ([`Self::restrict`], the round kernel) visit it once. No product has a zero coefficient.
#[derive(Debug, Clone)]
pub struct VirtualPolynomial<F: Field> {
    products: Vec<Product<F>>,
    num_vars: usize,
}

/// What a [`VirtualPolynomial`] is, read from its factors without expanding it
/// ([`VirtualPolynomial::shape`]); normalizing, typing and round sums each match on it.
pub(crate) enum Shape<'a, F: Field> {
    /// No variables, or no factors: a constant, with its value.
    Constant(F),
    /// One variable, every factor univariate.
    Univariate,
    /// Every factor multilinear, each product a constant or one factor: one table, the
    /// constant plus the scaled factors.
    MleSum {
        /// The sum of the factor-free products.
        constant: F,
        /// Each single-factor product's coefficient and table.
        terms: Vec<(F, Table<'a, F>)>,
    },
    /// Every factor multilinear, some product of several.
    MleProducts,
    /// Factors of different kinds, or multivariate ones.
    Mixed,
}

/// A polynomial's distinct factors, in order of first use, and each product as indices into
/// them.
struct IndexedProducts<'a, F: Field> {
    factors: Vec<&'a Arc<PolyVariant<F>>>,
    products: Vec<(F, Vec<usize>)>,
}

impl<F: Field> VirtualPolynomial<F> {
    /// The constant `scalar` as a polynomial in `num_vars` variables.
    pub fn constant(scalar: F, num_vars: usize) -> Self {
        VirtualPolynomial {
            products: if scalar.is_zero() {
                Vec::new()
            } else {
                vec![(scalar, Vec::new())]
            },
            num_vars,
        }
    }

    /// `poly` alone, in its variables.
    pub fn from_poly(poly: PolyVariant<F>) -> Self {
        VirtualPolynomial {
            num_vars: poly.num_vars(),
            products: vec![(F::one(), vec![Arc::new(poly)])],
        }
    }

    /// The univariate polynomial with coefficients `coeffs`, constant term first.
    #[must_use]
    pub fn univariate(coeffs: Vec<F>) -> Self {
        Self::from_poly(PolyVariant::DenseUni(DenseUni::new(coeffs)))
    }

    /// [`PolyVariant::dense_mle`]: a value of source type `Mle<F, num_vars>`.
    /// Products of these build a `Poly`.
    ///
    /// # Panics
    /// As [`PolyVariant::dense_mle`].
    #[must_use]
    pub fn dense_mle(num_vars: usize, evals: Vec<F>) -> Self {
        Self::from_poly(PolyVariant::dense_mle(num_vars, evals))
    }

    /// [`PolyVariant::sparse_mle`]: a value of source type `Mle<F, num_vars>`
    /// whose evaluation cost grows with its entries rather than its `2^num_vars`
    /// table (R1CS matrices).
    ///
    /// # Panics
    /// As [`PolyVariant::sparse_mle`].
    #[must_use]
    pub fn sparse_mle(num_vars: usize, entries: Vec<(usize, F)>) -> Self {
        Self::from_poly(PolyVariant::sparse_mle(num_vars, entries))
    }

    /// The distinct factors (by `Arc`) and the products over them.
    fn indexed(&self) -> IndexedProducts<'_, F> {
        let mut index: HashMap<*const PolyVariant<F>, usize> = HashMap::new();
        let mut factors = Vec::new();
        let products = self
            .products
            .iter()
            .map(|(coeff, product)| {
                let indices = product
                    .iter()
                    .map(|f| {
                        *index.entry(Arc::as_ptr(f)).or_insert_with(|| {
                            factors.push(f);
                            factors.len() - 1
                        })
                    })
                    .collect();
                (*coeff, indices)
            })
            .collect();
        IndexedProducts { factors, products }
    }

    /// The same products over factors replaced one-for-one by `f` (each distinct factor once,
    /// in parallel), in `num_vars` variables.
    fn map_factors(
        &self,
        f: impl Fn(&PolyVariant<F>) -> Result<PolyVariant<F>, PolyError> + Sync + Send,
        num_vars: usize,
    ) -> Result<Self, PolyError> {
        let indexed = self.indexed();
        let mapped: Vec<Arc<PolyVariant<F>>> = indexed
            .factors
            .par_iter()
            .map(|poly| f(poly).map(Arc::new))
            .collect::<Result<_, _>>()?;
        let products = indexed
            .products
            .into_iter()
            .map(|(coeff, indices)| {
                (
                    coeff,
                    indices.iter().map(|&i| Arc::clone(&mapped[i])).collect(),
                )
            })
            .collect();
        Ok(VirtualPolynomial { products, num_vars })
    }

    /// Add `scale · other`, product by product.
    ///
    /// # Panics
    /// Panics if the two have different numbers of variables.
    fn add_scaled(&mut self, other: &Self, scale: F) {
        self.assert_same_vars(other);
        self.products.extend(
            other
                .products
                .iter()
                .map(|(coeff, factors)| (*coeff * scale, factors.clone())),
        );
    }

    fn assert_same_vars(&self, other: &Self) {
        assert_eq!(
            self.num_vars, other.num_vars,
            "combining polynomials in different numbers of variables"
        );
    }

    /// The value at `point`, one coordinate per variable.
    ///
    /// # Errors
    /// Returns [`PolyError::DimensionMismatch`] unless `point` has [`Self::num_vars`]
    /// coordinates.
    pub fn evaluate(&self, point: &[F]) -> Result<F, PolyError> {
        if point.len() != self.num_vars {
            return Err(PolyError::DimensionMismatch {
                expected: self.num_vars,
                actual: point.len(),
            });
        }
        let mut result = F::zero();
        for (coeff, factors) in &self.products {
            let mut prod = *coeff;
            for factor in factors {
                prod *= factor.evaluate(point)?;
            }
            result += prod;
        }
        Ok(result)
    }

    /// Whether this has no products: zero by its form (`x - x` is not recognized;
    /// [`Self::same_polynomial`] compares polynomials).
    pub fn is_zero(&self) -> bool {
        self.products.is_empty()
    }

    /// Whether `self` and `other` are the same polynomial, whatever their storage (dense or
    /// sparse tables, coefficient or evaluation form): their difference normalizes to zero,
    /// or they are the same sum of products. The language's `==` on polynomials.
    ///
    /// # Errors
    /// When the difference does not normalize (a product of MLE factors) and the two are not
    /// the same sum of products, equality is undecided here: the normalization error.
    pub fn same_polynomial(&self, other: &Self) -> Result<bool, PolyError> {
        if self.num_vars != other.num_vars {
            return Ok(false);
        }
        match self.poly_sub(other).normalize() {
            Ok(difference) => Ok(difference.is_zero()),
            Err(_) if self.same_products(other) => Ok(true),
            Err(e) => Err(e),
        }
    }

    /// The constant this is, when every factor is a constant.
    pub fn to_scalar(&self) -> Option<F> {
        self.products
            .iter()
            .map(|(coeff, factors)| {
                factors
                    .iter()
                    .try_fold(*coeff, |acc, factor| Some(acc * factor.to_scalar()?))
            })
            .sum()
    }

    /// `self + c`; adding zero adds nothing.
    #[must_use]
    pub fn add_constant(&self, c: F) -> Self {
        let mut result = self.clone();
        if !c.is_zero() {
            result.products.push((c, Vec::new()));
        }
        result
    }

    /// Add two polynomials, merging their sums of products.
    pub fn poly_add(&self, other: &Self) -> Self {
        let mut result = self.clone();
        result.add_scaled(other, F::one());
        result
    }

    /// The sum of `polys`, all in the same variables: their products gathered, and a
    /// one-variable sum that is not a sum of multilinear extensions collapsed to one
    /// polynomial in one pass ([`Self::normalize`]).
    ///
    /// # Panics
    /// Panics if `polys` is empty or the polynomials have different numbers of variables.
    #[must_use]
    pub(crate) fn sum(polys: &[&Self]) -> Self {
        let num_vars = polys
            .first()
            .expect("a sum of at least one polynomial")
            .num_vars;
        assert!(
            polys.iter().all(|p| p.num_vars == num_vars),
            "summing polynomials in different numbers of variables"
        );
        let gathered = VirtualPolynomial {
            products: polys
                .iter()
                .flat_map(|p| p.products.iter().cloned())
                .collect(),
            num_vars,
        };
        if num_vars == 1 && !matches!(gathered.shape(), Shape::Constant(_) | Shape::MleSum { .. }) {
            return Self::from_poly(
                gathered
                    .normalize()
                    .expect("a one-variable polynomial normalizes")
                    .into_owned(),
            );
        }
        gathered
    }

    /// Subtract two polynomials, merging their sums of products.
    pub fn poly_sub(&self, other: &Self) -> Self {
        let mut result = self.clone();
        result.add_scaled(other, -F::one());
        result
    }

    /// Multiply by a scalar
    pub fn poly_mul_scalar(&self, scalar: F) -> Self {
        let mut result = self.clone();
        if scalar.is_zero() {
            result.products.clear();
        } else {
            for (coeff, _) in &mut result.products {
                *coeff *= scalar;
            }
        }
        result
    }

    /// What this sum of products is, read from its factors without expanding it.
    pub(crate) fn shape(&self) -> Shape<'_, F> {
        if self.num_vars == 0 {
            return Shape::Constant(self.evaluate(&[]).expect("no variables, no coordinates"));
        }
        if self.products.iter().all(|(_, factors)| factors.is_empty()) {
            return Shape::Constant(self.products.iter().map(|(c, _)| *c).sum());
        }
        let mut constant = F::zero();
        let mut terms = Vec::new();
        // Whether some product has several factors, and which kinds the factors have.
        let (mut several, mut multilinear, mut univariate, mut multivariate) =
            (false, false, false, false);
        for (c, factors) in &self.products {
            several |= factors.len() > 1;
            if factors.is_empty() {
                constant += *c;
            }
            for factor in factors {
                match factor.kind() {
                    Kind::Mle(_, table) => {
                        multilinear = true;
                        if let [_] = factors.as_slice() {
                            terms.push((*c, table));
                        }
                    }
                    Kind::Uni(_) => univariate = true,
                    Kind::Multivariate(_) => multivariate = true,
                }
            }
        }
        match (multilinear, univariate, multivariate) {
            (_, false, false) if several => Shape::MleProducts,
            (_, false, false) => Shape::MleSum { constant, terms },
            (false, true, false) if self.num_vars == 1 => Shape::Univariate,
            _ => Shape::Mixed,
        }
    }

    /// Multiply two polynomials by distributing their sums of products.
    ///
    /// # Panics
    /// Panics if the two have different numbers of variables.
    pub fn poly_mul(&self, other: &Self) -> Self {
        self.assert_same_vars(other);
        let products = self
            .products
            .iter()
            .flat_map(|(coeff1, factors1)| {
                other.products.iter().map(move |(coeff2, factors2)| {
                    (
                        *coeff1 * *coeff2,
                        factors1.iter().chain(factors2).cloned().collect(),
                    )
                })
            })
            .collect();
        VirtualPolynomial {
            products,
            num_vars: self.num_vars,
        }
    }

    /// This polynomial as one [`PolyVariant`], by what its products are:
    /// - a lone factor is itself, borrowed;
    /// - with no factor, or in no variables, it is its value as a constant;
    /// - a sum of multilinear extensions ([`Shape::MleSum`]) is one table;
    /// - in one variable, it is univariate coefficients ([`Self::to_univariate`]);
    /// - otherwise its factors are multilinear or multivariate, which do not multiply, so it is
    ///   the sum of its single-factor products and constants.
    ///
    /// # Errors
    /// Returns [`PolyError::Unexpanded`] for a product of several factors (multilinear or
    /// multivariate ones do not multiply into one stored polynomial), and
    /// [`PolyVariant::poly_add`]'s error for terms of different kinds.
    pub fn normalize(&self) -> Result<Cow<'_, PolyVariant<F>>, PolyError> {
        if let [(coeff, factors)] = self.products.as_slice()
            && coeff.is_one()
            && let [factor] = factors.as_slice()
        {
            return Ok(Cow::Borrowed(factor.as_ref()));
        }
        match self.shape() {
            Shape::Constant(value) => Ok(Cow::Owned(PolyVariant::constant(value, self.num_vars))),
            Shape::MleSum { constant, terms } => {
                Ok(Cow::Owned(mle_sum(self.num_vars, constant, &terms)))
            }
            Shape::Univariate | Shape::MleProducts | Shape::Mixed if self.num_vars == 1 => {
                Ok(Cow::Owned(PolyVariant::DenseUni(self.to_univariate())))
            }
            Shape::Univariate | Shape::MleProducts => Err(PolyError::Unexpanded {
                num_vars: self.num_vars,
            }),
            Shape::Mixed => self.sum_of_single_factors().map(Cow::Owned),
        }
    }

    /// The sum of the products in two or more variables when each is a constant or one
    /// factor; a product of several factors does not collapse.
    fn sum_of_single_factors(&self) -> Result<PolyVariant<F>, PolyError> {
        let mut terms = self
            .products
            .iter()
            .map(|(coeff, factors)| match factors.as_slice() {
                [] => Ok(PolyVariant::constant(*coeff, self.num_vars)),
                [f] => Ok(f.poly_mul_scalar(*coeff)),
                [_, _, ..] => Err(PolyError::Unexpanded {
                    num_vars: self.num_vars,
                }),
            });
        let first = terms
            .next()
            .expect("a polynomial with a factor has a product")?;
        terms.try_fold(first, |sum, term| sum.poly_add(&term?))
    }

    /// A one-variable polynomial as univariate coefficients: each distinct factor converted
    /// once ([`PolyVariant::to_univariate`]), each product multiplied out once (long ones in
    /// evaluation form, see [`DenseUni::sum_of_products`]).
    ///
    /// # Panics
    /// Panics unless this polynomial has one variable.
    pub fn to_univariate(&self) -> DenseUni<F> {
        assert_eq!(
            self.num_vars, 1,
            "a univariate form of a polynomial in one variable"
        );
        let indexed = self.indexed();
        let factors: Vec<Cow<'_, DenseUni<F>>> =
            indexed.factors.iter().map(|f| f.to_univariate()).collect();
        DenseUni::sum_of_products(&factors, &indexed.products)
    }

    /// The number of variables.
    pub fn num_vars(&self) -> usize {
        self.num_vars
    }

    /// An upper bound on the degree in each variable: the largest sum, over a product, of its
    /// factors' bounds ([`PolyVariant::individual_degree_bound`]).
    pub(crate) fn degree_bound(&self) -> usize {
        self.products
            .iter()
            .map(|(_, factors)| factors.iter().map(|f| f.individual_degree_bound()).sum())
            .max()
            .unwrap_or(0)
    }

    /// Whether this is a polynomial of type `typ`, judged from its structure
    /// (so conservatively: a polynomial whose degree cancels down to the
    /// bound may be refused, one above it never accepted):
    /// - `Uni(d)`: univariate factors only, each product of degree at most `d`;
    /// - `Mle(n)`: `n`-variable multilinear factors, at most one per product;
    /// - `General(n, d)`: `n`-variable factors (in one variable, univariate ones too), each
    ///   product of degree at most `d` in each variable ([`Self::degree_bound`]).
    ///
    /// Any other type gives `false`.
    pub fn conforms_to(&self, typ: &crate::ATyp) -> bool {
        use crate::ATyp;
        match *typ {
            ATyp::Poly(PolyTyp::Uni { degree: d }) => {
                self.num_vars == 1
                    && matches!(self.shape(), Shape::Constant(_) | Shape::Univariate)
                    && self.degree_bound() <= d
            }
            ATyp::Poly(PolyTyp::Mle { vars: n }) => {
                self.num_vars == n
                    && matches!(self.shape(), Shape::Constant(_) | Shape::MleSum { .. })
            }
            ATyp::Poly(PolyTyp::General { vars: n, degree: d }) => {
                self.num_vars == n && self.degree_bound() <= d
            }
            _ => false,
        }
    }

    /// Divide two virtual polynomials by normalizing both sides first.
    ///
    /// # Errors
    /// Propagates [`Self::normalize`] on either operand, and
    /// [`PolyVariant::poly_div`] failures such as
    /// [`PolyError::DivisionByZero`] or [`PolyError::Unsupported`].
    pub fn poly_div(&self, other: &Self) -> Result<Self, PolyError> {
        let result = self.normalize()?.poly_div(&*other.normalize()?)?;
        Ok(VirtualPolynomial::from_poly(result))
    }
}

impl<F: Field> VirtualPolynomial<F> {
    /// Appends the transcript encoding: that of the normalized polynomial
    /// ([`PolyVariant::write_bytes`]). Only public protocol arguments are absorbed as
    /// polynomials (a `<-` message cannot hold one), typing makes those univariate,
    /// multilinear or in at most one variable (E0015), and those always normalize.
    ///
    /// # Panics
    /// If the polynomial does not normalize (a product of several factors): it has no
    /// canonical encoding short of expanding it.
    pub fn write_bytes(&self, out: &mut Vec<u8>) {
        match self.normalize() {
            Ok(normalized) => normalized.write_bytes(out),
            Err(err) => panic!("a polynomial is absorbed in normalized form: {err}"),
        }
    }
}

impl<F: Field> Add for &VirtualPolynomial<F> {
    type Output = VirtualPolynomial<F>;

    fn add(self, other: Self) -> Self::Output {
        self.poly_add(other)
    }
}

impl<F: Field> Sub for &VirtualPolynomial<F> {
    type Output = VirtualPolynomial<F>;

    fn sub(self, other: Self) -> Self::Output {
        self.poly_sub(other)
    }
}

impl<F: Field> Mul for &VirtualPolynomial<F> {
    type Output = VirtualPolynomial<F>;

    fn mul(self, other: Self) -> Self::Output {
        self.poly_mul(other)
    }
}

impl<F: Field> Add for VirtualPolynomial<F> {
    type Output = Self;

    fn add(self, other: Self) -> Self {
        &self + &other
    }
}

impl<F: Field> Sub for VirtualPolynomial<F> {
    type Output = Self;

    fn sub(self, other: Self) -> Self {
        &self - &other
    }
}

impl<F: Field> Mul for VirtualPolynomial<F> {
    type Output = Self;

    fn mul(self, other: Self) -> Self {
        &self * &other
    }
}

impl<F: Field> VirtualPolynomial<F> {
    /// Whether the two are the same sum of products: every product (its factors as a
    /// multiset, compared structurally) has the same total coefficient in both.
    fn same_products(&self, other: &Self) -> bool {
        let same_factors = |a: &[Arc<PolyVariant<F>>], b: &[Arc<PolyVariant<F>>]| {
            let count = |fs: &[Arc<PolyVariant<F>>], f: &PolyVariant<F>| {
                fs.iter().filter(|g| ***g == *f).count()
            };
            a.len() == b.len() && a.iter().all(|f| count(a, f) == count(b, f))
        };
        let total = |p: &Self, factors: &[Arc<PolyVariant<F>>]| {
            p.products
                .iter()
                .filter(|(_, fs)| same_factors(fs, factors))
                .fold(F::zero(), |sum, (c, _)| sum + *c)
        };
        self.products
            .iter()
            .chain(&other.products)
            .all(|(_, factors)| total(self, factors) == total(other, factors))
    }
}

impl<F: Field> fmt::Display for VirtualPolynomial<F> {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        if self.products.is_empty() {
            return write!(f, "0");
        }

        for (i, (coeff, factors)) in self.products.iter().enumerate() {
            if i > 0 {
                write!(f, " + ")?;
            }
            write!(f, "{coeff:?}")?;
            for factor in factors {
                write!(f, "*({factor})")?;
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests;
