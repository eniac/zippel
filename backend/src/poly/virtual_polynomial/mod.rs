//! [`VirtualPolynomial`]: a polynomial kept as a sum of products of
//! [`PolyVariant`] factors, the form sumcheck rounds work on without expanding it.

use crate::Field;
use crate::poly::variant::{
    Coefficients, DenseUni, Kind, Multivariate, Table, Term, mle_sum, table_len, write_basis,
    write_monomials,
};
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
/// (`restrict`, the round kernel) visit it once. No product has a zero coefficient.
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
    pub(crate) fn is_zero(&self) -> bool {
        self.products.is_empty()
    }

    /// Whether `self` and `other` are the same polynomial, whatever their storage (dense or
    /// sparse tables, coefficient or evaluation form): their difference normalizes to zero. The
    /// language's `==` on polynomials; for true multivariate polynomials that multiplies the
    /// difference out (`Self::expand`).
    pub(crate) fn same_polynomial(&self, other: &Self) -> bool {
        self.num_vars == other.num_vars && self.poly_sub(other).normalize().is_zero()
    }

    /// This polynomial multiplied out into monomials: each factor in monomial form
    /// ([`PolyVariant::to_monomials`]), each product multiplied out, the products summed.
    /// Exponential in general (an MLE factor in `n` variables has up to `2^n` monomials, and
    /// a product multiplies its factors' term counts), so [`Self::normalize`] uses it only
    /// for true multivariate polynomials.
    pub(crate) fn expand(&self) -> Multivariate<F> {
        let n = self.num_vars;
        self.products
            .iter()
            .fold(Multivariate::new(n, vec![]), |sum, (c, factors)| {
                let product = factors.iter().fold(
                    Multivariate::new(n, vec![(*c, Term::default())]),
                    |acc, factor| acc.mul(&factor.to_monomials()),
                );
                sum.add(&product)
            })
    }

    /// The constant this is, when every factor is a constant.
    pub(crate) fn to_scalar(&self) -> Option<F> {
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
    pub(crate) fn add_constant(&self, c: F) -> Self {
        let mut result = self.clone();
        if !c.is_zero() {
            result.products.push((c, Vec::new()));
        }
        result
    }

    /// Add two polynomials, merging their sums of products.
    pub(crate) fn poly_add(&self, other: &Self) -> Self {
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
            return Self::from_poly(gathered.normalize().into_owned());
        }
        gathered
    }

    /// Subtract two polynomials, merging their sums of products.
    pub(crate) fn poly_sub(&self, other: &Self) -> Self {
        let mut result = self.clone();
        result.add_scaled(other, -F::one());
        result
    }

    /// Multiply by a scalar
    pub(crate) fn poly_mul_scalar(&self, scalar: F) -> Self {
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
    pub(crate) fn poly_mul(&self, other: &Self) -> Self {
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

    /// This polynomial as one [`PolyVariant`], its canonical form for what it is:
    /// - a lone factor is itself, borrowed;
    /// - with no factor, or in no variables, its value as a constant;
    /// - a sum of multilinear extensions (`Shape::MleSum`): one table;
    /// - in one variable: univariate coefficients ([`Self::to_univariate`]);
    /// - otherwise, a true multivariate polynomial (products of tables, multivariate factors,
    ///   mixes): its monomials (`Self::expand`).
    pub(crate) fn normalize(&self) -> Cow<'_, PolyVariant<F>> {
        if let [(coeff, factors)] = self.products.as_slice()
            && coeff.is_one()
            && let [factor] = factors.as_slice()
        {
            return Cow::Borrowed(factor.as_ref());
        }
        Cow::Owned(match self.shape() {
            Shape::Constant(value) => PolyVariant::constant(value, self.num_vars),
            Shape::MleSum { constant, terms } => mle_sum(self.num_vars, constant, &terms),
            Shape::Univariate | Shape::MleProducts | Shape::Mixed if self.num_vars == 1 => {
                PolyVariant::DenseUni(self.to_univariate())
            }
            Shape::Univariate | Shape::MleProducts | Shape::Mixed => {
                PolyVariant::SparseMultivariate(self.expand())
            }
        })
    }

    /// A one-variable polynomial as univariate coefficients: each distinct factor converted
    /// once ([`PolyVariant::to_univariate`]), each product multiplied out once (long ones in
    /// evaluation form, see `DenseUni::sum_of_products`).
    ///
    /// # Panics
    /// Panics unless this polynomial has one variable.
    pub(crate) fn to_univariate(&self) -> DenseUni<F> {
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
    ///   product of degree at most `d` in each variable (`Self::degree_bound`).
    ///
    /// Any other type gives `false`.
    pub(crate) fn conforms_to(&self, typ: &crate::ATyp) -> bool {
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
    /// [`PolyVariant::poly_div`]'s: [`PolyError::DivisionByZero`], or
    /// [`PolyError::Unsupported`] unless both are univariate.
    pub(crate) fn poly_div(&self, other: &Self) -> Result<Self, PolyError> {
        let result = self.normalize().poly_div(&other.normalize())?;
        Ok(VirtualPolynomial::from_poly(result))
    }

    /// The remainder of two univariate polynomials, normalizing both sides first.
    ///
    /// # Errors
    /// As [`Self::poly_div`].
    pub(crate) fn poly_rem(&self, other: &Self) -> Result<Self, PolyError> {
        let result = self.normalize().poly_rem(&other.normalize())?;
        Ok(VirtualPolynomial::from_poly(result))
    }
}

impl<F: Field> VirtualPolynomial<F> {
    /// Appends the transcript encoding of this polynomial as a value of type `typ`, in the
    /// basis the type names: a univariate one (`Uni<F, d>`, or a general one in one variable)
    /// as its `d + 1` coefficients; an `Mle<F, n>` as its `2^n` evaluations; a general one in
    /// more variables as its monomials. Coefficients and evaluations are written dense or
    /// sparse by their values ([`write_basis`]), so storage does not change the bytes.
    ///
    /// # Panics
    /// Panics if the polynomial is not a value of `typ`.
    pub(crate) fn write_bytes_as(&self, typ: &PolyTyp<usize>, out: &mut Vec<u8>) {
        let normalized = self.normalize();
        match *typ {
            PolyTyp::Uni { degree } | PolyTyp::General { vars: 1, degree } => {
                match normalized.kind() {
                    Kind::Uni(Coefficients::Sparse(p)) => {
                        write_basis(out, Table::Sparse(p.terms()), degree + 1)
                    }
                    _ => {
                        let coeffs = normalized.to_univariate();
                        write_basis(out, Table::Dense(coeffs.coeffs()), degree + 1);
                    }
                }
            }
            PolyTyp::Mle { vars } => {
                let len = table_len(vars);
                match normalized.kind() {
                    Kind::Mle(_, table) => write_basis(out, table, len),
                    // A constant (a type's zero or one) stores no table.
                    Kind::Uni(_) | Kind::Multivariate(_) => {
                        let c = normalized
                            .to_scalar()
                            .expect("an Mle value is a table or a constant");
                        let values = if c.is_zero() {
                            Vec::new()
                        } else {
                            vec![c; len]
                        };
                        write_basis(out, Table::Dense(&values), len);
                    }
                }
            }
            PolyTyp::General { .. } => write_monomials(out, &normalized.to_monomials()),
        }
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

#[cfg(test)]
mod tests;
