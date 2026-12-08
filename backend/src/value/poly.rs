//! Polynomial operations on values: evaluation, coefficients and MLE encodings,
//! interpolation and FFTs.

use super::Value;
use crate::poly::variant::{DenseUni, dense_sum};
use crate::poly::virtual_polynomial::{Shape, VirtualPolynomial};
use crate::{ATyp, Backend, DivisionByZero, Field};
use lang::typ::CRange;
use lang::typ::PolyTyp;
use std::ops::Range;
use std::sync::Arc;

/// The scalars of a vector of scalars or indices, borrowed when they are stored as a flat
/// scalar vector.
pub(super) fn value_scalars<C: Backend>(v: &Value<C>) -> std::borrow::Cow<'_, [C::F]> {
    match v {
        Value::VecScalar(xs) => std::borrow::Cow::Borrowed(xs),
        Value::VecIndex(xs) => xs.iter().map(|i| C::F::from_usize(*i)).collect(),
        // A vector of scalars held element by element, as a harness may pass one.
        Value::Vec(xs) => xs
            .iter()
            .map(|x| match x {
                Value::Scalar(f) => *f,
                Value::Index(i) => C::F::from_usize(*i),
                Value::VecIndex(_)
                | Value::VecScalar(_)
                | Value::G1(_)
                | Value::G2(_)
                | Value::GT(_)
                | Value::VecG1(_)
                | Value::VecG2(_)
                | Value::VecGT(_)
                | Value::G1Affine(_)
                | Value::G2Affine(_)
                | Value::VecG1Affine(_)
                | Value::VecG2Affine(_)
                | Value::Vec(_)
                | Value::Record(_)
                | Value::Poly(_)
                | Value::Unit
                | Value::Bool(_) => panic!("Expected scalar vector, found {v}"),
            })
            .collect(),
        Value::Index(_)
        | Value::Scalar(_)
        | Value::G1(_)
        | Value::G2(_)
        | Value::GT(_)
        | Value::VecG1(_)
        | Value::VecG2(_)
        | Value::VecGT(_)
        | Value::G1Affine(_)
        | Value::G2Affine(_)
        | Value::VecG1Affine(_)
        | Value::VecG2Affine(_)
        | Value::Record(_)
        | Value::Poly(_)
        | Value::Unit
        | Value::Bool(_) => panic!("Expected scalar vector, found {}", v),
    }
}

/// `ceil(log2(n))`, and 0 for `n <= 1` (as `ark_std::log2`).
fn ilog2_ceil(n: usize) -> u32 {
    n.next_power_of_two().trailing_zeros()
}

/// The scalars of a vector of scalars or indices, moved out when `v` is a flat scalar vector
/// and their only owner.
fn value_into_scalar_vec<C: Backend>(v: Value<C>) -> Vec<C::F> {
    match v {
        Value::VecScalar(xs) => xs.into_vec(),
        other @ (Value::Index(_)
        | Value::Scalar(_)
        | Value::VecIndex(_)
        | Value::G1(_)
        | Value::G2(_)
        | Value::GT(_)
        | Value::VecG1(_)
        | Value::VecG2(_)
        | Value::VecGT(_)
        | Value::G1Affine(_)
        | Value::G2Affine(_)
        | Value::VecG1Affine(_)
        | Value::VecG2Affine(_)
        | Value::Vec(_)
        | Value::Record(_)
        | Value::Poly(_)
        | Value::Unit
        | Value::Bool(_)) => value_scalars::<C>(&other).into_owned(),
    }
}

/// Whether `points` are the FFT domain of their length: the powers of a
/// primitive `points.len()`-th root of unity, in order.
fn are_fft_domain_points<C: Backend>(points: &[C::F]) -> bool {
    let n = points.len();
    let Some(root) = n
        .is_power_of_two()
        .then(|| C::F::two_adic_root(n.trailing_zeros()))
        .flatten()
    else {
        return false;
    };
    let mut x = C::F::one();
    points.iter().all(|p| {
        let matches = *p == x;
        x *= root;
        matches
    })
}

impl<C: Backend> Value<C> {
    /// Evaluates `self` at the point `other` and returns the result.
    ///
    /// A `VecScalar`/`VecIndex` receiver is first lifted into a univariate
    /// polynomial via [`Value::value_poly`], because a `Uni` value is often still
    /// carried as its bare coefficient vector at runtime; anything else goes
    /// straight to [`Value::eval`].
    ///
    /// # Panics
    /// Panics if `self` is neither a polynomial nor a coefficient vector, or if
    /// `other` is not a valid point shape; see [`Value::eval`].
    #[inline]
    pub fn value_eval(self, other: Self) -> Self {
        let mut other = other;
        Value::Poly(self.into_owned_poly()).eval(&mut other);
        other
    }

    /// The polynomial `self` with every variable outside `free_range` fixed to the next
    /// value of `fixed` (the variables before the range, then those after it): the
    /// language's `eval<free_range>(self, fixed)`. The free variables keep the polynomial's
    /// encoding, as its type says.
    ///
    /// # Panics
    /// Panics if `self` is not a polynomial or coefficient vector, if `fixed` is not a
    /// scalar vector, if `free_range` steps by more than one, or if the shapes disagree.
    #[inline]
    pub fn value_eval_selected(self, free_range: &CRange, fixed: &Self) -> Self {
        let poly = self.into_owned_poly();
        assert_eq!(
            free_range.step(),
            1,
            "a selected evaluation's range is contiguous"
        );
        let free = free_range.start()..free_range.end();
        Value::poly(
            poly.restrict(free.clone(), &value_scalars::<C>(fixed))
                .unwrap_or_else(|e| panic!("selected evaluation over {free:?} failed: {e:?}")),
        )
    }

    /// `self` summed over every Boolean assignment to the variables outside `keep`, as a
    /// polynomial in the kept ones (see [`VirtualPolynomial::sum_over_hypercube`] for its
    /// encoding).
    ///
    /// # Panics
    /// Panics if `self` is not a polynomial or coefficient vector, or unless `keep` lies
    /// inside its variables.
    #[inline]
    pub fn value_sum_over_hypercube(self, keep: Range<usize>) -> Self {
        Value::poly(self.into_owned_poly().sum_over_hypercube(keep))
    }

    /// The polynomial this value is: itself, or a coefficient vector as a univariate one.
    ///
    /// # Panics
    /// Panics if this is neither.
    fn into_owned_poly(self) -> Arc<VirtualPolynomial<C::F>> {
        match self {
            Value::Poly(poly) => poly,
            Value::VecScalar(_) | Value::VecIndex(_) => match self.value_poly_owned() {
                Value::Poly(poly) => poly,
                Value::Index(_)
                | Value::Scalar(_)
                | Value::VecIndex(_)
                | Value::VecScalar(_)
                | Value::G1(_)
                | Value::G2(_)
                | Value::GT(_)
                | Value::VecG1(_)
                | Value::VecG2(_)
                | Value::VecGT(_)
                | Value::G1Affine(_)
                | Value::G2Affine(_)
                | Value::VecG1Affine(_)
                | Value::VecG2Affine(_)
                | Value::Vec(_)
                | Value::Record(_)
                | Value::Unit
                | Value::Bool(_) => unreachable!("a coefficient vector lifts to a polynomial"),
            },
            other @ (Value::Index(_)
            | Value::Scalar(_)
            | Value::G1(_)
            | Value::G2(_)
            | Value::GT(_)
            | Value::VecG1(_)
            | Value::VecG2(_)
            | Value::VecGT(_)
            | Value::G1Affine(_)
            | Value::G2Affine(_)
            | Value::VecG1Affine(_)
            | Value::VecG2Affine(_)
            | Value::Vec(_)
            | Value::Record(_)
            | Value::Unit
            | Value::Bool(_)) => panic!("expected a polynomial, found {other}"),
        }
    }

    /// Evaluates the polynomial `self` at the point held in `other`, storing the
    /// result back into `other`: a scalar at a full point (or at a scalar, for a
    /// one-variable polynomial), else the polynomial in its remaining variables.
    ///
    /// # Panics
    /// Panics if `self` is not a `Value::Poly`, if `other` is not a scalar, index or
    /// vector of them, or if the point has more coordinates than `self` has variables.
    #[inline]
    pub fn eval(self, other: &mut Self) {
        let Value::Poly(poly) = &self else {
            panic!("Cannot eval if not poly or index")
        };
        let point: Vec<C::F> = match other {
            Value::Scalar(x) => vec![*x],
            Value::Index(i) => vec![C::F::from_usize(*i)],
            Value::VecIndex(_)
            | Value::VecScalar(_)
            | Value::G1(_)
            | Value::G2(_)
            | Value::GT(_)
            | Value::VecG1(_)
            | Value::VecG2(_)
            | Value::VecGT(_)
            | Value::G1Affine(_)
            | Value::G2Affine(_)
            | Value::VecG1Affine(_)
            | Value::VecG2Affine(_)
            | Value::Vec(_)
            | Value::Record(_)
            | Value::Poly(_)
            | Value::Unit
            | Value::Bool(_) => value_scalars::<C>(other).into_owned(),
        };
        *other = if point.len() == poly.num_vars() {
            Value::Scalar(poly.evaluate(&point).expect("a full point evaluates"))
        } else {
            Value::poly(
                poly.restrict(point.len()..poly.num_vars(), &point)
                    .unwrap_or_else(|e| panic!("evaluation at a prefix failed: {e:?}")),
            )
        };
    }

    /// `coef` at the operand's declared type `typ`, in the shape the type promises:
    /// - `Uni(m)`: the `m + 1` coefficients ([`DenseUni`] stores none past the leading one, so
    ///   they are zero-padded; more is a bound violation and panics);
    /// - `Mle(n)`: the `2^n` evaluations (a constant, such as a type's zero or a product with
    ///   zero, stores none, so it gives `2^n` copies of itself; another length panics).
    ///
    /// A value already stored as its coefficient vector is read as such.
    ///
    /// # Panics
    /// Panics as above, and for any other type (typing allows `coef` on `Uni` and `Mle`
    /// only).
    pub fn value_coef(&self, typ: &ATyp) -> Self {
        let coeffs = match *typ {
            ATyp::Poly(PolyTyp::Uni { degree: m }) => {
                let mut coeffs = match self {
                    Value::Poly(p) => p.to_univariate().into_coeffs(),
                    Value::Index(_)
                    | Value::Scalar(_)
                    | Value::VecIndex(_)
                    | Value::VecScalar(_)
                    | Value::G1(_)
                    | Value::G2(_)
                    | Value::GT(_)
                    | Value::VecG1(_)
                    | Value::VecG2(_)
                    | Value::VecGT(_)
                    | Value::G1Affine(_)
                    | Value::G2Affine(_)
                    | Value::VecG1Affine(_)
                    | Value::VecG2Affine(_)
                    | Value::Vec(_)
                    | Value::Record(_)
                    | Value::Unit
                    | Value::Bool(_) => value_scalars::<C>(self).into_owned(),
                };
                assert!(
                    coeffs.len() <= m + 1,
                    "coef: actual univariate coefficient count {} exceeds declared Uni({m}) bound of {}",
                    coeffs.len(),
                    m + 1
                );
                coeffs.resize(m + 1, C::F::zero());
                coeffs
            }
            ATyp::Poly(PolyTyp::Mle { vars: n }) => {
                let len = typ.physical_len();
                let table = match self {
                    Value::Poly(p) => match p.shape() {
                        // A constant (a type's zero or one, `p * 0`) stores no table.
                        Shape::Constant(value) => vec![value; len],
                        Shape::MleSum { constant, terms } => dense_sum(n, constant, &terms),
                        Shape::Univariate | Shape::MleProducts | Shape::Mixed => {
                            panic!("coef: an Mle({n}) value is a sum of multilinear extensions")
                        }
                    },
                    Value::Index(_)
                    | Value::Scalar(_)
                    | Value::VecIndex(_)
                    | Value::VecScalar(_)
                    | Value::G1(_)
                    | Value::G2(_)
                    | Value::GT(_)
                    | Value::VecG1(_)
                    | Value::VecG2(_)
                    | Value::VecGT(_)
                    | Value::G1Affine(_)
                    | Value::G2Affine(_)
                    | Value::VecG1Affine(_)
                    | Value::VecG2Affine(_)
                    | Value::Vec(_)
                    | Value::Record(_)
                    | Value::Unit
                    | Value::Bool(_) => value_scalars::<C>(self).into_owned(),
                };
                assert_eq!(table.len(), len, "coef: an Mle({n}) has 2^{n} evaluations");
                table
            }
            ATyp::Base(_) | ATyp::Vec(..) | ATyp::Record(_) | ATyp::Poly(_) => {
                panic!("coef of a {typ}: typing allows it on Uni and Mle only")
            }
        };
        Value::vec_scalar(coeffs)
    }

    /// Lifts a scalar or index vector into a univariate polynomial by reading it as
    /// a coefficient list.
    ///
    /// This is the explicit `poly([...])` coercion; the type system has no implicit
    /// vector-to-polynomial conversion.
    ///
    /// # Panics
    /// Panics if this value is not a scalar or index vector.
    pub fn value_poly(&self) -> Self {
        self.clone().value_poly_owned()
    }

    /// [`Self::value_poly`] consuming the vector: when this is its only owner,
    /// it becomes the coefficients without a copy.
    ///
    /// # Panics
    /// As [`Self::value_poly`].
    pub fn value_poly_owned(self) -> Self {
        match self {
            Value::VecScalar(v) => Value::poly(VirtualPolynomial::univariate(v.into_vec())),
            Value::VecIndex(v) => {
                let coeffs = v.iter().map(|i| C::F::from_usize(*i)).collect();
                Value::poly(VirtualPolynomial::univariate(coeffs))
            }
            Value::Index(_)
            | Value::Scalar(_)
            | Value::G1(_)
            | Value::G2(_)
            | Value::GT(_)
            | Value::VecG1(_)
            | Value::VecG2(_)
            | Value::VecGT(_)
            | Value::G1Affine(_)
            | Value::G2Affine(_)
            | Value::VecG1Affine(_)
            | Value::VecG2Affine(_)
            | Value::Vec(_)
            | Value::Record(_)
            | Value::Poly(_)
            | Value::Unit
            | Value::Bool(_) => panic!("Expected vec scalar, found {}", self),
        }
    }

    /// Lifts a scalar or index vector into a multilinear extension by reading it as
    /// the evaluation table over the Boolean hypercube.
    ///
    /// This is the explicit `mle([...])` coercion; the arity is `ilog2_ceil(len)`.
    ///
    /// # Panics
    /// Panics if this value is not a scalar or index vector, or if its length is not a power
    /// of two (which the `Op::Mle` typing rule rules out).
    pub fn value_mle(&self) -> Self {
        self.clone().value_mle_owned()
    }

    /// [`Self::value_mle`] consuming the vector: when this is its only owner, it becomes
    /// the table without a copy.
    ///
    /// # Panics
    /// As [`Self::value_mle`].
    pub fn value_mle_owned(self) -> Self {
        let table = value_into_scalar_vec::<C>(self);
        let num_vars = ilog2_ceil(table.len()) as usize;
        Value::poly(VirtualPolynomial::dense_mle(num_vars, table))
    }

    /// Interpolates the univariate polynomial through the evaluations held in
    /// `self`.
    ///
    /// With no `points` the evaluations are assumed to lie on the FFT evaluation
    /// domain and an inverse FFT is used. With explicit `points` the domain is
    /// checked first: FFT-domain points still take the inverse FFT path, while
    /// arbitrary points fall back to general interpolation.
    ///
    /// # Errors
    /// [`DivisionByZero`] if two of the `points` are equal.
    ///
    /// # Panics
    /// Panics if the evaluations are empty, if `points` and evaluations have
    /// different lengths, or if either operand is not a scalar/index vector.
    pub fn value_interpolate(&self, points: Option<&Self>) -> Result<Self, DivisionByZero> {
        self.clone().value_interpolate_owned(points)
    }

    /// [`Self::value_interpolate`] consuming the evaluations: when this is
    /// their only owner, they become the coefficients in place.
    ///
    /// # Errors
    /// As [`Self::value_interpolate`].
    ///
    /// # Panics
    /// As [`Self::value_interpolate`].
    pub fn value_interpolate_owned(self, points: Option<&Self>) -> Result<Self, DivisionByZero> {
        let evals = value_into_scalar_vec::<C>(self);
        assert!(
            !evals.is_empty(),
            "interpolate expects non-empty evaluations"
        );

        match points {
            None => {
                let mut coeffs = evals;
                C::F::ifft(&mut coeffs);
                Ok(Value::poly(VirtualPolynomial::univariate(coeffs)))
            }
            Some(points) => {
                let xs = value_scalars::<C>(points);
                assert_eq!(
                    xs.len(),
                    evals.len(),
                    "interpolate expects points and evaluations with same length"
                );

                let coeffs = if are_fft_domain_points::<C>(&xs) {
                    let mut coeffs = evals;
                    C::F::ifft(&mut coeffs);
                    coeffs
                } else {
                    DenseUni::interpolate(&xs, &evals)?.into_coeffs()
                };
                Ok(Value::poly(VirtualPolynomial::univariate(coeffs)))
            }
        }
    }

    /// The language's `eval(p)`: a `Uni(m)` polynomial's values over the FFT domain of size
    /// `m + 1`, by a forward FFT of its coefficients zero-padded to `m + 1` ([`DenseUni`] stores
    /// none past the leading one).
    ///
    /// # Panics
    /// Panics if `typ` is not a `Uni` type, or as [`Self::value_coef`].
    pub fn value_fft(&self, typ: &ATyp) -> Self {
        assert!(
            matches!(typ, ATyp::Poly(PolyTyp::Uni { .. })),
            "an FFT evaluates a univariate polynomial, not a {typ}"
        );
        let mut coeffs = value_into_scalar_vec::<C>(self.value_coef(typ));
        C::F::fft(&mut coeffs);
        Value::vec_scalar(coeffs)
    }
}
