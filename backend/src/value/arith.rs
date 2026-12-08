//! Arithmetic on values: `+`, `-`, `*`, powers, and the operator traits. Division is in
//! `division`, the language's `==` in `compare`, operators by name and reductions in `reduce`.

use super::{Value, mismatch};
use crate::PolyVariant;
use crate::poly::virtual_polynomial::VirtualPolynomial;
use crate::{Backend, Field, Group, Pairing};
use rayon::prelude::*;
use std::ops::{Add, AddAssign, BitXor, Mul, MulAssign, Sub};

impl<C: Backend> AddAssign for Value<C> {
    fn add_assign(&mut self, other: Self) {
        other.value_add(self);
    }
}

impl<C: Backend> MulAssign for Value<C> {
    fn mul_assign(&mut self, other: Self) {
        other.value_mul(self);
    }
}

impl<C: Backend> Add for Value<C> {
    type Output = Value<C>;

    fn add(self, other: Self) -> Self::Output {
        let mut other = other;
        self.value_add(&mut other);
        other
    }
}

impl<C: Backend> Sub for Value<C> {
    type Output = Value<C>;

    fn sub(self, other: Self) -> Self::Output {
        let mut other = other;
        self.value_sub(&mut other);
        other
    }
}

impl<C: Backend> Mul for Value<C> {
    type Output = Value<C>;

    fn mul(self, other: Self) -> Self::Output {
        let mut other = other;
        self.value_mul(&mut other);
        other
    }
}

impl<C: Backend> BitXor for Value<C> {
    type Output = Value<C>;

    fn bitxor(self, other: Self) -> Self::Output {
        let mut other = other;
        self.value_pow(&mut other);
        other
    }
}

impl<C: Backend> Add for &Value<C> {
    type Output = Value<C>;

    fn add(self, other: Self) -> Self::Output {
        let mut other = other.clone();
        self.value_add(&mut other);
        other
    }
}

impl<C: Backend> Sub for &Value<C> {
    type Output = Value<C>;

    fn sub(self, other: Self) -> Self::Output {
        let mut other = other.clone();
        self.value_sub(&mut other);
        other
    }
}

impl<C: Backend> Mul for &Value<C> {
    type Output = Value<C>;

    fn mul(self, other: Self) -> Self::Output {
        let mut other = other.clone();
        self.value_mul(&mut other);
        other
    }
}

impl<C: Backend> BitXor for &Value<C> {
    type Output = Value<C>;
    fn bitxor(self, other: Self) -> Self::Output {
        let mut other = other.clone();
        self.value_pow(&mut other);
        other
    }
}

impl<C: Backend> Value<C> {
    /// Adds `self` to `other`, storing `self + other` in `other`.
    ///
    /// Every operand pair is listed. `other` re-shapes itself where the pair allows it (an
    /// index becomes a scalar, affine points become projective, a boxed vector becomes a
    /// flat one), and a scalar added to a polynomial adds to its constant term. Vector
    /// pairs add element-wise in parallel.
    ///
    /// # Panics
    /// On any other pair; the type checker rejects them.
    #[inline]
    pub(crate) fn value_add(&self, other: &mut Self) {
        match self {
            Value::Index(a) => match &other {
                Value::Index(_) => *other.to_index_mut() += *a,
                Value::Scalar(_) | Value::Poly(_) => {
                    Value::Scalar(C::F::from_usize(*a)).value_add(other)
                }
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
                | Value::Unit
                | Value::Bool(_) => mismatch("+", self, other),
            },
            Value::Scalar(a) => match &other {
                Value::Index(_) | Value::Scalar(_) => *other.to_scalar_mut() += *a,
                Value::Poly(poly) => *other = Value::poly(poly.add_constant(*a)),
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
                | Value::Unit
                | Value::Bool(_) => mismatch("+", self, other),
            },
            Value::Poly(a) => match &other {
                Value::Poly(b) => *other = Value::poly(a.poly_add(b)),
                Value::Index(_) | Value::Scalar(_) => {
                    *other = Value::poly(a.add_constant(other.into_scalar()))
                }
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
                | Value::Unit
                | Value::Bool(_) => mismatch("+", self, other),
            },
            Value::G1(a) => match &other {
                Value::G1(_) | Value::G1Affine(_) => *other.to_g1_mut() += **a,
                Value::Index(_)
                | Value::Scalar(_)
                | Value::VecIndex(_)
                | Value::VecScalar(_)
                | Value::G2(_)
                | Value::GT(_)
                | Value::VecG1(_)
                | Value::VecG2(_)
                | Value::VecGT(_)
                | Value::G2Affine(_)
                | Value::VecG1Affine(_)
                | Value::VecG2Affine(_)
                | Value::Vec(_)
                | Value::Record(_)
                | Value::Poly(_)
                | Value::Unit
                | Value::Bool(_) => mismatch("+", self, other),
            },
            Value::G1Affine(a) => match &other {
                Value::G1(_) | Value::G1Affine(_) => other.to_g1_mut().add_affine(a),
                Value::Index(_)
                | Value::Scalar(_)
                | Value::VecIndex(_)
                | Value::VecScalar(_)
                | Value::G2(_)
                | Value::GT(_)
                | Value::VecG1(_)
                | Value::VecG2(_)
                | Value::VecGT(_)
                | Value::G2Affine(_)
                | Value::VecG1Affine(_)
                | Value::VecG2Affine(_)
                | Value::Vec(_)
                | Value::Record(_)
                | Value::Poly(_)
                | Value::Unit
                | Value::Bool(_) => mismatch("+", self, other),
            },
            Value::G2(a) => match &other {
                Value::G2(_) | Value::G2Affine(_) => *other.to_g2_mut() += **a,
                Value::Index(_)
                | Value::Scalar(_)
                | Value::VecIndex(_)
                | Value::VecScalar(_)
                | Value::G1(_)
                | Value::GT(_)
                | Value::VecG1(_)
                | Value::VecG2(_)
                | Value::VecGT(_)
                | Value::G1Affine(_)
                | Value::VecG1Affine(_)
                | Value::VecG2Affine(_)
                | Value::Vec(_)
                | Value::Record(_)
                | Value::Poly(_)
                | Value::Unit
                | Value::Bool(_) => mismatch("+", self, other),
            },
            Value::G2Affine(a) => match &other {
                Value::G2(_) | Value::G2Affine(_) => other.to_g2_mut().add_affine(a),
                Value::Index(_)
                | Value::Scalar(_)
                | Value::VecIndex(_)
                | Value::VecScalar(_)
                | Value::G1(_)
                | Value::GT(_)
                | Value::VecG1(_)
                | Value::VecG2(_)
                | Value::VecGT(_)
                | Value::G1Affine(_)
                | Value::VecG1Affine(_)
                | Value::VecG2Affine(_)
                | Value::Vec(_)
                | Value::Record(_)
                | Value::Poly(_)
                | Value::Unit
                | Value::Bool(_) => mismatch("+", self, other),
            },
            Value::GT(a) => match &other {
                Value::GT(_) => other.to_gt_mut().add_affine(a),
                Value::Index(_)
                | Value::Scalar(_)
                | Value::VecIndex(_)
                | Value::VecScalar(_)
                | Value::G1(_)
                | Value::G2(_)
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
                | Value::Bool(_) => mismatch("+", self, other),
            },
            Value::VecIndex(vs) => match &other {
                Value::VecIndex(_) => vs
                    .par_iter()
                    .zip(other.to_vec_index_mut().par_iter_mut())
                    .for_each(|(a, b)| *b += *a),
                Value::VecScalar(_) => vs
                    .par_iter()
                    .zip(other.into_vec_scalar_mut().par_iter_mut())
                    .for_each(|(a, b)| *b += C::F::from_usize(*a)),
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
                | Value::Bool(_) => mismatch("+", self, other),
            },
            Value::VecScalar(vs) => match &other {
                Value::VecIndex(_) | Value::VecScalar(_) => vs
                    .par_iter()
                    .zip(other.into_vec_scalar_mut().par_iter_mut())
                    .for_each(|(a, b)| *b += *a),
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
                | Value::Bool(_) => mismatch("+", self, other),
            },
            Value::VecG1(vs) => match &other {
                Value::VecG1(_) | Value::VecG1Affine(_) | Value::Vec(_) => vs
                    .par_iter()
                    .zip(other.to_vec_g1_mut().par_iter_mut())
                    .for_each(|(a, b)| *b += *a),
                Value::Index(_)
                | Value::Scalar(_)
                | Value::VecIndex(_)
                | Value::VecScalar(_)
                | Value::G1(_)
                | Value::G2(_)
                | Value::GT(_)
                | Value::VecG2(_)
                | Value::VecGT(_)
                | Value::G1Affine(_)
                | Value::G2Affine(_)
                | Value::VecG2Affine(_)
                | Value::Record(_)
                | Value::Poly(_)
                | Value::Unit
                | Value::Bool(_) => mismatch("+", self, other),
            },
            Value::VecG1Affine(vs) => match &other {
                Value::VecG1(_) | Value::VecG1Affine(_) | Value::Vec(_) => vs
                    .par_iter()
                    .zip(other.to_vec_g1_mut().par_iter_mut())
                    .for_each(|(a, b)| b.add_affine(a)),
                Value::Index(_)
                | Value::Scalar(_)
                | Value::VecIndex(_)
                | Value::VecScalar(_)
                | Value::G1(_)
                | Value::G2(_)
                | Value::GT(_)
                | Value::VecG2(_)
                | Value::VecGT(_)
                | Value::G1Affine(_)
                | Value::G2Affine(_)
                | Value::VecG2Affine(_)
                | Value::Record(_)
                | Value::Poly(_)
                | Value::Unit
                | Value::Bool(_) => mismatch("+", self, other),
            },
            Value::VecG2(vs) => match &other {
                Value::VecG2(_) | Value::VecG2Affine(_) | Value::Vec(_) => vs
                    .par_iter()
                    .zip(other.to_vec_g2_mut().par_iter_mut())
                    .for_each(|(a, b)| *b += *a),
                Value::Index(_)
                | Value::Scalar(_)
                | Value::VecIndex(_)
                | Value::VecScalar(_)
                | Value::G1(_)
                | Value::G2(_)
                | Value::GT(_)
                | Value::VecG1(_)
                | Value::VecGT(_)
                | Value::G1Affine(_)
                | Value::G2Affine(_)
                | Value::VecG1Affine(_)
                | Value::Record(_)
                | Value::Poly(_)
                | Value::Unit
                | Value::Bool(_) => mismatch("+", self, other),
            },
            Value::VecG2Affine(vs) => match &other {
                Value::VecG2(_) | Value::VecG2Affine(_) | Value::Vec(_) => vs
                    .par_iter()
                    .zip(other.to_vec_g2_mut().par_iter_mut())
                    .for_each(|(a, b)| b.add_affine(a)),
                Value::Index(_)
                | Value::Scalar(_)
                | Value::VecIndex(_)
                | Value::VecScalar(_)
                | Value::G1(_)
                | Value::G2(_)
                | Value::GT(_)
                | Value::VecG1(_)
                | Value::VecGT(_)
                | Value::G1Affine(_)
                | Value::G2Affine(_)
                | Value::VecG1Affine(_)
                | Value::Record(_)
                | Value::Poly(_)
                | Value::Unit
                | Value::Bool(_) => mismatch("+", self, other),
            },
            Value::VecGT(vs) => match &other {
                Value::VecGT(_) | Value::Vec(_) => vs
                    .par_iter()
                    .zip(other.to_vec_gt_mut().par_iter_mut())
                    .for_each(|(a, b)| b.add_affine(a)),
                Value::Index(_)
                | Value::Scalar(_)
                | Value::VecIndex(_)
                | Value::VecScalar(_)
                | Value::G1(_)
                | Value::G2(_)
                | Value::GT(_)
                | Value::VecG1(_)
                | Value::VecG2(_)
                | Value::G1Affine(_)
                | Value::G2Affine(_)
                | Value::VecG1Affine(_)
                | Value::VecG2Affine(_)
                | Value::Record(_)
                | Value::Poly(_)
                | Value::Unit
                | Value::Bool(_) => mismatch("+", self, other),
            },
            Value::Vec(vs) => match &other {
                Value::Vec(_)
                | Value::VecIndex(_)
                | Value::VecG1(_)
                | Value::VecG2(_)
                | Value::VecGT(_)
                | Value::VecG1Affine(_)
                | Value::VecG2Affine(_) => vs
                    .par_iter()
                    .zip(other.to_vec_mut().par_iter_mut())
                    .for_each(|(a, b)| a.value_add(b)),
                Value::Index(_)
                | Value::Scalar(_)
                | Value::VecScalar(_)
                | Value::G1(_)
                | Value::G2(_)
                | Value::GT(_)
                | Value::G1Affine(_)
                | Value::G2Affine(_)
                | Value::Record(_)
                | Value::Poly(_)
                | Value::Unit
                | Value::Bool(_) => mismatch("+", self, other),
            },
            Value::Record(_) | Value::Unit | Value::Bool(_) => mismatch("+", self, other),
        }
    }

    /// Subtracts `other` from `self`, storing `self - other` back into `other`.
    ///
    /// As with [`Value::value_add`] the destination operand re-shapes itself as
    /// needed (`Index` promotes to `Scalar`, affine points promote to projective),
    /// and a mixed scalar/polynomial pair lifts the scalar to a constant polynomial.
    /// Vector arms subtract element-wise in parallel.
    ///
    /// # Panics
    /// Panics when the operand pair has no subtraction rule: `Record`, `Unit` and
    /// `Bool` receivers, a mismatched variant pair, or a polynomial subtraction that
    /// reports incompatible arities. These are IR invariant violations; user-facing
    /// checks happen during `lang` type inference.
    #[inline]
    pub(crate) fn value_sub(&self, other: &mut Self) {
        match self {
            // An index with an index stays an index; with anything else it is a scalar.
            Value::Index(a) => match &other {
                Value::Index(b) => *other.to_index_mut() = *a - *b,
                Value::Scalar(_)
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
                | Value::Poly(_)
                | Value::Unit
                | Value::Bool(_) => Value::Scalar(C::F::from_usize(*a)).value_sub(other),
            },
            Value::Scalar(a) => match &other {
                Value::Index(b) => {
                    *other = Value::Scalar(C::F::from_usize(*b));
                    *other.to_scalar_mut() = *a - *other.to_scalar_mut();
                }
                Value::Scalar(_) => *other.to_scalar_mut() = *a - *other.to_scalar_mut(),
                Value::Poly(poly) => {
                    *other = Value::poly(
                        VirtualPolynomial::constant(*a, poly.num_vars()).poly_sub(poly),
                    );
                }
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
                | Value::Unit
                | Value::Bool(_) => panic!("Expected scalar, found {}", other),
            },
            // Group subtraction: `other` becomes projective.
            Value::G1Affine(a) => match &other {
                Value::G1(_) | Value::G1Affine(_) => {
                    let y = other.to_g1_mut();
                    *y = -*y;
                    y.add_affine(a);
                }
                Value::Index(_)
                | Value::Scalar(_)
                | Value::VecIndex(_)
                | Value::VecScalar(_)
                | Value::G2(_)
                | Value::GT(_)
                | Value::VecG1(_)
                | Value::VecG2(_)
                | Value::VecGT(_)
                | Value::G2Affine(_)
                | Value::VecG1Affine(_)
                | Value::VecG2Affine(_)
                | Value::Vec(_)
                | Value::Record(_)
                | Value::Poly(_)
                | Value::Unit
                | Value::Bool(_) => mismatch("-", self, other),
            },
            Value::G2Affine(a) => match &other {
                Value::G2(_) | Value::G2Affine(_) => {
                    let y = other.to_g2_mut();
                    *y = -*y;
                    y.add_affine(a);
                }
                Value::Index(_)
                | Value::Scalar(_)
                | Value::VecIndex(_)
                | Value::VecScalar(_)
                | Value::G1(_)
                | Value::GT(_)
                | Value::VecG1(_)
                | Value::VecG2(_)
                | Value::VecGT(_)
                | Value::G1Affine(_)
                | Value::VecG1Affine(_)
                | Value::VecG2Affine(_)
                | Value::Vec(_)
                | Value::Record(_)
                | Value::Poly(_)
                | Value::Unit
                | Value::Bool(_) => mismatch("-", self, other),
            },
            Value::G1(a) => match &other {
                Value::G1(_) | Value::G1Affine(_) => {
                    let y = other.to_g1_mut();
                    *y = **a - *y;
                }
                Value::Index(_)
                | Value::Scalar(_)
                | Value::VecIndex(_)
                | Value::VecScalar(_)
                | Value::G2(_)
                | Value::GT(_)
                | Value::VecG1(_)
                | Value::VecG2(_)
                | Value::VecGT(_)
                | Value::G2Affine(_)
                | Value::VecG1Affine(_)
                | Value::VecG2Affine(_)
                | Value::Vec(_)
                | Value::Record(_)
                | Value::Poly(_)
                | Value::Unit
                | Value::Bool(_) => mismatch("-", self, other),
            },
            Value::G2(a) => match &other {
                Value::G2(_) | Value::G2Affine(_) => {
                    let y = other.to_g2_mut();
                    *y = **a - *y;
                }
                Value::Index(_)
                | Value::Scalar(_)
                | Value::VecIndex(_)
                | Value::VecScalar(_)
                | Value::G1(_)
                | Value::GT(_)
                | Value::VecG1(_)
                | Value::VecG2(_)
                | Value::VecGT(_)
                | Value::G1Affine(_)
                | Value::VecG1Affine(_)
                | Value::VecG2Affine(_)
                | Value::Vec(_)
                | Value::Record(_)
                | Value::Poly(_)
                | Value::Unit
                | Value::Bool(_) => mismatch("-", self, other),
            },
            Value::GT(a) => match &other {
                Value::GT(_) => {
                    let y = other.to_gt_mut();
                    *y = -*y;
                    y.add_affine(a);
                }
                Value::Index(_)
                | Value::Scalar(_)
                | Value::VecIndex(_)
                | Value::VecScalar(_)
                | Value::G1(_)
                | Value::G2(_)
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
                | Value::Bool(_) => mismatch("-", self, other),
            },
            // The same but for vectors (scalars)
            Value::VecIndex(vs) => match &other {
                Value::VecIndex(_) => vs
                    .par_iter()
                    .zip(other.to_vec_index_mut().par_iter_mut())
                    .for_each(|(a, b)| *b = *a - *b),
                Value::VecScalar(_) => vs
                    .par_iter()
                    .zip(other.into_vec_scalar_mut().par_iter_mut())
                    .for_each(|(a, b)| *b = C::F::from_usize(*a) - *b),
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
                | Value::Bool(_) => panic!("Expected vec index, found {}", other),
            },
            Value::VecScalar(vs) => match &other {
                Value::VecIndex(_) => vs
                    .par_iter()
                    .zip(other.into_vec_scalar_mut().par_iter_mut())
                    .for_each(|(a, b)| *b = *a - *b),
                Value::VecScalar(_) => vs
                    .par_iter()
                    .zip(other.into_vec_scalar_mut().par_iter_mut())
                    .for_each(|(a, b)| *b = *a - *b),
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
                | Value::Bool(_) => panic!("Expected vec scalar, found {}", other),
            },
            Value::VecG1Affine(vs) => match &other {
                Value::VecG1(_) | Value::VecG1Affine(_) | Value::Vec(_) => vs
                    .par_iter()
                    .zip(other.to_vec_g1_mut().par_iter_mut())
                    .for_each(|(a, b)| {
                        *b = -*b;
                        b.add_affine(a);
                    }),
                Value::Index(_)
                | Value::Scalar(_)
                | Value::VecIndex(_)
                | Value::VecScalar(_)
                | Value::G1(_)
                | Value::G2(_)
                | Value::GT(_)
                | Value::VecG2(_)
                | Value::VecGT(_)
                | Value::G1Affine(_)
                | Value::G2Affine(_)
                | Value::VecG2Affine(_)
                | Value::Record(_)
                | Value::Poly(_)
                | Value::Unit
                | Value::Bool(_) => mismatch("-", self, other),
            },
            Value::VecG2Affine(vs) => match &other {
                Value::VecG2(_) | Value::VecG2Affine(_) | Value::Vec(_) => vs
                    .par_iter()
                    .zip(other.to_vec_g2_mut().par_iter_mut())
                    .for_each(|(a, b)| {
                        *b = -*b;
                        b.add_affine(a);
                    }),
                Value::Index(_)
                | Value::Scalar(_)
                | Value::VecIndex(_)
                | Value::VecScalar(_)
                | Value::G1(_)
                | Value::G2(_)
                | Value::GT(_)
                | Value::VecG1(_)
                | Value::VecGT(_)
                | Value::G1Affine(_)
                | Value::G2Affine(_)
                | Value::VecG1Affine(_)
                | Value::Record(_)
                | Value::Poly(_)
                | Value::Unit
                | Value::Bool(_) => mismatch("-", self, other),
            },
            Value::VecG1(vs) => match &other {
                Value::VecG1(_) | Value::VecG1Affine(_) | Value::Vec(_) => vs
                    .par_iter()
                    .zip(other.to_vec_g1_mut().par_iter_mut())
                    .for_each(|(a, b)| *b = *a - *b),
                Value::Index(_)
                | Value::Scalar(_)
                | Value::VecIndex(_)
                | Value::VecScalar(_)
                | Value::G1(_)
                | Value::G2(_)
                | Value::GT(_)
                | Value::VecG2(_)
                | Value::VecGT(_)
                | Value::G1Affine(_)
                | Value::G2Affine(_)
                | Value::VecG2Affine(_)
                | Value::Record(_)
                | Value::Poly(_)
                | Value::Unit
                | Value::Bool(_) => mismatch("-", self, other),
            },
            Value::VecG2(vs) => match &other {
                Value::VecG2(_) | Value::VecG2Affine(_) | Value::Vec(_) => vs
                    .par_iter()
                    .zip(other.to_vec_g2_mut().par_iter_mut())
                    .for_each(|(a, b)| *b = *a - *b),
                Value::Index(_)
                | Value::Scalar(_)
                | Value::VecIndex(_)
                | Value::VecScalar(_)
                | Value::G1(_)
                | Value::G2(_)
                | Value::GT(_)
                | Value::VecG1(_)
                | Value::VecGT(_)
                | Value::G1Affine(_)
                | Value::G2Affine(_)
                | Value::VecG1Affine(_)
                | Value::Record(_)
                | Value::Poly(_)
                | Value::Unit
                | Value::Bool(_) => mismatch("-", self, other),
            },
            Value::VecGT(vs) => match &other {
                Value::VecGT(_) | Value::Vec(_) => vs
                    .par_iter()
                    .zip(other.to_vec_gt_mut().par_iter_mut())
                    .for_each(|(a, b)| {
                        *b = -*b;
                        b.add_affine(a);
                    }),
                Value::Index(_)
                | Value::Scalar(_)
                | Value::VecIndex(_)
                | Value::VecScalar(_)
                | Value::G1(_)
                | Value::G2(_)
                | Value::GT(_)
                | Value::VecG1(_)
                | Value::VecG2(_)
                | Value::G1Affine(_)
                | Value::G2Affine(_)
                | Value::VecG1Affine(_)
                | Value::VecG2Affine(_)
                | Value::Record(_)
                | Value::Poly(_)
                | Value::Unit
                | Value::Bool(_) => mismatch("-", self, other),
            },
            Value::Vec(vs) => match &other {
                Value::Vec(_)
                | Value::VecIndex(_)
                | Value::VecG1(_)
                | Value::VecG2(_)
                | Value::VecGT(_)
                | Value::VecG1Affine(_)
                | Value::VecG2Affine(_) => vs
                    .par_iter()
                    .zip(other.to_vec_mut().par_iter_mut())
                    .for_each(|(a, b)| a.value_sub(b)),
                Value::Index(_)
                | Value::Scalar(_)
                | Value::VecScalar(_)
                | Value::G1(_)
                | Value::G2(_)
                | Value::GT(_)
                | Value::G1Affine(_)
                | Value::G2Affine(_)
                | Value::Record(_)
                | Value::Poly(_)
                | Value::Unit
                | Value::Bool(_) => mismatch("-", self, other),
            },
            Value::Poly(a) => match &other {
                Value::Poly(b) => {
                    *other = Value::poly(a.poly_sub(b));
                }
                Value::Scalar(_) | Value::Index(_) => {
                    *other = Value::poly(a.add_constant(-other.into_scalar()));
                }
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
                | Value::Unit
                | Value::Bool(_) => panic!("Expected polynomial or scalar, found {}", other),
            },
            Value::Record(_) => {
                panic!("Cannot subtract records")
            }
            Value::Unit => panic!("Cannot subtract Unit"),
            Value::Bool(_) => panic!("Cannot subtract Bool"),
        }
    }

    /// Value multiplication, saves result in other
    #[inline]
    pub(crate) fn value_mul(&self, other: &mut Self) {
        match self {
            Value::Poly(a) => match &other {
                Value::Poly(b) => {
                    *other = Value::poly(a.poly_mul(b));
                }
                Value::Scalar(_) | Value::Index(_) => {
                    *other = Value::poly(a.poly_mul_scalar(other.into_scalar()));
                }
                // Typing's `c * Vec<A>`: each element times the polynomial.
                Value::VecIndex(_) | Value::VecScalar(_) | Value::Vec(_) => {
                    *other = Value::map_elements(self, other, Value::value_mul);
                }
                Value::G1(_)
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
                | Value::Unit
                | Value::Bool(_) => mismatch("*", self, other),
            },
            // An index with indices stays an index; with anything else it is a scalar.
            Value::Index(a) => match &other {
                Value::Index(_) => *other.to_index_mut() *= *a,
                Value::VecIndex(_) => other
                    .to_vec_index_mut()
                    .par_iter_mut()
                    .for_each(|b| *b *= *a),
                Value::Vec(_) => other
                    .to_vec_mut()
                    .par_iter_mut()
                    .for_each(|b| self.value_mul(b)),
                Value::Scalar(_)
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
                | Value::Record(_)
                | Value::Poly(_)
                | Value::Unit
                | Value::Bool(_) => Value::Scalar(C::F::from_usize(*a)).value_mul(other),
            },
            Value::Record(_) => {
                panic!("Cannot multiply records")
            }
            Value::Scalar(a) => match &other {
                // Scalar * index, cast index to Scalar
                Value::Index(b) => {
                    let mut value = C::F::from_usize(*b);
                    value *= *a;
                    *other = Value::Scalar(value);
                }
                // Scalar * Scalar = Scalar
                Value::Scalar(_) => *other.to_scalar_mut() *= *a,
                // Index * groups
                Value::G1(_) | Value::G1Affine(_) => {
                    let group = other.to_g1_mut();
                    *group *= *a;
                }
                Value::G2(_) | Value::G2Affine(_) => {
                    let group = other.to_g2_mut();
                    *group *= *a;
                }
                Value::GT(_) => {
                    let group = other.to_gt_mut();
                    *group *= *a;
                }
                // Scalar * Vector
                Value::VecIndex(_) | Value::VecScalar(_) => other
                    .into_vec_scalar_mut()
                    .par_iter_mut()
                    .for_each(|b| *b *= *a),
                Value::VecG1(_) | Value::VecG1Affine(_) => {
                    other.to_vec_g1_mut().par_iter_mut().for_each(|b| *b *= *a)
                }
                Value::VecG2(_) | Value::VecG2Affine(_) => {
                    other.to_vec_g2_mut().par_iter_mut().for_each(|b| *b *= *a)
                }
                Value::VecGT(_) => other.to_vec_gt_mut().par_iter_mut().for_each(|b| *b *= *a),
                Value::Vec(_) => other
                    .to_vec_mut()
                    .par_iter_mut()
                    .for_each(|b| self.value_mul(b)),
                Value::Poly(poly) => {
                    *other = Value::poly(poly.poly_mul_scalar(*a));
                }
                Value::Record(_) => {
                    panic!("Cannot multiply Scalar and Record")
                }
                Value::Unit => panic!("Cannot multiply Scalar and Unit"),
                Value::Bool(_) => panic!("Cannot multiply Scalar and Bool"),
            },
            Value::G1(a) => match &other {
                // G1 * scalar multiplication
                Value::Scalar(_) | Value::Index(_) => {
                    let mut group = a.batch_mul(&[other.into_scalar()]);
                    *other = Value::g1_affine(group.remove(0));
                }
                // G1 * Vec<Index/Scalar> = VecG1Affine (broadcast scalar mul)
                Value::VecIndex(_) | Value::VecScalar(_) => {
                    let vr = other.into_vec_scalar_mut();
                    *other = Value::vec_g1_affine(a.batch_mul(vr));
                }
                // G1 * G2 = GT (pairing)
                Value::G2(b) => *other = Value::GT(<C::P as Pairing>::pairing(a, b).into()),
                Value::G2Affine(b) => {
                    *other = Value::GT(<C::P as Pairing>::pairing(a, &(**b).into()).into())
                }
                // G1 * VecG2 = VecGT (broadcast pairing)
                Value::VecG2(b) => {
                    let g1_vec = vec![**a; b.len()];
                    *other = Value::vec_gt(<C::P as Pairing>::pairings(&g1_vec, b))
                }
                Value::VecG2Affine(b) => {
                    let g2: Vec<_> = b.iter().map(|b| (*b).into()).collect();
                    let g1_vec = vec![**a; g2.len()];
                    *other = Value::vec_gt(<C::P as Pairing>::pairings(&g1_vec, &g2))
                }
                // G1 * Vec<T> = Vec<T'> (broadcast)
                Value::Vec(_) => other
                    .to_vec_mut()
                    .par_iter_mut()
                    .for_each(|b| self.value_mul(b)),
                Value::G1(_)
                | Value::GT(_)
                | Value::VecG1(_)
                | Value::VecGT(_)
                | Value::G1Affine(_)
                | Value::VecG1Affine(_)
                | Value::Record(_)
                | Value::Poly(_)
                | Value::Unit
                | Value::Bool(_) => panic!("Cannot multiply G1 and {}", other),
            },
            Value::G2(a) => match &other {
                // G2 * scalar multiplication
                Value::Scalar(_) | Value::Index(_) => {
                    let mut group = a.batch_mul(&[other.into_scalar()]);
                    *other = Value::g2_affine(group.remove(0));
                }
                // G2 * Vec<Index/Scalar> = VecG2Affine (broadcast scalar mul)
                Value::VecIndex(_) | Value::VecScalar(_) => {
                    let vr = other.into_vec_scalar_mut();
                    *other = Value::vec_g2_affine(a.batch_mul(vr));
                }
                // G2 * G1 = GT (pairing)
                Value::G1(b) => *other = Value::GT(<C::P as Pairing>::pairing(b, a).into()),
                Value::G1Affine(b) => {
                    *other = Value::GT(<C::P as Pairing>::pairing(&(**b).into(), a).into())
                }
                // G2 * VecG1 = VecGT (broadcast pairing)
                Value::VecG1(b) => {
                    let g2_vec = vec![**a; b.len()];
                    *other = Value::vec_gt(<C::P as Pairing>::pairings(b, &g2_vec))
                }
                Value::VecG1Affine(b) => {
                    let g1: Vec<_> = b.iter().map(|b| (*b).into()).collect();
                    let g2_vec = vec![**a; g1.len()];
                    *other = Value::vec_gt(<C::P as Pairing>::pairings(&g1, &g2_vec))
                }
                // G2 * Vec<T> = Vec<T'> (broadcast)
                Value::Vec(_) => other
                    .to_vec_mut()
                    .par_iter_mut()
                    .for_each(|b| self.value_mul(b)),
                Value::G2(_)
                | Value::GT(_)
                | Value::VecG2(_)
                | Value::VecGT(_)
                | Value::G2Affine(_)
                | Value::VecG2Affine(_)
                | Value::Record(_)
                | Value::Poly(_)
                | Value::Unit
                | Value::Bool(_) => panic!("Cannot multiply G2 and {}", other),
            },
            Value::G1Affine(a) => Self::value_mul(&Value::g1((**a).into()), other),
            Value::G2Affine(a) => Self::value_mul(&Value::g2((**a).into()), other),
            Value::GT(a) => match &other {
                // GT * scalar multiplication
                Value::Scalar(_) | Value::Index(_) => {
                    let vr = vec![*other.to_scalar_mut()];
                    let mut group = a.batch_mul(&vr);
                    *other = Value::GT(group.remove(0).into());
                }
                // GT * Vec<Index>
                Value::VecIndex(_) | Value::VecScalar(_) => {
                    let vr = other.into_vec_scalar_mut();
                    *other = Value::vec_gt(a.batch_mul(vr))
                }
                // GT * Vec<T>
                Value::Vec(_) => other
                    .to_vec_mut()
                    .par_iter_mut()
                    .for_each(|b| self.value_mul(b)),
                Value::G1(_)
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
                | Value::Bool(_) => panic!("Expected scalar, found {}", other),
            },
            Value::VecIndex(v) => match &other {
                // Vec<Index> * Index
                Value::Index(i) => {
                    *other = Value::VecIndex(v.par_iter().map(|a| *a * *i).collect())
                }
                // Vec<Index> * Scalar
                Value::Scalar(_) => {
                    *other = Value::vec_scalar(
                        std::iter::repeat_n(other.into_scalar(), v.len()).collect::<Vec<_>>(),
                    );
                    v.par_iter()
                        .zip(other.into_vec_scalar_mut().par_iter_mut())
                        .for_each(|(a, b)| *b *= C::F::from_usize(*a))
                }
                // Vec<index> * Group1
                Value::G1(_) | Value::G1Affine(_) => {
                    *other = Value::vec_g1_affine(
                        other.to_g1_mut().batch_mul(
                            &v.par_iter()
                                .map(|a| C::F::from_usize(*a))
                                .collect::<Vec<_>>(),
                        ),
                    )
                }
                // Vec<index> * G2
                Value::G2(_) | Value::G2Affine(_) => {
                    *other = Value::vec_g2_affine(
                        other.to_g2_mut().batch_mul(
                            &v.par_iter()
                                .map(|a| C::F::from_usize(*a))
                                .collect::<Vec<_>>(),
                        ),
                    )
                }
                // Vec<index> * GT
                Value::GT(g) => {
                    *other = Value::vec_gt(
                        g.batch_mul(
                            &v.par_iter()
                                .map(|a| C::F::from_usize(*a))
                                .collect::<Vec<_>>(),
                        ),
                    )
                }
                // Vec<Index> * Vec<Index> = Vec<Index>
                Value::VecIndex(_) => v
                    .par_iter()
                    .zip(other.to_vec_index_mut().par_iter_mut())
                    .for_each(|(a, b)| *b *= *a),
                // Vec<Index> * Vec<Scalar> = Vec<Scalar>
                Value::VecScalar(_) => v
                    .par_iter()
                    .zip(other.into_vec_scalar_mut().par_iter_mut())
                    .for_each(|(a, b)| *b *= C::F::from_usize(*a)),
                // Vec<Index> * Vec<Group1> = Vec<Group1>
                Value::VecG1(_) | Value::VecG1Affine(_) => v
                    .par_iter()
                    .zip(other.to_vec_g1_mut().par_iter_mut())
                    .for_each(|(a, b)| *b *= C::F::from_usize(*a)),
                // Vec<Index> * Vec<G2> = Vec<G2>
                Value::VecG2(_) | Value::VecG2Affine(_) => v
                    .par_iter()
                    .zip(other.to_vec_g2_mut().par_iter_mut())
                    .for_each(|(a, b)| *b *= C::F::from_usize(*a)),
                // Vec<Index> * Vec<GT> = Vec<GT>
                Value::VecGT(_) => v
                    .par_iter()
                    .zip(other.to_vec_gt_mut().par_iter_mut())
                    .for_each(|(a, b)| *b *= C::F::from_usize(*a)),
                // Vec<Index> * Vec<T>
                Value::Vec(_) => v
                    .par_iter()
                    .zip(other.to_vec_mut().par_iter_mut())
                    .for_each(|(a, b)| Value::Index(*a).value_mul(b)),
                // Typing's `Vec<A> * c`: each element times the polynomial.
                Value::Poly(_) => *other = Value::map_elements(self, other, Value::value_mul),
                Value::Record(_) => {
                    panic!("Cannot multiply Vec<Index> and Record")
                }
                Value::Unit => panic!("Cannot multiply Vec<Index> and Unit"),
                Value::Bool(_) => panic!("Cannot multiply Vec<Index> and Bool"),
            },
            Value::VecScalar(v) => match &other {
                // Vec<Scalar> * Index
                Value::Index(_) | Value::Scalar(_) => {
                    *other = Value::vec_scalar(
                        std::iter::repeat_n(other.into_scalar(), v.len()).collect::<Vec<_>>(),
                    );
                    v.par_iter()
                        .zip(other.into_vec_scalar_mut().par_iter_mut())
                        .for_each(|(a, b)| *b *= a)
                }
                // Vec<Scalar> * Group1, the point projective or affine
                Value::G1(_) | Value::G1Affine(_) => {
                    *other = Value::vec_g1_affine(other.to_g1_mut().batch_mul(v));
                }
                // Vec<Scalar> * G2, the point projective or affine
                Value::G2(_) | Value::G2Affine(_) => {
                    *other = Value::vec_g2_affine(other.to_g2_mut().batch_mul(v));
                }
                // Vec<index> * GT
                Value::GT(g) => *other = Value::vec_gt(g.batch_mul(v)),
                // Vec<Scalar> * Vec<Scalar> = Vec<Scalar>
                Value::VecIndex(_) => v
                    .par_iter()
                    .zip(other.into_vec_scalar_mut().par_iter_mut())
                    .for_each(|(a, b)| *b *= *a),
                // Vec<Scalar> * Vec<Scalar> = Vec<Scalar>
                Value::VecScalar(_) => v
                    .par_iter()
                    .zip(other.into_vec_scalar_mut().par_iter_mut())
                    .for_each(|(a, b)| *b *= *a),
                // Vec<Scalar> * Vec<Group1> = Vec<Group1>
                Value::VecG1(_) | Value::VecG1Affine(_) => v
                    .par_iter()
                    .zip(other.to_vec_g1_mut().par_iter_mut())
                    .for_each(|(a, b)| *b *= *a),
                // Vec<Scalar> * Vec<G2> = Vec<G2>
                Value::VecG2(_) | Value::VecG2Affine(_) => v
                    .par_iter()
                    .zip(other.to_vec_g2_mut().par_iter_mut())
                    .for_each(|(a, b)| *b *= *a),
                // Vec<Scalar> * Vec<GT> = Vec<GT>
                Value::VecGT(_) => v
                    .par_iter()
                    .zip(other.to_vec_gt_mut().par_iter_mut())
                    .for_each(|(a, b)| *b *= *a),
                // Vec<Scalar> * Vec<T>
                Value::Vec(_) => v
                    .par_iter()
                    .zip(other.to_vec_mut().par_iter_mut())
                    .for_each(|(a, b)| Value::Scalar(*a).value_mul(b)),
                // Typing's `Vec<A> * c`: each element times the polynomial.
                Value::Poly(_) => *other = Value::map_elements(self, other, Value::value_mul),
                Value::Record(_) | Value::Unit | Value::Bool(_) => mismatch("*", self, other),
            },
            Value::VecG1(v) => match &other {
                // Vec<Group1> * scalar multiplication
                Value::Index(_) | Value::Scalar(_) => {
                    let a = other.into_scalar();
                    *other = Value::vec_g1(
                        v.par_iter()
                            .map(|g| {
                                let mut gm = *g;
                                gm *= a;
                                gm
                            })
                            .collect(),
                    );
                }
                // Vec<Group1> * Vec<Index>
                Value::VecIndex(_) | Value::VecScalar(_) => {
                    let vl = &*other.into_vec_scalar_mut();
                    let mut vr = v.to_vec();
                    vl.par_iter()
                        .zip(vr.par_iter_mut())
                        .for_each(|(a, b)| *b *= *a);
                    *other = Value::vec_g1(vr);
                }
                // VecG1 * G2 = VecGT (broadcast pairing)
                Value::G2(b) => {
                    let g2_vec = vec![**b; v.len()];
                    *other = Value::vec_gt(<C::P as Pairing>::pairings(v, &g2_vec))
                }
                Value::G2Affine(b) => {
                    let g2_vec = vec![(**b).into(); v.len()];
                    *other = Value::vec_gt(<C::P as Pairing>::pairings(v, &g2_vec))
                }
                // VecG1 * VecG2 = VecGT (element-wise pairing)
                Value::VecG2(b) => *other = Value::vec_gt(<C::P as Pairing>::pairings(v, b)),
                Value::VecG2Affine(b) => {
                    let g2: Vec<_> = b.iter().map(|b| (*b).into()).collect();
                    *other = Value::vec_gt(<C::P as Pairing>::pairings(v, &g2))
                }
                // Vec<Group1> * Vec<T>
                Value::Vec(_) => v
                    .par_iter()
                    .zip(other.to_vec_mut().par_iter_mut())
                    .for_each(|(a, b)| Value::g1(*a).value_mul(b)),
                Value::G1(_)
                | Value::GT(_)
                | Value::VecG1(_)
                | Value::VecGT(_)
                | Value::G1Affine(_)
                | Value::VecG1Affine(_)
                | Value::Record(_)
                | Value::Poly(_)
                | Value::Unit
                | Value::Bool(_) => panic!("Cannot multiply VecG1 and {}", other),
            },
            Value::VecG2(v) => match &other {
                // Vec<G2> * scalar multiplication
                Value::Index(_) | Value::Scalar(_) => {
                    let a = other.into_scalar();
                    *other = Value::vec_g2(
                        v.par_iter()
                            .map(|g| {
                                let mut gm = *g;
                                gm *= a;
                                gm
                            })
                            .collect(),
                    );
                }
                // Vec<G2> * Vec<Index>
                Value::VecIndex(_) | Value::VecScalar(_) => {
                    let vl = &*other.into_vec_scalar_mut();
                    let mut vr = v.to_vec();
                    vl.par_iter()
                        .zip(vr.par_iter_mut())
                        .for_each(|(a, b)| *b *= *a);
                    *other = Value::vec_g2(vr);
                }
                // VecG2 * G1 = VecGT (broadcast pairing)
                Value::G1(b) => {
                    let g1_vec = vec![**b; v.len()];
                    *other = Value::vec_gt(<C::P as Pairing>::pairings(&g1_vec, v))
                }
                Value::G1Affine(b) => {
                    let g1_vec = vec![(**b).into(); v.len()];
                    *other = Value::vec_gt(<C::P as Pairing>::pairings(&g1_vec, v))
                }
                // VecG2 * VecG1 = VecGT (element-wise pairing)
                Value::VecG1(b) => *other = Value::vec_gt(<C::P as Pairing>::pairings(b, v)),
                Value::VecG1Affine(b) => {
                    let g1: Vec<_> = b.iter().map(|b| (*b).into()).collect();
                    *other = Value::vec_gt(<C::P as Pairing>::pairings(&g1, v))
                }
                // Vec<G2> * Vec<T>
                Value::Vec(_) => v
                    .par_iter()
                    .zip(other.to_vec_mut().par_iter_mut())
                    .for_each(|(a, b)| Value::g2(*a).value_mul(b)),
                Value::G2(_)
                | Value::GT(_)
                | Value::VecG2(_)
                | Value::VecGT(_)
                | Value::G2Affine(_)
                | Value::VecG2Affine(_)
                | Value::Record(_)
                | Value::Poly(_)
                | Value::Unit
                | Value::Bool(_) => panic!("Cannot multiply VecG2 and {}", other),
            },
            Value::VecG1Affine(v) => Self::value_mul(
                &Value::vec_g1(v.par_iter().map(|a| (*a).into()).collect()),
                other,
            ),
            Value::VecG2Affine(v) => Self::value_mul(
                &Value::vec_g2(v.par_iter().map(|a| (*a).into()).collect()),
                other,
            ),
            Value::VecGT(v) => match &other {
                // Vec<GT> * scalar multiplication
                Value::Scalar(_) | Value::Index(_) => {
                    let a = other.into_scalar();
                    *other = Value::vec_gt(
                        v.par_iter()
                            .map(|g| {
                                let mut gm = *g;
                                gm *= a;
                                gm
                            })
                            .collect(),
                    );
                }
                // GT * Vec<Index>
                Value::VecIndex(_) | Value::VecScalar(_) => {
                    // TODO: There has to be a better way to do this...
                    let vl = &*other.into_vec_scalar_mut();
                    let mut vr = v.to_vec();
                    vl.par_iter()
                        .zip(vr.par_iter_mut())
                        .for_each(|(a, b)| *b *= *a);
                    *other = Value::vec_gt(vr);
                }
                // Vec<GT> * Vec<T>
                Value::Vec(_) => v
                    .par_iter()
                    .zip(other.to_vec_mut().par_iter_mut())
                    .for_each(|(a, b)| Value::gt(*a).value_mul(b)),
                Value::G1(_)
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
                | Value::Bool(_) => panic!("Expected scalar, found {}", other),
            },
            Value::Vec(v) => match &other {
                Value::Vec(_)
                | Value::VecIndex(_)
                | Value::VecScalar(_)
                | Value::VecG1(_)
                | Value::VecG2(_)
                | Value::VecGT(_)
                | Value::VecG1Affine(_)
                | Value::VecG2Affine(_) => v
                    .par_iter()
                    .zip(other.to_vec_mut().par_iter_mut())
                    .for_each(|(a, b)| a.value_mul(b)),
                // Typing's `Vec<A> * c`: each element times `c`.
                Value::Index(_)
                | Value::Scalar(_)
                | Value::G1(_)
                | Value::G2(_)
                | Value::GT(_)
                | Value::G1Affine(_)
                | Value::G2Affine(_)
                | Value::Poly(_) => *other = Value::map_elements(self, other, Value::value_mul),
                Value::Record(_) | Value::Unit | Value::Bool(_) => mismatch("*", self, other),
            },
            Value::Unit => panic!("Cannot multiply Unit"),
            // && is multiplication in the GB encoding (Bool values are 0/1)
            Value::Bool(a) => match &other {
                Value::Bool(b) => *other = Value::Bool(*a && *b),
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
                | Value::Poly(_)
                | Value::Unit => panic!("Cannot multiply Bool and {}", other),
            },
        }
    }

    /// Value exponentiation, saves result in other
    pub(crate) fn value_pow(&self, other: &mut Self) {
        #[inline]
        fn pow64(mut base: usize, mut exp: usize) -> usize {
            let mut acc = 1usize;
            while exp > 0 {
                if exp % 2 == 1 {
                    acc *= base;
                }
                exp /= 2;
                if exp > 0 {
                    base *= base;
                }
            }
            acc
        }
        // A vector against anything, or anything against a vector, is element by element,
        // in operand order.
        match self {
            Value::Index(a) => match &other {
                Value::Index(i) => *other.to_index_mut() = pow64(*a, *i),
                Value::VecIndex(_)
                | Value::VecScalar(_)
                | Value::VecG1(_)
                | Value::VecG2(_)
                | Value::VecGT(_)
                | Value::VecG1Affine(_)
                | Value::VecG2Affine(_)
                | Value::Vec(_) => *other = Value::map_elements(self, other, Value::value_pow),
                Value::Scalar(_)
                | Value::G1(_)
                | Value::G2(_)
                | Value::GT(_)
                | Value::G1Affine(_)
                | Value::G2Affine(_)
                | Value::Record(_)
                | Value::Poly(_)
                | Value::Unit
                | Value::Bool(_) => mismatch("^", self, other),
            },
            Value::Scalar(a) => match &other {
                Value::Index(i) => *other = Value::Scalar(a.pow(*i as u64)),
                Value::VecIndex(_)
                | Value::VecScalar(_)
                | Value::VecG1(_)
                | Value::VecG2(_)
                | Value::VecGT(_)
                | Value::VecG1Affine(_)
                | Value::VecG2Affine(_)
                | Value::Vec(_) => *other = Value::map_elements(self, other, Value::value_pow),
                Value::Scalar(_)
                | Value::G1(_)
                | Value::G2(_)
                | Value::GT(_)
                | Value::G1Affine(_)
                | Value::G2Affine(_)
                | Value::Record(_)
                | Value::Poly(_)
                | Value::Unit
                | Value::Bool(_) => mismatch("^", self, other),
            },
            Value::VecIndex(vs) => match &other {
                Value::Index(i) => {
                    let mut vs = vs.clone();
                    vs.to_mut().par_iter_mut().for_each(|v| *v = pow64(*v, *i));
                    *other = Value::VecIndex(vs);
                }
                Value::Scalar(_)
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
                | Value::Poly(_) => *other = Value::map_elements(self, other, Value::value_pow),
                Value::Record(_) | Value::Unit | Value::Bool(_) => mismatch("^", self, other),
            },
            Value::VecScalar(vs) => match &other {
                Value::Index(i) => {
                    let mut vs = vs.to_vec();
                    vs.par_iter_mut().for_each(|v| *v = v.pow(*i as u64));
                    *other = Value::vec_scalar(vs);
                }
                Value::Scalar(_)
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
                | Value::Poly(_) => *other = Value::map_elements(self, other, Value::value_pow),
                Value::Record(_) | Value::Unit | Value::Bool(_) => mismatch("^", self, other),
            },
            // A univariate polynomial ^ Index
            Value::Poly(p) => match &other {
                Value::Index(i) => {
                    let power = p.to_univariate().pow(*i as u64);
                    *other =
                        Value::poly(VirtualPolynomial::from_poly(PolyVariant::DenseUni(power)));
                }
                Value::VecIndex(_)
                | Value::VecScalar(_)
                | Value::VecG1(_)
                | Value::VecG2(_)
                | Value::VecGT(_)
                | Value::VecG1Affine(_)
                | Value::VecG2Affine(_)
                | Value::Vec(_) => *other = Value::map_elements(self, other, Value::value_pow),
                Value::Scalar(_)
                | Value::G1(_)
                | Value::G2(_)
                | Value::GT(_)
                | Value::G1Affine(_)
                | Value::G2Affine(_)
                | Value::Record(_)
                | Value::Poly(_)
                | Value::Unit
                | Value::Bool(_) => mismatch("^", self, other),
            },
            Value::VecG1(_)
            | Value::VecG2(_)
            | Value::VecGT(_)
            | Value::VecG1Affine(_)
            | Value::VecG2Affine(_)
            | Value::Vec(_) => match &other {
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
                | Value::Poly(_) => *other = Value::map_elements(self, other, Value::value_pow),
                Value::Record(_) | Value::Unit | Value::Bool(_) => mismatch("^", self, other),
            },
            Value::G1(_)
            | Value::G2(_)
            | Value::GT(_)
            | Value::G1Affine(_)
            | Value::G2Affine(_) => match &other {
                Value::VecIndex(_)
                | Value::VecScalar(_)
                | Value::VecG1(_)
                | Value::VecG2(_)
                | Value::VecGT(_)
                | Value::VecG1Affine(_)
                | Value::VecG2Affine(_)
                | Value::Vec(_) => *other = Value::map_elements(self, other, Value::value_pow),
                Value::Index(_)
                | Value::Scalar(_)
                | Value::G1(_)
                | Value::G2(_)
                | Value::GT(_)
                | Value::G1Affine(_)
                | Value::G2Affine(_)
                | Value::Record(_)
                | Value::Poly(_)
                | Value::Unit
                | Value::Bool(_) => mismatch("^", self, other),
            },
            Value::Record(_) | Value::Unit | Value::Bool(_) => mismatch("^", self, other),
        }
    }
}
