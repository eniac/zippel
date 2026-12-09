//! Equality on values: the language's `==`.

use super::Value;
use crate::poly::virtual_polynomial::VirtualPolynomial;
use crate::{Backend, Field, Group};
use rayon::prelude::*;

impl<C: Backend> Value<C> {
    /// Reports whether this value is the multiplicative identity.
    ///
    /// A vector is one only if every element is, and `Bool(true)` counts as one
    /// under the 0/1 encoding used when booleans feed arithmetic. Every other
    /// variant, including a constant-one polynomial, answers `false`.
    #[inline]
    pub fn is_one(&self) -> bool {
        match self {
            Value::Index(a) => *a == 1,
            Value::VecIndex(a) => a.iter().all(|a| *a == 1),
            Value::Scalar(a) => a == &C::F::one(),
            Value::VecScalar(a) => a.iter().all(|a| a == &C::F::one()),
            Value::Bool(b) => *b,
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
            | Value::Vec(_)
            | Value::Record(_)
            | Value::Poly(_)
            | Value::Unit => false,
        }
    }

    /// Value equality
    #[inline]
    pub fn equ(a: &Self, other: &Self) -> bool {
        match a {
            Value::Index(x) => match other {
                Value::Index(y) => x == y,
                Value::Scalar(y) => C::F::from_usize(*x) == *y,
                Value::Poly(_) => Value::equ(other, a),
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
                | Value::Bool(_) => panic!("Cannot compare {a} == {other}"),
            },
            Value::Scalar(x) => match other {
                Value::Scalar(y) => x == y,
                Value::Index(y) => *x == C::F::from_usize(*y),
                Value::Poly(_) => Value::equ(other, a),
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
                | Value::Bool(_) => panic!("Cannot compare {a} == {other}"),
            },
            Value::VecIndex(xs) => match other {
                Value::VecIndex(ys) => xs.par_iter().zip(ys.par_iter()).all(|(x, y)| x == y),
                Value::VecScalar(ys) => xs
                    .par_iter()
                    .zip(ys.par_iter())
                    .all(|(x, y)| C::F::from_usize(*x) == *y),
                Value::Vec(ys) => ys
                    .par_iter()
                    .zip(xs.par_iter())
                    .all(|(y, x)| Value::equ(y, &Value::Index(*x))),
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
                | Value::Bool(_) => panic!("Cannot compare {a} == {other}"),
            },
            Value::VecScalar(xs) => match other {
                Value::VecScalar(ys) => xs.par_iter().zip(ys.par_iter()).all(|(x, y)| x == y),
                Value::VecIndex(ys) => xs
                    .par_iter()
                    .zip(ys.par_iter())
                    .all(|(x, y)| *x == C::F::from_usize(*y)),
                Value::Vec(ys) => ys
                    .par_iter()
                    .zip(xs.par_iter())
                    .all(|(y, x)| Value::equ(y, &Value::Scalar(*x))),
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
                | Value::Bool(_) => panic!("Cannot compare {a} == {other}"),
            },
            Value::G1(x) => match other {
                Value::G1(y) => x == y,
                Value::G1Affine(y) => **y == x.to_affine(),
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
                | Value::Bool(_) => panic!("Cannot compare {a} == {other}"),
            },
            Value::G1Affine(x) => match other {
                Value::G1Affine(y) => x == y,
                Value::G1(y) => **x == y.to_affine(),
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
                | Value::Bool(_) => panic!("Cannot compare {a} == {other}"),
            },
            Value::G2(x) => match other {
                Value::G2(y) => x == y,
                Value::G2Affine(y) => **y == x.to_affine(),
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
                | Value::Bool(_) => panic!("Cannot compare {a} == {other}"),
            },
            Value::G2Affine(x) => match other {
                Value::G2Affine(y) => x == y,
                Value::G2(y) => **x == y.to_affine(),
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
                | Value::Bool(_) => panic!("Cannot compare {a} == {other}"),
            },
            Value::GT(x) => match other {
                Value::GT(y) => x == y,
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
                | Value::Bool(_) => panic!("Cannot compare {a} == {other}"),
            },
            Value::VecG1(xs) => match other {
                Value::VecG1(ys) => xs.par_iter().zip(ys.par_iter()).all(|(x, y)| x == y),
                Value::VecG1Affine(ys) => xs
                    .par_iter()
                    .zip(ys.par_iter())
                    .all(|(x, y)| &x.to_affine() == y),
                Value::Vec(ys) => ys
                    .par_iter()
                    .zip(xs.par_iter())
                    .all(|(y, x)| Value::equ(y, &Value::g1(*x))),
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
                | Value::Bool(_) => panic!("Cannot compare {a} == {other}"),
            },
            Value::VecG1Affine(xs) => match other {
                Value::VecG1Affine(ys) => xs == ys,
                Value::VecG1(ys) => ys
                    .par_iter()
                    .zip(xs.par_iter())
                    .all(|(y, x)| &y.to_affine() == x),
                Value::Vec(ys) => ys
                    .par_iter()
                    .zip(xs.par_iter())
                    .all(|(y, x)| Value::equ(y, &Value::g1_affine(*x))),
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
                | Value::Bool(_) => panic!("Cannot compare {a} == {other}"),
            },
            Value::VecG2(xs) => match other {
                Value::VecG2(ys) => xs.par_iter().zip(ys.par_iter()).all(|(x, y)| x == y),
                Value::VecG2Affine(ys) => xs
                    .par_iter()
                    .zip(ys.par_iter())
                    .all(|(x, y)| &x.to_affine() == y),
                Value::Vec(ys) => ys
                    .par_iter()
                    .zip(xs.par_iter())
                    .all(|(y, x)| Value::equ(y, &Value::g2(*x))),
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
                | Value::Bool(_) => panic!("Cannot compare {a} == {other}"),
            },
            Value::VecG2Affine(xs) => match other {
                Value::VecG2Affine(ys) => xs == ys,
                Value::VecG2(ys) => ys
                    .par_iter()
                    .zip(xs.par_iter())
                    .all(|(y, x)| &y.to_affine() == x),
                Value::Vec(ys) => ys
                    .par_iter()
                    .zip(xs.par_iter())
                    .all(|(y, x)| Value::equ(y, &Value::g2_affine(*x))),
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
                | Value::Bool(_) => panic!("Cannot compare {a} == {other}"),
            },
            Value::VecGT(xs) => match other {
                Value::VecGT(ys) => xs.par_iter().zip(ys.par_iter()).all(|(x, y)| x == y),
                Value::Vec(ys) => ys
                    .par_iter()
                    .zip(xs.par_iter())
                    .all(|(y, x)| Value::equ(y, &Value::gt(*x))),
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
                | Value::Bool(_) => panic!("Cannot compare {a} == {other}"),
            },
            Value::Vec(xs) => match other {
                Value::Vec(ys) => xs
                    .par_iter()
                    .zip(ys.par_iter())
                    .all(|(x, y)| Value::equ(x, y)),
                Value::VecIndex(_)
                | Value::VecScalar(_)
                | Value::VecG1(_)
                | Value::VecG2(_)
                | Value::VecGT(_)
                | Value::VecG1Affine(_)
                | Value::VecG2Affine(_) => Value::equ(other, a),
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
                | Value::Bool(_) => panic!("Cannot compare {a} == {other}"),
            },
            Value::Poly(x) => match other {
                Value::Poly(y) => x.same_polynomial(y),
                // A scalar is the constant polynomial, as the type rule for `==` has it.
                Value::Index(_) | Value::Scalar(_) => x.same_polynomial(
                    &VirtualPolynomial::constant(other.into_scalar(), x.num_vars()),
                ),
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
                | Value::Bool(_) => panic!("Cannot compare {a} == {other}"),
            },
            Value::Record(x) => match other {
                Value::Record(y) => {
                    x.len() == y.len()
                        && x.iter()
                            .all(|(field, v)| y.get(field).is_some_and(|w| Value::equ(v, w)))
                }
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
                | Value::Poly(_)
                | Value::Unit
                | Value::Bool(_) => panic!("Cannot compare {a} == {other}"),
            },
            Value::Unit => match other {
                Value::Unit => true,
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
                | Value::Bool(_) => panic!("Cannot compare {a} == {other}"),
            },
            Value::Bool(x) => match other {
                Value::Bool(y) => x == y,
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
                | Value::Unit => panic!("Cannot compare {a} == {other}"),
            },
        }
    }
}
