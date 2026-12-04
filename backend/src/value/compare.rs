//! Equality on values: the language's `==`.

use super::Value;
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
            _ => false,
        }
    }

    /// Value equality
    #[inline]
    pub fn equ(a: &Self, other: &Self) -> bool {
        match (a, other) {
            (Value::Index(a), Value::Index(b)) => *a == *b,
            (Value::Scalar(a), Value::Scalar(b)) => a == b,
            (Value::Scalar(a), Value::Index(b)) => *a == C::F::from_usize(*b),
            (Value::Index(a), Value::Scalar(b)) => C::F::from_usize(*a) == *b,
            (Value::VecIndex(a), Value::VecIndex(b)) => {
                a.par_iter().zip(b.par_iter()).all(|(a, b)| *a == *b)
            }
            (Value::VecScalar(a), Value::VecScalar(b)) => {
                a.par_iter().zip(b.par_iter()).all(|(a, b)| *a == *b)
            }
            (Value::VecIndex(a), Value::VecScalar(b)) => a
                .par_iter()
                .zip(b.par_iter())
                .all(|(a, b)| C::F::from_usize(*a) == *b),
            (Value::VecScalar(a), Value::VecIndex(b)) => a
                .par_iter()
                .zip(b.par_iter())
                .all(|(a, b)| C::F::from_usize(*b) == *a),
            (Value::G1(a), Value::G1(b)) => a == b,
            (Value::G2(a), Value::G2(b)) => a == b,
            (Value::GT(a), Value::GT(b)) => a == b,
            (Value::G1Affine(a), Value::G1(b)) | (Value::G1(b), Value::G1Affine(a)) => {
                **a == b.normalize()
            }
            (Value::G2Affine(a), Value::G2(b)) | (Value::G2(b), Value::G2Affine(a)) => {
                **a == b.normalize()
            }
            (Value::VecG1(a), Value::VecG1(b)) => {
                a.par_iter().zip(b.par_iter()).all(|(a, b)| a == b)
            }
            (Value::VecG2(a), Value::VecG2(b)) => {
                a.par_iter().zip(b.par_iter()).all(|(a, b)| a == b)
            }
            (Value::VecGT(a), Value::VecGT(b)) => {
                a.par_iter().zip(b.par_iter()).all(|(a, b)| a == b)
            }
            (Value::VecG1(a), Value::VecG1Affine(b)) | (Value::VecG1Affine(b), Value::VecG1(a)) => {
                a.par_iter()
                    .zip(b.par_iter())
                    .all(|(a, b)| &a.normalize() == b)
            }
            (Value::VecG2(a), Value::VecG2Affine(b)) | (Value::VecG2Affine(b), Value::VecG2(a)) => {
                a.par_iter()
                    .zip(b.par_iter())
                    .all(|(a, b)| &a.normalize() == b)
            }
            (Value::Vec(a), Value::Vec(b)) => a
                .par_iter()
                .zip(b.par_iter())
                .all(|(a, b)| Value::equ(a, b)),
            (Value::Vec(a), Value::VecScalar(b)) | (Value::VecScalar(b), Value::Vec(a)) => a
                .par_iter()
                .zip(b.par_iter())
                .all(|(a, b)| Value::equ(a, &Value::Scalar(*b))),
            (Value::Vec(a), Value::VecIndex(b)) | (Value::VecIndex(b), Value::Vec(a)) => a
                .par_iter()
                .zip(b.par_iter())
                .all(|(a, b)| Value::equ(a, &Value::Index(*b))),
            (Value::Vec(a), Value::VecG1(b)) | (Value::VecG1(b), Value::Vec(a)) => a
                .par_iter()
                .zip(b.par_iter())
                .all(|(a, b)| Value::equ(a, &Value::g1(*b))),
            (Value::Vec(a), Value::VecG2(b)) | (Value::VecG2(b), Value::Vec(a)) => a
                .par_iter()
                .zip(b.par_iter())
                .all(|(a, b)| Value::equ(a, &Value::g2(*b))),
            (Value::Vec(a), Value::VecGT(b)) | (Value::VecGT(b), Value::Vec(a)) => a
                .par_iter()
                .zip(b.par_iter())
                .all(|(a, b)| Value::equ(a, &Value::gt(*b))),
            (Value::Vec(a), Value::VecG1Affine(b)) | (Value::VecG1Affine(b), Value::Vec(a)) => a
                .par_iter()
                .zip(b.par_iter())
                .all(|(a, b)| Value::equ(a, &Value::g1_affine(*b))),
            (Value::Vec(a), Value::VecG2Affine(b)) | (Value::VecG2Affine(b), Value::Vec(a)) => a
                .par_iter()
                .zip(b.par_iter())
                .all(|(a, b)| Value::equ(a, &Value::g2_affine(*b))),
            (Value::G1Affine(a), Value::G1Affine(b)) => a == b,
            (Value::G2Affine(a), Value::G2Affine(b)) => a == b,
            (Value::VecG1Affine(a), Value::VecG1Affine(b)) => a == b,
            (Value::VecG2Affine(a), Value::VecG2Affine(b)) => a == b,
            (Value::Poly(a), Value::Poly(b)) => a
                .same_polynomial(b)
                .unwrap_or_else(|e| panic!("cannot decide whether {a} == {b}: {e}")),
            (Value::Record(a), Value::Record(b)) => {
                a.len() == b.len()
                    && a.iter()
                        .all(|(field, x)| b.get(field).is_some_and(|y| Value::equ(x, y)))
            }
            (Value::Unit, Value::Unit) => true,
            (Value::Bool(a), Value::Bool(b)) => a == b,
            (a, b) => panic!("Cannot compare {} == {}", a, b),
        }
    }
}
