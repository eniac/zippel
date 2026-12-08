//! Division on values: `/` and `%` on indices, scalars, vectors and polynomials.

use super::{Value, mismatch};
use crate::algebra::batch_inverse;
use crate::poly::variant::PolyError;
use crate::{Backend, DivisionByZero, Field, Group};
use rayon::prelude::*;
use std::sync::Arc;

/// `a / b` on indices.
fn index_div(a: usize, b: usize) -> Result<usize, DivisionByZero> {
    a.checked_div(b).ok_or(DivisionByZero)
}

/// `a % b` on indices.
fn index_rem(a: usize, b: usize) -> Result<usize, DivisionByZero> {
    a.checked_rem(b).ok_or(DivisionByZero)
}

/// `f⁻¹`.
fn scalar_inverse<F: Field>(f: &F) -> Result<F, DivisionByZero> {
    f.inverse().ok_or(DivisionByZero)
}

/// The result (quotient or remainder) of a polynomial division. A zero divisor is a
/// [`DivisionByZero`]; any other failure is an operand the type checker rules out.
fn poly_quotient<T>(quotient: Result<T, PolyError>) -> Result<T, DivisionByZero> {
    match quotient {
        Ok(q) => Ok(q),
        Err(PolyError::DivisionByZero) => Err(DivisionByZero),
        Err(e) => panic!("Polynomial division failed: {e}"),
    }
}

/// `b := a / b`.
///
/// # Errors
/// [`DivisionByZero`] if `b` is zero; `b` is then unchanged.
fn div<F: Field>(a: &F, b: &mut F) -> Result<(), DivisionByZero> {
    *b = *a * b.inverse().ok_or(DivisionByZero)?;
    Ok(())
}

impl<C: Backend> Value<C> {
    /// Value division, saves result in other
    ///
    /// # Errors
    /// [`DivisionByZero`] if a divisor (`other`, or an entry of it) is zero.
    #[inline]
    pub(crate) fn value_div(&self, other: &mut Self) -> Result<(), DivisionByZero> {
        match self {
            // An index with indices stays an index; with anything else it is a scalar.
            Value::Index(a) => match &other {
                Value::Index(b) => *other = Value::Index(index_div(*a, *b)?),
                Value::VecIndex(_) => {
                    other.to_vec_index_mut().par_iter_mut().try_for_each(|b| {
                        *b = index_div(*a, *b)?;
                        Ok(())
                    })?
                }
                Value::Vec(_) => other
                    .to_vec_mut()
                    .par_iter_mut()
                    .try_for_each(|b| self.value_div(b))?,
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
                | Value::Bool(_) => Value::Scalar(C::F::from_usize(*a)).value_div(other)?,
            },
            Value::Scalar(a) => match &other {
                // Scalar / index, cast index to Scalar
                Value::Index(b) => {
                    let mut quotient = C::F::from_usize(*b);
                    div(a, &mut quotient)?;
                    *other = Value::Scalar(quotient);
                }
                // Scalar / Scalar = Scalar
                Value::Scalar(_) => div(a, other.to_scalar_mut())?,
                // Scalar / Poly
                Value::Poly(poly) => {
                    // Can only divide by constant polynomial
                    let mut poly_scalar = poly
                        .to_scalar()
                        .expect("Cannot divide by non-constant polynomial");
                    div(a, &mut poly_scalar)?;
                    *other = Value::Scalar(poly_scalar);
                }
                // Scalar / Vector
                Value::VecIndex(_) | Value::VecScalar(_) => other
                    .into_vec_scalar_mut()
                    .par_iter_mut()
                    .try_for_each(|b| div(a, b))?,
                Value::Vec(_) => other
                    .to_vec_mut()
                    .par_iter_mut()
                    .try_for_each(|b| self.value_div(b))?,
                Value::Record(_) => {
                    panic!("Cannot divide Scalar and Record")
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
                | Value::Unit
                | Value::Bool(_) => panic!("Expected scalar, found {}", other),
            },
            Value::G1(a) => match &other {
                // Group1 / scalar
                Value::Scalar(_) | Value::Index(_) => {
                    let f = scalar_inverse(&other.into_scalar())?;
                    let mut g = **a;
                    g *= f;
                    *other = Value::g1(g);
                }
                // Group1 / Vec<Index>
                Value::VecIndex(_) | Value::VecScalar(_) => {
                    let vr = other.into_vec_scalar_mut();
                    batch_inverse(vr)?;
                    *other = Value::vec_g1_affine(a.batch_mul(vr));
                }
                Value::Vec(_) => other
                    .to_vec_mut()
                    .par_iter_mut()
                    .try_for_each(|b| self.value_div(b))?,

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
            Value::G2(a) => match &other {
                // G2 / scalar
                Value::Scalar(_) | Value::Index(_) => {
                    let f = scalar_inverse(&other.into_scalar())?;
                    let mut g = **a;
                    g *= f;
                    *other = Value::G2(Arc::new(g));
                }
                // G2 / Vec<Index>
                Value::VecIndex(_) | Value::VecScalar(_) => {
                    let vr = other.into_vec_scalar_mut();
                    batch_inverse(vr)?;
                    *other = Value::vec_g2_affine(a.batch_mul(vr));
                }
                Value::Vec(_) => other
                    .to_vec_mut()
                    .par_iter_mut()
                    .try_for_each(|b| self.value_div(b))?,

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
            Value::G1Affine(a) => Self::value_div(&Value::g1((**a).into()), other)?,
            Value::G2Affine(a) => Self::value_div(&Value::g2((**a).into()), other)?,
            Value::GT(a) => match &other {
                // GT / scalar
                Value::Scalar(_) | Value::Index(_) => {
                    let f = scalar_inverse(&other.into_scalar())?;
                    let mut g = **a;
                    g *= f;
                    *other = Value::GT(Arc::new(g));
                }
                // GT / Vec<Index>
                Value::VecIndex(_) | Value::VecScalar(_) => {
                    let vr = other.into_vec_scalar_mut();
                    batch_inverse(vr)?;
                    *other = Value::vec_gt(a.batch_mul(vr));
                }
                Value::Vec(_) => other
                    .to_vec_mut()
                    .par_iter_mut()
                    .try_for_each(|b| self.value_div(b))?,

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
                // Vec<Index> / Index
                Value::Index(i) => {
                    let quotients = v
                        .par_iter()
                        .map(|a| index_div(*a, *i))
                        .collect::<Result<Vec<_>, _>>()?;
                    *other = Value::VecIndex(quotients.into());
                }
                // Vec<Index> / Scalar
                Value::Scalar(_) => {
                    *other = Value::vec_scalar(
                        std::iter::repeat_n(other.into_scalar(), v.len()).collect::<Vec<_>>(),
                    );
                    v.par_iter()
                        .zip(other.into_vec_scalar_mut().par_iter_mut())
                        .try_for_each(|(a, b)| div(&C::F::from_usize(*a), b))?;
                }
                // Vec<Index> / Vec<Index> = Vec<Index>
                Value::VecIndex(_) => v
                    .par_iter()
                    .zip(other.to_vec_index_mut().par_iter_mut())
                    .try_for_each(|(a, b)| {
                        *b = index_div(*a, *b)?;
                        Ok(())
                    })?,
                // Vec<Index> / Vec<Scalar> = Vec<Scalar>
                Value::VecScalar(_) => v
                    .par_iter()
                    .zip(other.into_vec_scalar_mut().par_iter_mut())
                    .try_for_each(|(a, b)| div(&C::F::from_usize(*a), b))?,
                // Vec<Index> / Vec<T>
                Value::Vec(_) => v
                    .par_iter()
                    .zip(other.to_vec_mut().par_iter_mut())
                    .try_for_each(|(a, b)| Value::Index(*a).value_div(b))?,
                // Typing's `Vec<A> / c`: each element over the polynomial.
                Value::Poly(_) => *other = Value::zip_elements(self, other, Value::value_div)?,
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
                | Value::Bool(_) => panic!("Expected vec index, found {}", other),
            },
            Value::VecScalar(v) => match &other {
                // Vec<Scalar> / Index
                Value::Index(_) | Value::Scalar(_) => {
                    let f_inv = scalar_inverse(&other.into_scalar())?;
                    let mut vr = vec![f_inv; v.len()];
                    v.par_iter()
                        .zip(vr.par_iter_mut())
                        .for_each(|(a, b)| *b *= *a);
                    *other = Value::vec_scalar(vr);
                }
                // Vec<Scalar> / Vec<Index or Scalar> = Vec<Scalar>
                Value::VecIndex(_) | Value::VecScalar(_) => {
                    let vr = other.into_vec_scalar_mut();
                    batch_inverse(vr)?;
                    v.par_iter()
                        .zip(vr.par_iter_mut())
                        .for_each(|(a, b)| *b *= *a);
                }
                // Vec<Scalar> / Vec<T>
                Value::Vec(_) => v
                    .par_iter()
                    .zip(other.to_vec_mut().par_iter_mut())
                    .try_for_each(|(a, b)| Value::Scalar(*a).value_div(b))?,
                // Typing's `Vec<A> / c`: each element over the polynomial.
                Value::Poly(_) => *other = Value::zip_elements(self, other, Value::value_div)?,
                Value::Record(_) => {
                    panic!("Cannot divide Vec<Scalar> and Record")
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
                | Value::Unit
                | Value::Bool(_) => panic!("Expected vec index, found {}", other),
            },
            Value::VecG1(v) => match &other {
                // Vec<G1> / scalar
                Value::Index(_) | Value::Scalar(_) => {
                    let f_inv = scalar_inverse(&other.into_scalar())?;
                    *other = Value::vec_g1(
                        v.par_iter()
                            .map(|g| {
                                let mut gm = *g;
                                gm *= f_inv;
                                gm
                            })
                            .collect(),
                    );
                }
                // Vec<G1> / Vec<Index>
                Value::VecIndex(_) | Value::VecScalar(_) => {
                    // TODO: There has to be a better way to do this...
                    let vl = other.into_vec_scalar_mut();
                    batch_inverse(vl)?;
                    let mut vr = v.to_vec();
                    (*vl)
                        .par_iter()
                        .zip(vr.par_iter_mut())
                        .for_each(|(a, b)| *b *= *a);
                    *other = Value::vec_g1(vr);
                }
                // Vec<G1> / Vec<T>
                Value::Vec(_) => v
                    .par_iter()
                    .zip(other.to_vec_mut().par_iter_mut())
                    .try_for_each(|(a, b)| Value::g1(*a).value_div(b))?,
                Value::Record(_) => {
                    panic!("Cannot divide Vec<G1> and Record")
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
                | Value::Poly(_)
                | Value::Unit
                | Value::Bool(_) => panic!("Expected scalar, found {}", other),
            },
            Value::VecG2(v) => match &other {
                // Vec<G2> / scalar
                Value::Index(_) | Value::Scalar(_) => {
                    let f_inv = scalar_inverse(&other.into_scalar())?;
                    *other = Value::vec_g2(
                        v.par_iter()
                            .map(|g| {
                                let mut gm = *g;
                                gm *= f_inv;
                                gm
                            })
                            .collect(),
                    );
                }
                // Vec<G2> / Vec<Index>
                Value::VecIndex(_) | Value::VecScalar(_) => {
                    // TODO: There has to be a better way to do this...
                    let vl = other.into_vec_scalar_mut();
                    batch_inverse(vl)?;
                    let mut vr = v.to_vec();
                    (*vl)
                        .par_iter()
                        .zip(vr.par_iter_mut())
                        .for_each(|(a, b)| *b *= *a);
                    *other = Value::vec_g2(vr);
                }
                // Vec<G2> / Vec<T>
                Value::Vec(_) => v
                    .par_iter()
                    .zip(other.to_vec_mut().par_iter_mut())
                    .try_for_each(|(a, b)| Value::g2(*a).value_div(b))?,
                Value::Record(_) => {
                    panic!("Cannot divide Vec<G2> and Record")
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
                | Value::Poly(_)
                | Value::Unit
                | Value::Bool(_) => panic!("Expected scalar, found {}", other),
            },
            Value::VecG1Affine(v) => Self::value_div(
                &Value::vec_g1(v.par_iter().map(|a| (*a).into()).collect()),
                other,
            )?,
            Value::VecG2Affine(v) => Self::value_div(
                &Value::vec_g2(v.par_iter().map(|a| (*a).into()).collect()),
                other,
            )?,
            Value::VecGT(v) => match &other {
                // Vec<GT> / scalar
                Value::Index(_) | Value::Scalar(_) => {
                    let f_inv = scalar_inverse(&other.into_scalar())?;
                    *other = Value::vec_gt(
                        v.par_iter()
                            .map(|g| {
                                let mut gm = *g;
                                gm *= f_inv;
                                gm
                            })
                            .collect(),
                    );
                }
                // Vec<GT> / Vec<Index>
                Value::VecIndex(_) | Value::VecScalar(_) => {
                    // TODO: There has to be a better way to do this...
                    let vl = other.into_vec_scalar_mut();
                    batch_inverse(vl)?;
                    let mut vr = v.to_vec();
                    (*vl)
                        .par_iter()
                        .zip(vr.par_iter_mut())
                        .for_each(|(a, b)| *b *= *a);
                    *other = Value::vec_gt(vr);
                }
                // Vec<GT> * Vec<T>
                Value::Vec(_) => v
                    .par_iter()
                    .zip(other.to_vec_mut().par_iter_mut())
                    .try_for_each(|(a, b)| Value::gt(*a).value_div(b))?,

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
                    .try_for_each(|(a, b)| a.value_div(b))?,
                // Typing's `Vec<A> / c`: each element over `c`.
                Value::Index(_)
                | Value::Scalar(_)
                | Value::G1(_)
                | Value::G2(_)
                | Value::GT(_)
                | Value::G1Affine(_)
                | Value::G2Affine(_)
                | Value::Poly(_) => *other = Value::zip_elements(self, other, Value::value_div)?,
                Value::Record(_) | Value::Unit | Value::Bool(_) => mismatch("/", self, other),
            },
            Value::Poly(p) => match &other {
                Value::Poly(o) => {
                    *other = Value::poly(poly_quotient(p.poly_div(o))?);
                }
                Value::Scalar(_) | Value::Index(_) => {
                    let inverse = scalar_inverse(&other.into_scalar())?;
                    *other = Value::poly(p.poly_mul_scalar(inverse));
                }
                // Typing's `c / Vec<A>`: the polynomial over each element.
                Value::VecIndex(_) | Value::VecScalar(_) | Value::Vec(_) => {
                    *other = Value::zip_elements(self, other, Value::value_div)?;
                }
                Value::Record(_) => {
                    panic!("Cannot divide Poly and Record")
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
                | Value::Unit
                | Value::Bool(_) => panic!("Expected poly, found {}", other),
            },
            Value::Record(_) => {
                panic!("Cannot divide records")
            }
            Value::Unit => panic!("Cannot divide Unit"),
            Value::Bool(_) => panic!("Cannot divide Bool"),
        }
        Ok(())
    }

    /// Computes `self % other`, storing the result in `other`.
    ///
    /// Defined only on index-typed values, which are the loop and array-offset
    /// domain; a field has no remainder operation.
    ///
    /// # Errors
    /// [`DivisionByZero`] if a divisor (`other`, or an entry of it) is zero.
    ///
    /// # Panics
    /// Panics unless both are indices, univariate polynomials, or vectors of them.
    pub(crate) fn value_rem(&self, other: &mut Self) -> Result<(), DivisionByZero> {
        // A vector against anything, or anything against a vector, is element by element,
        // in operand order.
        match self {
            Value::Index(a) => match &other {
                Value::Index(b) => *other = Value::Index(index_rem(*a, *b)?),
                Value::VecIndex(_) => {
                    other.to_vec_index_mut().par_iter_mut().try_for_each(|v| {
                        *v = index_rem(*a, *v)?;
                        Ok(())
                    })?;
                }
                Value::VecScalar(_)
                | Value::VecG1(_)
                | Value::VecG2(_)
                | Value::VecGT(_)
                | Value::VecG1Affine(_)
                | Value::VecG2Affine(_)
                | Value::Vec(_) => *other = Value::zip_elements(self, other, Value::value_rem)?,
                Value::Scalar(_)
                | Value::G1(_)
                | Value::G2(_)
                | Value::GT(_)
                | Value::G1Affine(_)
                | Value::G2Affine(_)
                | Value::Record(_)
                | Value::Poly(_)
                | Value::Unit
                | Value::Bool(_) => mismatch("%", self, other),
            },
            Value::VecIndex(vs) => match &other {
                Value::Index(i) => {
                    let remainders = vs
                        .par_iter()
                        .map(|v| index_rem(*v, *i))
                        .collect::<Result<Vec<_>, _>>()?;
                    *other = Value::VecIndex(remainders.into());
                }
                Value::VecIndex(_) => {
                    other
                        .to_vec_index_mut()
                        .par_iter_mut()
                        .zip(vs.par_iter())
                        .try_for_each(|(v, i)| {
                            *v = index_rem(*i, *v)?;
                            Ok(())
                        })?;
                }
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
                | Value::Vec(_)
                | Value::Poly(_) => *other = Value::zip_elements(self, other, Value::value_rem)?,
                Value::Record(_) | Value::Unit | Value::Bool(_) => mismatch("%", self, other),
            },
            Value::Poly(a) => match &other {
                Value::Poly(b) => *other = Value::poly(poly_quotient(a.poly_rem(b))?),
                Value::VecIndex(_)
                | Value::VecScalar(_)
                | Value::VecG1(_)
                | Value::VecG2(_)
                | Value::VecGT(_)
                | Value::VecG1Affine(_)
                | Value::VecG2Affine(_)
                | Value::Vec(_) => *other = Value::zip_elements(self, other, Value::value_rem)?,
                Value::Index(_)
                | Value::Scalar(_)
                | Value::G1(_)
                | Value::G2(_)
                | Value::GT(_)
                | Value::G1Affine(_)
                | Value::G2Affine(_)
                | Value::Record(_)
                | Value::Unit
                | Value::Bool(_) => mismatch("%", self, other),
            },
            Value::VecScalar(_)
            | Value::VecG1(_)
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
                | Value::Poly(_) => *other = Value::zip_elements(self, other, Value::value_rem)?,
                Value::Record(_) | Value::Unit | Value::Bool(_) => mismatch("%", self, other),
            },
            Value::Scalar(_)
            | Value::G1(_)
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
                | Value::Vec(_) => *other = Value::zip_elements(self, other, Value::value_rem)?,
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
                | Value::Bool(_) => mismatch("%", self, other),
            },
            Value::Record(_) | Value::Unit | Value::Bool(_) => mismatch("%", self, other),
        }
        Ok(())
    }
}
