//! Group operations on values: inner products (MSMs, multi-pairings) and pairings,
//! using a key a vector carries when it speeds one up.

use super::{Value, mismatch};
use crate::{Backend, Field, GT, Group, Pairing};
use rayon::prelude::*;

impl<C: Backend> Value<C> {
    /// Applies the bilinear pairing to `self` and `other`, storing the target group
    /// result in `other`.
    ///
    /// Accepts the two source groups in either order and in either affine or
    /// projective form; vector operands pair component-wise and yield a vector of
    /// target group elements.
    ///
    /// # Panics
    /// Panics if the operands are not a source-group pair of matching shape, or if
    /// either operand is a record.
    #[inline]
    pub(crate) fn value_pair(&self, other: &mut Self) {
        // A vector against a single element, or a boxed vector against any vector, pairs
        // element by element, in operand order.
        match self {
            Value::G1(a) => match &other {
                Value::G2(b) => *other = Value::GT(<C::P as Pairing>::pairing(a, b).into()),
                Value::G2Affine(b) => {
                    *other = Value::GT(<C::P as Pairing>::pairing(a, &(**b).into()).into())
                }
                Value::VecIndex(_)
                | Value::VecScalar(_)
                | Value::VecG1(_)
                | Value::VecG2(_)
                | Value::VecGT(_)
                | Value::VecG1Affine(_)
                | Value::VecG2Affine(_)
                | Value::Vec(_) => *other = Value::map_elements(self, other, Value::value_pair),
                Value::Index(_)
                | Value::Scalar(_)
                | Value::G1(_)
                | Value::GT(_)
                | Value::G1Affine(_)
                | Value::Record(_)
                | Value::Poly(_)
                | Value::Unit
                | Value::Bool(_) => mismatch("pair", self, other),
            },
            Value::G1Affine(a) => match &other {
                Value::G2(b) => {
                    *other = Value::GT(<C::P as Pairing>::pairing(&(**a).into(), b).into())
                }
                Value::G2Affine(b) => {
                    *other =
                        Value::GT(<C::P as Pairing>::pairing(&(**a).into(), &(**b).into()).into());
                }
                Value::VecIndex(_)
                | Value::VecScalar(_)
                | Value::VecG1(_)
                | Value::VecG2(_)
                | Value::VecGT(_)
                | Value::VecG1Affine(_)
                | Value::VecG2Affine(_)
                | Value::Vec(_) => *other = Value::map_elements(self, other, Value::value_pair),
                Value::Index(_)
                | Value::Scalar(_)
                | Value::G1(_)
                | Value::GT(_)
                | Value::G1Affine(_)
                | Value::Record(_)
                | Value::Poly(_)
                | Value::Unit
                | Value::Bool(_) => mismatch("pair", self, other),
            },
            Value::G2(b) => match &other {
                Value::G1(a) => *other = Value::GT(<C::P as Pairing>::pairing(a, b).into()),
                Value::G1Affine(a) => {
                    *other = Value::GT(<C::P as Pairing>::pairing(&(**a).into(), b).into())
                }
                Value::VecIndex(_)
                | Value::VecScalar(_)
                | Value::VecG1(_)
                | Value::VecG2(_)
                | Value::VecGT(_)
                | Value::VecG1Affine(_)
                | Value::VecG2Affine(_)
                | Value::Vec(_) => *other = Value::map_elements(self, other, Value::value_pair),
                Value::Index(_)
                | Value::Scalar(_)
                | Value::G2(_)
                | Value::GT(_)
                | Value::G2Affine(_)
                | Value::Record(_)
                | Value::Poly(_)
                | Value::Unit
                | Value::Bool(_) => mismatch("pair", self, other),
            },
            Value::G2Affine(b) => match &other {
                Value::G1(a) => {
                    *other = Value::GT(<C::P as Pairing>::pairing(a, &(**b).into()).into())
                }
                Value::G1Affine(a) => {
                    *other =
                        Value::GT(<C::P as Pairing>::pairing(&(**a).into(), &(**b).into()).into());
                }
                Value::VecIndex(_)
                | Value::VecScalar(_)
                | Value::VecG1(_)
                | Value::VecG2(_)
                | Value::VecGT(_)
                | Value::VecG1Affine(_)
                | Value::VecG2Affine(_)
                | Value::Vec(_) => *other = Value::map_elements(self, other, Value::value_pair),
                Value::Index(_)
                | Value::Scalar(_)
                | Value::G2(_)
                | Value::GT(_)
                | Value::G2Affine(_)
                | Value::Record(_)
                | Value::Poly(_)
                | Value::Unit
                | Value::Bool(_) => mismatch("pair", self, other),
            },
            Value::VecG1(a) => match &other {
                Value::VecG2(b) => *other = Value::vec_gt(<C::P as Pairing>::pairings(a, b)),
                Value::VecG2Affine(b) => {
                    *other = Value::vec_gt(<C::P as Pairing>::pairings(
                        a,
                        &b.iter().map(|p| (*p).into()).collect::<Vec<_>>(),
                    ))
                }
                Value::Index(_)
                | Value::Scalar(_)
                | Value::G1(_)
                | Value::G2(_)
                | Value::GT(_)
                | Value::G1Affine(_)
                | Value::G2Affine(_)
                | Value::Poly(_)
                | Value::Vec(_) => *other = Value::map_elements(self, other, Value::value_pair),
                Value::VecIndex(_)
                | Value::VecScalar(_)
                | Value::VecG1(_)
                | Value::VecGT(_)
                | Value::VecG1Affine(_)
                | Value::Record(_)
                | Value::Unit
                | Value::Bool(_) => mismatch("pair", self, other),
            },
            Value::VecG1Affine(a) => match &other {
                Value::VecG2(b) => {
                    *other = Value::vec_gt(<C::P as Pairing>::pairings(
                        &a.iter().map(|p| (*p).into()).collect::<Vec<_>>(),
                        b,
                    ))
                }
                Value::VecG2Affine(b) => {
                    *other = Value::vec_gt(<C::P as Pairing>::pairings(
                        &a.iter().map(|p| (*p).into()).collect::<Vec<_>>(),
                        &b.iter().map(|p| (*p).into()).collect::<Vec<_>>(),
                    ))
                }
                Value::Index(_)
                | Value::Scalar(_)
                | Value::G1(_)
                | Value::G2(_)
                | Value::GT(_)
                | Value::G1Affine(_)
                | Value::G2Affine(_)
                | Value::Poly(_)
                | Value::Vec(_) => *other = Value::map_elements(self, other, Value::value_pair),
                Value::VecIndex(_)
                | Value::VecScalar(_)
                | Value::VecG1(_)
                | Value::VecGT(_)
                | Value::VecG1Affine(_)
                | Value::Record(_)
                | Value::Unit
                | Value::Bool(_) => mismatch("pair", self, other),
            },
            Value::VecG2(b) => match &other {
                Value::VecG1(a) => *other = Value::vec_gt(<C::P as Pairing>::pairings(a, b)),
                Value::VecG1Affine(a) => {
                    *other = Value::vec_gt(<C::P as Pairing>::pairings(
                        &a.iter().map(|p| (*p).into()).collect::<Vec<_>>(),
                        b,
                    ))
                }
                Value::Index(_)
                | Value::Scalar(_)
                | Value::G1(_)
                | Value::G2(_)
                | Value::GT(_)
                | Value::G1Affine(_)
                | Value::G2Affine(_)
                | Value::Poly(_)
                | Value::Vec(_) => *other = Value::map_elements(self, other, Value::value_pair),
                Value::VecIndex(_)
                | Value::VecScalar(_)
                | Value::VecG2(_)
                | Value::VecGT(_)
                | Value::VecG2Affine(_)
                | Value::Record(_)
                | Value::Unit
                | Value::Bool(_) => mismatch("pair", self, other),
            },
            Value::VecG2Affine(b) => match &other {
                Value::VecG1(a) => {
                    *other = Value::vec_gt(<C::P as Pairing>::pairings(
                        a,
                        &b.iter().map(|p| (*p).into()).collect::<Vec<_>>(),
                    ))
                }
                Value::VecG1Affine(a) => {
                    *other = Value::vec_gt(<C::P as Pairing>::pairings(
                        &a.iter().map(|p| (*p).into()).collect::<Vec<_>>(),
                        &b.iter().map(|p| (*p).into()).collect::<Vec<_>>(),
                    ))
                }
                Value::Index(_)
                | Value::Scalar(_)
                | Value::G1(_)
                | Value::G2(_)
                | Value::GT(_)
                | Value::G1Affine(_)
                | Value::G2Affine(_)
                | Value::Poly(_)
                | Value::Vec(_) => *other = Value::map_elements(self, other, Value::value_pair),
                Value::VecIndex(_)
                | Value::VecScalar(_)
                | Value::VecG2(_)
                | Value::VecGT(_)
                | Value::VecG2Affine(_)
                | Value::Record(_)
                | Value::Unit
                | Value::Bool(_) => mismatch("pair", self, other),
            },
            Value::Vec(_) => match &other {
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
                | Value::Poly(_) => *other = Value::map_elements(self, other, Value::value_pair),
                Value::Record(_) | Value::Unit | Value::Bool(_) => mismatch("pair", self, other),
            },
            Value::VecIndex(_) | Value::VecScalar(_) | Value::VecGT(_) => match &other {
                Value::Index(_)
                | Value::Scalar(_)
                | Value::G1(_)
                | Value::G2(_)
                | Value::GT(_)
                | Value::G1Affine(_)
                | Value::G2Affine(_)
                | Value::Poly(_)
                | Value::Vec(_) => *other = Value::map_elements(self, other, Value::value_pair),
                Value::VecIndex(_)
                | Value::VecScalar(_)
                | Value::VecG1(_)
                | Value::VecG2(_)
                | Value::VecGT(_)
                | Value::VecG1Affine(_)
                | Value::VecG2Affine(_)
                | Value::Record(_)
                | Value::Unit
                | Value::Bool(_) => mismatch("pair", self, other),
            },
            Value::Index(_) | Value::Scalar(_) | Value::GT(_) | Value::Poly(_) => match &other {
                Value::VecIndex(_)
                | Value::VecScalar(_)
                | Value::VecG1(_)
                | Value::VecG2(_)
                | Value::VecGT(_)
                | Value::VecG1Affine(_)
                | Value::VecG2Affine(_)
                | Value::Vec(_) => *other = Value::map_elements(self, other, Value::value_pair),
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
                | Value::Bool(_) => mismatch("pair", self, other),
            },
            Value::Record(_) | Value::Unit | Value::Bool(_) => mismatch("pair", self, other),
        }
    }

    /// Computes the dot product of `self` and `other`, storing it in `other`.
    ///
    /// This is the hot prover primitive. Scalar-times-group arms lower to a batched
    /// multi-scalar multiplication, and a projective basis is first converted with
    /// `normalize_batch` so the whole batch costs one field inversion instead of one
    /// per element. Group-times-group arms lower to a multi-pairing, and nested
    /// `Value::Vec` operands recurse element-wise.
    ///
    /// # Panics
    /// Panics if the operand pair has no dot-product rule, and on a length
    /// mismatch in the group arms (MSMs and pairings). The scalar arm's zipped
    /// iteration truncates to the shorter operand instead.
    #[inline]
    pub fn value_dot(&self, other: &mut Self) {
        // Flat vectors of scalars and points take the batched paths (MSMs, multi-pairings);
        // a boxed vector on either side multiplies element by element and sums.
        match self {
            Value::VecG1(a) => match &other {
                Value::VecG2(b) => {
                    *other = Value::GT(<C::P as Pairing>::multi_pairing(a, b).into())
                }
                // An affine G2 vector pairs through the backend, which may use its key.
                Value::VecG2Affine(b) => *other = Value::GT(C::multi_pairing(a, b).into()),
                // One inversion for the whole basis, then the affine MSM.
                Value::VecIndex(_) | Value::VecScalar(_) => {
                    Self::value_dot(&Value::vec_g1_affine(C::G1::normalize_batch(a)), other);
                }
                Value::Vec(_) => *other = self.dot_by_elements(other),
                Value::Index(_)
                | Value::Scalar(_)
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
                | Value::Bool(_) => mismatch(".", self, other),
            },
            Value::VecG1Affine(a) => match &other {
                Value::VecG2(b) => {
                    let g1 = a.iter().map(|a| (*a).into()).collect::<Vec<_>>();
                    *other = Value::GT(<C::P as Pairing>::multi_pairing(&g1, b).into());
                }
                Value::VecG2Affine(b) => {
                    let g1 = a.iter().map(|a| (*a).into()).collect::<Vec<_>>();
                    *other = Value::GT(C::multi_pairing(&g1, b).into());
                }
                Value::VecIndex(v) => *other = Value::g1(C::msm_g1(a, &scalars_of_indices::<C>(v))),
                Value::VecScalar(v) => *other = Value::g1(C::msm_g1(a, v)),
                Value::Vec(_) => *other = self.dot_by_elements(other),
                Value::Index(_)
                | Value::Scalar(_)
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
                | Value::Bool(_) => mismatch(".", self, other),
            },
            Value::VecG2(b) => match &other {
                Value::VecG1(a) => {
                    *other = Value::GT(<C::P as Pairing>::multi_pairing(a, b).into())
                }
                Value::VecG1Affine(a) => {
                    let g1 = a.iter().map(|a| (*a).into()).collect::<Vec<_>>();
                    *other = Value::GT(<C::P as Pairing>::multi_pairing(&g1, b).into());
                }
                // One inversion for the whole basis, then the affine MSM.
                Value::VecIndex(_) | Value::VecScalar(_) => {
                    Self::value_dot(&Value::vec_g2_affine(C::G2::normalize_batch(b)), other);
                }
                Value::Vec(_) => *other = self.dot_by_elements(other),
                Value::Index(_)
                | Value::Scalar(_)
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
                | Value::Bool(_) => mismatch(".", self, other),
            },
            Value::VecG2Affine(b) => match &other {
                // An affine G2 vector pairs through the backend, which may use its key.
                Value::VecG1(a) => *other = Value::GT(C::multi_pairing(a, b).into()),
                Value::VecG1Affine(a) => {
                    let g1 = a.iter().map(|a| (*a).into()).collect::<Vec<_>>();
                    *other = Value::GT(C::multi_pairing(&g1, b).into());
                }
                Value::VecIndex(v) => *other = Value::g2(C::msm_g2(b, &scalars_of_indices::<C>(v))),
                Value::VecScalar(v) => *other = Value::g2(C::msm_g2(b, v)),
                Value::Vec(_) => *other = self.dot_by_elements(other),
                Value::Index(_)
                | Value::Scalar(_)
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
                | Value::Bool(_) => mismatch(".", self, other),
            },
            Value::VecGT(b) => match &other {
                Value::VecIndex(v) => {
                    *other = Value::GT(GT::<C>::msm(b, &scalars_of_indices::<C>(v)).into())
                }
                Value::VecScalar(v) => *other = Value::GT(GT::<C>::msm(b, v).into()),
                Value::Vec(_) => *other = self.dot_by_elements(other),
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
                | Value::Bool(_) => mismatch(".", self, other),
            },
            Value::VecIndex(a) => match &other {
                Value::VecIndex(b) => {
                    *other =
                        Value::Index(a.par_iter().zip(b.par_iter()).map(|(a, b)| *a * *b).sum());
                }
                Value::VecScalar(_) | Value::VecG1(_) | Value::VecG2(_) => {
                    Self::value_dot(&Value::vec_scalar(scalars_of_indices::<C>(a)), other);
                }
                Value::VecG1Affine(b) => {
                    *other = Value::g1(C::msm_g1(b, &scalars_of_indices::<C>(a)))
                }
                Value::VecG2Affine(b) => {
                    *other = Value::g2(C::msm_g2(b, &scalars_of_indices::<C>(a)))
                }
                Value::VecGT(b) => {
                    *other = Value::GT(GT::<C>::msm(b, &scalars_of_indices::<C>(a)).into())
                }
                Value::Vec(_) => *other = self.dot_by_elements(other),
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
                | Value::Bool(_) => mismatch(".", self, other),
            },
            Value::VecScalar(v) => match &other {
                Value::VecIndex(_) | Value::VecScalar(_) => {
                    let vf = other.into_vec_scalar_mut();
                    *other = Value::Scalar(
                        (*vf)
                            .par_iter()
                            .zip(v.par_iter())
                            .map(|(a, b)| *a * *b)
                            .reduce(C::F::zero, |a, b| a + b),
                    );
                }
                Value::VecG1Affine(b) => *other = Value::g1(C::msm_g1(b, v)),
                Value::VecG2Affine(b) => *other = Value::g2(C::msm_g2(b, v)),
                Value::VecGT(b) => *other = Value::GT(GT::<C>::msm(b, v).into()),
                // One inversion for the whole basis, then the affine MSM.
                Value::VecG1(b) => {
                    *other = Value::vec_g1_affine(C::G1::normalize_batch(b));
                    Self::value_dot(self, other);
                }
                Value::VecG2(b) => {
                    *other = Value::vec_g2_affine(C::G2::normalize_batch(b));
                    Self::value_dot(self, other);
                }
                Value::Vec(_) => *other = self.dot_by_elements(other),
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
                | Value::Bool(_) => mismatch(".", self, other),
            },
            Value::Vec(_) => match &other {
                Value::VecIndex(_)
                | Value::VecScalar(_)
                | Value::VecG1(_)
                | Value::VecG2(_)
                | Value::VecGT(_)
                | Value::VecG1Affine(_)
                | Value::VecG2Affine(_)
                | Value::Vec(_) => *other = self.dot_by_elements(other),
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
                | Value::Bool(_) => mismatch(".", self, other),
            },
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
            | Value::Bool(_) => mismatch(".", self, other),
        }
    }

    /// `Σ_i self_i * other_i`, element by element: the dot product where a boxed vector
    /// has no batched path. Typing gives `Vec<A> . Vec<B>` the type of `A * B`.
    ///
    /// # Panics
    /// If the vectors are empty or differ in length.
    fn dot_by_elements(&self, other: &Self) -> Self {
        Value::map_elements(self, other, Value::value_mul)
            .into_elements()
            .into_iter()
            .reduce(|sum, product| sum + product)
            .expect("a dot product of non-empty vectors")
    }

    /// Owning form of [`Value::value_dot`]: consumes both operands and returns the
    /// dot product.
    ///
    /// # Panics
    /// Panics under the same conditions as [`Value::value_dot`].
    #[inline]
    pub fn dot(self, other: Self) -> Self {
        let mut other = other;
        self.value_dot(&mut other);
        other
    }

    /// Owning form of `Value::value_pair`: consumes both operands and returns the
    /// target group result.
    ///
    /// # Panics
    /// Panics under the same conditions as `Value::value_pair`.
    #[inline]
    pub fn pair(self, other: Self) -> Self {
        let mut other = other;
        self.value_pair(&mut other);
        other
    }
}

/// Indices as field elements, for an MSM over index weights.
fn scalars_of_indices<C: Backend>(indices: &[usize]) -> Vec<C::F> {
    indices.par_iter().map(|i| C::F::from_usize(*i)).collect()
}
