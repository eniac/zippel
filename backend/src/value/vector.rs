//! Vectors: indexing and slicing, concatenation, and building or splitting vector values.

use super::{Value, mismatch};
use crate::ir::types::Lub;
use crate::{ABase, ATyp, Backend, Field, Group};
use lang::typ::Nothing;
use lang::typ::PolyTyp;
use rayon::prelude::*;
use std::sync::Arc;

/// Which group a value's points are in, for concatenating point vectors.
enum PointGroup {
    G1,
    G2,
    Other,
}

fn point_group<C: Backend>(v: &Value<C>) -> PointGroup {
    match v {
        Value::G1(_) | Value::G1Affine(_) | Value::VecG1(_) | Value::VecG1Affine(_) => {
            PointGroup::G1
        }
        Value::G2(_) | Value::G2Affine(_) | Value::VecG2(_) | Value::VecG2Affine(_) => {
            PointGroup::G2
        }
        Value::Index(_)
        | Value::Scalar(_)
        | Value::VecIndex(_)
        | Value::VecScalar(_)
        | Value::GT(_)
        | Value::VecGT(_)
        | Value::Vec(_)
        | Value::Record(_)
        | Value::Poly(_)
        | Value::Unit
        | Value::Bool(_) => PointGroup::Other,
    }
}

/// Whether `v` is a point vector its key's precomputation serves.
fn is_precomputed<C: Backend>(v: &Value<C>) -> bool {
    match v {
        Value::VecG1Affine(a) => a.precomputed().is_some(),
        Value::VecG2Affine(a) => a.precomputed().is_some(),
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
        | Value::Vec(_)
        | Value::Record(_)
        | Value::Poly(_)
        | Value::Unit
        | Value::Bool(_) => false,
    }
}

/// The points of a G1 value or vector, as affine points.
///
/// # Panics
/// Panics for any other value.
fn g1_points<C: Backend>(v: &Value<C>) -> crate::G1Points<C> {
    match v {
        Value::VecG1Affine(a) => a.clone(),
        Value::G1(a) => vec![a.normalize()].into(),
        Value::G1Affine(a) => vec![**a].into(),
        Value::VecG1(a) => C::G1::normalize_batch(a).into(),
        other @ (Value::Index(_)
        | Value::Scalar(_)
        | Value::VecIndex(_)
        | Value::VecScalar(_)
        | Value::G2(_)
        | Value::GT(_)
        | Value::VecG2(_)
        | Value::VecGT(_)
        | Value::G2Affine(_)
        | Value::VecG2Affine(_)
        | Value::Vec(_)
        | Value::Record(_)
        | Value::Poly(_)
        | Value::Unit
        | Value::Bool(_)) => panic!("{other} has no G1 points"),
    }
}

/// The points of a G2 value or vector, as affine points.
///
/// # Panics
/// Panics for any other value.
fn g2_points<C: Backend>(v: &Value<C>) -> crate::G2Points<C> {
    match v {
        Value::VecG2Affine(a) => a.clone(),
        Value::G2(a) => vec![a.normalize()].into(),
        Value::G2Affine(a) => vec![**a].into(),
        Value::VecG2(a) => C::G2::normalize_batch(a).into(),
        other @ (Value::Index(_)
        | Value::Scalar(_)
        | Value::VecIndex(_)
        | Value::VecScalar(_)
        | Value::G1(_)
        | Value::GT(_)
        | Value::VecG1(_)
        | Value::VecGT(_)
        | Value::G1Affine(_)
        | Value::VecG1Affine(_)
        | Value::Vec(_)
        | Value::Record(_)
        | Value::Poly(_)
        | Value::Unit
        | Value::Bool(_)) => panic!("{other} has no G2 points"),
    }
}

impl<C: Backend> Value<C> {
    /// `op(a, b)` element by element, in operand order, where `a` or `b` (or both) is a
    /// vector: a vector against a non-vector pairs each element with the non-vector, two
    /// vectors pair elements by position. `op` writes its result into its second argument,
    /// as the binary value operations do; nested vectors recurse through `op`.
    ///
    /// # Errors
    /// The first error `op` returns.
    ///
    /// # Panics
    /// Panics if neither is a vector, or if two vectors differ in length (typing makes them
    /// equal).
    pub(crate) fn zip_elements<E: Send>(
        a: &Self,
        b: &Self,
        op: impl Fn(&Self, &mut Self) -> Result<(), E> + Sync + Send,
    ) -> Result<Self, E> {
        let pairs: Vec<(Self, Self)> = match (a.is_vec(), b.is_vec()) {
            (true, true) => {
                let (xs, ys) = (a.clone().into_elements(), b.clone().into_elements());
                assert_eq!(xs.len(), ys.len(), "element-wise operands of one length");
                xs.into_iter().zip(ys).collect()
            }
            (true, false) => a
                .clone()
                .into_elements()
                .into_iter()
                .map(|x| (x, b.clone()))
                .collect(),
            (false, true) => b
                .clone()
                .into_elements()
                .into_iter()
                .map(|y| (a.clone(), y))
                .collect(),
            (false, false) => panic!("element-wise operation on {a} and {b}, neither a vector"),
        };
        let results = pairs
            .into_par_iter()
            .map(|(x, mut y)| op(&x, &mut y).map(|()| y))
            .collect::<Result<Vec<_>, E>>()?;
        Ok(Value::value_vec(results))
    }

    /// [`Self::zip_elements`] for an operation that cannot fail.
    pub(crate) fn map_elements(
        a: &Self,
        b: &Self,
        op: impl Fn(&Self, &mut Self) + Sync + Send,
    ) -> Self {
        match Self::zip_elements(a, b, |x, y| {
            op(x, y);
            Ok::<(), std::convert::Infallible>(())
        }) {
            Ok(v) => v,
            Err(never) => match never {},
        }
    }
}

impl<C: Backend> Value<C> {
    /// Owning form of [`Value::concat`]: returns the concatenation of `self` and
    /// `other`.
    ///
    /// # Panics
    /// Panics under the same conditions as [`Value::concat`].
    #[inline]
    pub(crate) fn value_concat(self, other: Self) -> Self {
        let mut other = other;
        self.concat(&mut other);
        other
    }

    /// Owning form of [`Value::ram_ref`]: indexes `self` by `r`.
    ///
    /// # Panics
    /// Panics under the same conditions as [`Value::ram_ref`].
    pub fn ram(self, r: Self) -> Self {
        self.ram_ref(&r)
    }

    /// Random-access read: gathers the entries of `self` named by the index value
    /// `r`.
    ///
    /// An `Index` selector returns a single element; a `VecIndex` selector returns a
    /// vector shaped like the selector, gathered in parallel. This is the runtime
    /// meaning of source-level `a[i]`.
    ///
    /// # Panics
    /// Panics if `self` is a record (record components are reached by field name,
    /// not by index), if the operand pair has no indexing rule, or if any index is
    /// out of bounds for `self`.
    pub fn ram_ref(&self, r: &Self) -> Self {
        // Field and group vectors select through `Shared::select`: a slice
        // `v[a..b]` (a contiguous index run) is a view of `v`'s buffer, any
        // other index list a copy.
        match self {
            Value::VecIndex(a) => match r {
                Value::Index(b) => Value::Index(a[*b]),
                Value::VecIndex(b) => Value::VecIndex(b.par_iter().map(|i| a[*i]).collect()),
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
                | Value::Record(_)
                | Value::Poly(_)
                | Value::Unit
                | Value::Bool(_) => mismatch("[]", self, r),
            },
            Value::VecScalar(a) => match r {
                Value::Index(b) => Value::Scalar(a[*b]),
                Value::VecIndex(b) => Value::VecScalar(a.select(b)),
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
                | Value::Record(_)
                | Value::Poly(_)
                | Value::Unit
                | Value::Bool(_) => mismatch("[]", self, r),
            },
            Value::VecG1(a) => match r {
                Value::Index(b) => Value::g1(a[*b]),
                Value::VecIndex(b) => Value::VecG1(a.select(b)),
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
                | Value::Record(_)
                | Value::Poly(_)
                | Value::Unit
                | Value::Bool(_) => mismatch("[]", self, r),
            },
            Value::VecG2(a) => match r {
                Value::Index(b) => Value::g2(a[*b]),
                Value::VecIndex(b) => Value::VecG2(a.select(b)),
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
                | Value::Record(_)
                | Value::Poly(_)
                | Value::Unit
                | Value::Bool(_) => mismatch("[]", self, r),
            },
            Value::VecGT(a) => match r {
                Value::Index(b) => Value::GT(a[*b].into()),
                Value::VecIndex(b) => Value::VecGT(a.select(b)),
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
                | Value::Record(_)
                | Value::Poly(_)
                | Value::Unit
                | Value::Bool(_) => mismatch("[]", self, r),
            },
            Value::VecG1Affine(a) => match r {
                Value::Index(b) => Value::g1_affine(a[*b]),
                Value::VecIndex(b) => Value::VecG1Affine(a.select(b)),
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
                | Value::Record(_)
                | Value::Poly(_)
                | Value::Unit
                | Value::Bool(_) => mismatch("[]", self, r),
            },
            Value::VecG2Affine(a) => match r {
                Value::Index(b) => Value::g2_affine(a[*b]),
                Value::VecIndex(b) => Value::VecG2Affine(a.select(b)),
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
                | Value::Record(_)
                | Value::Poly(_)
                | Value::Unit
                | Value::Bool(_) => mismatch("[]", self, r),
            },
            Value::Vec(a) => match r {
                Value::Index(b) => a[*b].clone(),
                Value::VecIndex(b) => Value::Vec(b.par_iter().map(|i| a[*i].clone()).collect()),
                Value::Vec(b) => {
                    Value::Vec(b.par_iter().map(|i| a[i.to_index()].clone()).collect())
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
                | Value::Record(_)
                | Value::Poly(_)
                | Value::Unit
                | Value::Bool(_) => mismatch("[]", self, r),
            },
            Value::Record(_) => panic!(
                "Records do not support indexed access. Use direct field access (record.field) instead."
            ),
            Value::Index(_)
            | Value::Scalar(_)
            | Value::G1(_)
            | Value::G2(_)
            | Value::GT(_)
            | Value::G1Affine(_)
            | Value::G2Affine(_)
            | Value::Poly(_)
            | Value::Unit
            | Value::Bool(_) => mismatch("[]", self, r),
        }
    }

    #[inline]
    fn promote_to_vec(&mut self) {
        match self {
            Value::Scalar(s) => *self = Value::vec_scalar(vec![*s]),
            Value::Index(i) => *self = Value::VecIndex(vec![*i].into()),
            Value::G1(g) => *self = Value::vec_g1(vec![**g]),
            Value::G2(g) => *self = Value::vec_g2(vec![**g]),
            Value::GT(g) => *self = Value::vec_gt(vec![**g]),
            Value::G1Affine(g) => *self = Value::vec_g1_affine(vec![**g]),
            Value::G2Affine(g) => *self = Value::vec_g2_affine(vec![**g]),
            Value::VecIndex(_)
            | Value::VecScalar(_)
            | Value::VecG1(_)
            | Value::VecG2(_)
            | Value::VecGT(_)
            | Value::VecG1Affine(_)
            | Value::VecG2Affine(_)
            | Value::Vec(_)
            | Value::Record(_)
            | Value::Poly(_)
            | Value::Unit
            | Value::Bool(_) => {}
        }
    }

    /// Appends `r` onto `self`, storing the concatenation in `r`.
    ///
    /// Scalar-shaped operands are first promoted to one-element vectors, and a mixed
    /// index/scalar pair widens to `VecScalar`. Concatenating a flat homogeneous
    /// vector with a boxed `Value::Vec` re-flattens the boxed side so the result
    /// keeps the batched representation.
    ///
    /// # Panics
    /// Panics if `self` is a polynomial, record, unit or bool (no concatenation
    /// rule), or if `r` cannot be re-shaped to match `self`.
    pub fn concat(self, r: &mut Self) {
        // Points of one group, one side a vector with a key, concatenate through the key
        // type, which keeps what of the keys still applies (`Points::concat`).
        if is_precomputed(&self) || is_precomputed(r) {
            match (point_group(&self), point_group(r)) {
                (PointGroup::G1, PointGroup::G1) => {
                    *r = Value::VecG1Affine(g1_points(&self).concat(&g1_points(r)));
                    return;
                }
                (PointGroup::G2, PointGroup::G2) => {
                    *r = Value::VecG2Affine(g2_points(&self).concat(&g2_points(r)));
                    return;
                }
                (PointGroup::G1, PointGroup::G2 | PointGroup::Other)
                | (PointGroup::G2, PointGroup::G1 | PointGroup::Other)
                | (PointGroup::Other, PointGroup::G1 | PointGroup::G2 | PointGroup::Other) => {}
            }
        }
        // A vector left side is moved out: no copy when this is its only owner.
        match self {
            Value::VecScalar(a) => match &r {
                Value::Scalar(_)
                | Value::Index(_)
                | Value::VecScalar(_)
                | Value::VecIndex(_)
                | Value::Vec(_) => {
                    r.promote_to_vec();
                    let mut a = a.into_vec();
                    a.append(r.into_vec_scalar_mut());
                    *r = Value::vec_scalar(a);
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
                | Value::Poly(_)
                | Value::Unit
                | Value::Bool(_) => mismatch("++", &Value::VecScalar(a), r),
            },
            Value::VecG1(a) => match &r {
                Value::G1(_)
                | Value::G1Affine(_)
                | Value::VecG1(_)
                | Value::VecG1Affine(_)
                | Value::Vec(_) => {
                    r.promote_to_vec();
                    let mut a = a.into_vec();
                    a.append(r.to_vec_g1_mut());
                    *r = Value::vec_g1(a);
                }
                Value::Index(_)
                | Value::Scalar(_)
                | Value::VecIndex(_)
                | Value::VecScalar(_)
                | Value::G2(_)
                | Value::GT(_)
                | Value::VecG2(_)
                | Value::VecGT(_)
                | Value::G2Affine(_)
                | Value::VecG2Affine(_)
                | Value::Record(_)
                | Value::Poly(_)
                | Value::Unit
                | Value::Bool(_) => mismatch("++", &Value::VecG1(a), r),
            },
            Value::VecG2(a) => match &r {
                Value::G2(_)
                | Value::G2Affine(_)
                | Value::VecG2(_)
                | Value::VecG2Affine(_)
                | Value::Vec(_) => {
                    r.promote_to_vec();
                    let mut a = a.into_vec();
                    a.append(r.to_vec_g2_mut());
                    *r = Value::vec_g2(a);
                }
                Value::Index(_)
                | Value::Scalar(_)
                | Value::VecIndex(_)
                | Value::VecScalar(_)
                | Value::G1(_)
                | Value::GT(_)
                | Value::VecG1(_)
                | Value::VecGT(_)
                | Value::G1Affine(_)
                | Value::VecG1Affine(_)
                | Value::Record(_)
                | Value::Poly(_)
                | Value::Unit
                | Value::Bool(_) => mismatch("++", &Value::VecG2(a), r),
            },
            Value::VecGT(a) => match &r {
                Value::GT(_) | Value::VecGT(_) | Value::Vec(_) => {
                    r.promote_to_vec();
                    let mut a = a.into_vec();
                    a.append(r.to_vec_gt_mut());
                    *r = Value::vec_gt(a);
                }
                Value::Index(_)
                | Value::Scalar(_)
                | Value::VecIndex(_)
                | Value::VecScalar(_)
                | Value::G1(_)
                | Value::G2(_)
                | Value::VecG1(_)
                | Value::VecG2(_)
                | Value::G1Affine(_)
                | Value::G2Affine(_)
                | Value::VecG1Affine(_)
                | Value::VecG2Affine(_)
                | Value::Record(_)
                | Value::Poly(_)
                | Value::Unit
                | Value::Bool(_) => mismatch("++", &Value::VecGT(a), r),
            },
            Value::VecG1Affine(a) => match &r {
                Value::G1(_) | Value::G1Affine(_) | Value::VecG1(_) | Value::VecG1Affine(_) => {
                    r.promote_to_vec();
                    let mut a = a.into_vec();
                    a.append(r.to_vec_g1_affine_mut());
                    *r = Value::vec_g1_affine(a);
                }
                Value::Index(_)
                | Value::Scalar(_)
                | Value::VecIndex(_)
                | Value::VecScalar(_)
                | Value::G2(_)
                | Value::GT(_)
                | Value::VecG2(_)
                | Value::VecGT(_)
                | Value::G2Affine(_)
                | Value::VecG2Affine(_)
                | Value::Vec(_)
                | Value::Record(_)
                | Value::Poly(_)
                | Value::Unit
                | Value::Bool(_) => mismatch("++", &Value::VecG1Affine(a), r),
            },
            Value::VecG2Affine(a) => match &r {
                Value::G2(_) | Value::G2Affine(_) | Value::VecG2(_) | Value::VecG2Affine(_) => {
                    r.promote_to_vec();
                    let mut a = a.into_vec();
                    a.append(r.to_vec_g2_affine_mut());
                    *r = Value::vec_g2_affine(a);
                }
                Value::Index(_)
                | Value::Scalar(_)
                | Value::VecIndex(_)
                | Value::VecScalar(_)
                | Value::G1(_)
                | Value::GT(_)
                | Value::VecG1(_)
                | Value::VecGT(_)
                | Value::G1Affine(_)
                | Value::VecG1Affine(_)
                | Value::Vec(_)
                | Value::Record(_)
                | Value::Poly(_)
                | Value::Unit
                | Value::Bool(_) => mismatch("++", &Value::VecG2Affine(a), r),
            },
            Value::VecIndex(a) => match &r {
                Value::VecIndex(vs) => {
                    let mut v = Vec::with_capacity(a.len() + vs.len());
                    a.iter().for_each(|a| v.push(*a));
                    vs.iter().for_each(|b| v.push(*b));
                    *r = Value::VecIndex(v.into());
                }
                Value::Index(b) => {
                    *r = Value::VecIndex(a.iter().copied().chain(std::iter::once(*b)).collect())
                }
                Value::Vec(v) => {
                    let mut x = Vec::with_capacity(a.len() + v.len());
                    a.iter().for_each(|a| x.push(Value::Index(*a)));
                    x.extend(v.iter().cloned());
                    *r = Value::Vec(x.into())
                }
                Value::Scalar(b) => {
                    *r = Value::vec_scalar(
                        a.iter()
                            .map(|a| C::F::from_usize(*a))
                            .chain(std::iter::once(*b))
                            .collect(),
                    )
                }
                Value::VecScalar(b) => {
                    let mut x = Vec::with_capacity(a.len() + b.len());
                    a.iter().for_each(|a| x.push(C::F::from_usize(*a)));
                    x.extend(b);
                    *r = Value::vec_scalar(x)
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
                | Value::Poly(_)
                | Value::Unit
                | Value::Bool(_) => panic!("Expected vec index, found {}", r),
            },
            Value::Scalar(a) => match &r {
                Value::Scalar(_)
                | Value::Index(_)
                | Value::VecScalar(_)
                | Value::VecIndex(_)
                | Value::Vec(_) => {
                    r.promote_to_vec();
                    let mut a = vec![a];
                    a.append(r.into_vec_scalar_mut());
                    *r = Value::vec_scalar(a);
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
                | Value::Poly(_)
                | Value::Unit
                | Value::Bool(_) => mismatch("++", &Value::Scalar(a), r),
            },
            Value::G1(a) => match &r {
                Value::G1(_)
                | Value::G1Affine(_)
                | Value::VecG1(_)
                | Value::VecG1Affine(_)
                | Value::Vec(_) => {
                    r.promote_to_vec();
                    let mut a = vec![*a];
                    a.append(r.to_vec_g1_mut());
                    *r = Value::vec_g1(a);
                }
                Value::Index(_)
                | Value::Scalar(_)
                | Value::VecIndex(_)
                | Value::VecScalar(_)
                | Value::G2(_)
                | Value::GT(_)
                | Value::VecG2(_)
                | Value::VecGT(_)
                | Value::G2Affine(_)
                | Value::VecG2Affine(_)
                | Value::Record(_)
                | Value::Poly(_)
                | Value::Unit
                | Value::Bool(_) => mismatch("++", &Value::G1(a), r),
            },
            Value::G2(a) => match &r {
                Value::G2(_)
                | Value::G2Affine(_)
                | Value::VecG2(_)
                | Value::VecG2Affine(_)
                | Value::Vec(_) => {
                    r.promote_to_vec();
                    let mut a = vec![*a];
                    a.append(r.to_vec_g2_mut());
                    *r = Value::vec_g2(a);
                }
                Value::Index(_)
                | Value::Scalar(_)
                | Value::VecIndex(_)
                | Value::VecScalar(_)
                | Value::G1(_)
                | Value::GT(_)
                | Value::VecG1(_)
                | Value::VecGT(_)
                | Value::G1Affine(_)
                | Value::VecG1Affine(_)
                | Value::Record(_)
                | Value::Poly(_)
                | Value::Unit
                | Value::Bool(_) => mismatch("++", &Value::G2(a), r),
            },
            Value::GT(a) => match &r {
                Value::GT(_) | Value::VecGT(_) | Value::Vec(_) => {
                    r.promote_to_vec();
                    let mut a = vec![*a];
                    a.append(r.to_vec_gt_mut());
                    *r = Value::vec_gt(a);
                }
                Value::Index(_)
                | Value::Scalar(_)
                | Value::VecIndex(_)
                | Value::VecScalar(_)
                | Value::G1(_)
                | Value::G2(_)
                | Value::VecG1(_)
                | Value::VecG2(_)
                | Value::G1Affine(_)
                | Value::G2Affine(_)
                | Value::VecG1Affine(_)
                | Value::VecG2Affine(_)
                | Value::Record(_)
                | Value::Poly(_)
                | Value::Unit
                | Value::Bool(_) => mismatch("++", &Value::GT(a), r),
            },
            Value::G1Affine(a) => match &r {
                Value::G1(_) | Value::G1Affine(_) | Value::VecG1(_) | Value::VecG1Affine(_) => {
                    r.promote_to_vec();
                    let mut a = vec![*a];
                    a.append(r.to_vec_g1_affine_mut());
                    *r = Value::vec_g1_affine(a);
                }
                Value::Index(_)
                | Value::Scalar(_)
                | Value::VecIndex(_)
                | Value::VecScalar(_)
                | Value::G2(_)
                | Value::GT(_)
                | Value::VecG2(_)
                | Value::VecGT(_)
                | Value::G2Affine(_)
                | Value::VecG2Affine(_)
                | Value::Vec(_)
                | Value::Record(_)
                | Value::Poly(_)
                | Value::Unit
                | Value::Bool(_) => mismatch("++", &Value::G1Affine(a), r),
            },
            Value::G2Affine(a) => match &r {
                Value::G2(_) | Value::G2Affine(_) | Value::VecG2(_) | Value::VecG2Affine(_) => {
                    r.promote_to_vec();
                    let mut a = vec![*a];
                    a.append(r.to_vec_g2_affine_mut());
                    *r = Value::vec_g2_affine(a);
                }
                Value::Index(_)
                | Value::Scalar(_)
                | Value::VecIndex(_)
                | Value::VecScalar(_)
                | Value::G1(_)
                | Value::GT(_)
                | Value::VecG1(_)
                | Value::VecGT(_)
                | Value::G1Affine(_)
                | Value::VecG1Affine(_)
                | Value::Vec(_)
                | Value::Record(_)
                | Value::Poly(_)
                | Value::Unit
                | Value::Bool(_) => mismatch("++", &Value::G2Affine(a), r),
            },
            // An index joins as a one-element index vector, which widens to field
            // elements against field elements.
            Value::Index(a) => Value::VecIndex(vec![a].into()).concat(r),
            Value::Vec(a) => match &r {
                Value::Vec(_) => {
                    let mut a = a;
                    a.to_mut().append(r.to_vec_mut());
                    *r = Value::Vec(a);
                }
                Value::VecScalar(_) => {
                    let mut slf = Value::Vec(a);
                    slf.into_vec_scalar_mut().append(r.into_vec_scalar_mut());
                    *r = slf;
                }
                Value::VecG1(_) => {
                    let mut slf = Value::Vec(a);
                    slf.to_vec_g1_mut().append(r.to_vec_g1_mut());
                    *r = slf;
                }
                Value::VecG2(_) => {
                    let mut slf = Value::Vec(a);
                    slf.to_vec_g2_mut().append(r.to_vec_g2_mut());
                    *r = slf;
                }
                Value::VecGT(_) => {
                    let mut slf = Value::Vec(a);
                    slf.to_vec_gt_mut().append(r.to_vec_gt_mut());
                    *r = slf;
                }
                Value::VecG1Affine(_) => {
                    let mut slf = Value::Vec(a);
                    slf.to_vec_g1_affine_mut().append(r.to_vec_g1_affine_mut());
                    *r = slf;
                }
                Value::VecG2Affine(_) => {
                    let mut slf = Value::Vec(a);
                    slf.to_vec_g2_affine_mut().append(r.to_vec_g2_affine_mut());
                    *r = slf;
                }
                Value::VecIndex(_) => {
                    let mut slf = Value::Vec(a);
                    slf.to_vec_index_mut().append(r.to_vec_index_mut());
                    *r = slf;
                }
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
                | Value::Bool(_) => {
                    let mut a = a;
                    a.to_mut().push(r.clone());
                    *r = Value::Vec(a);
                }
            },
            Value::Record(_) | Value::Poly(_) | Value::Unit | Value::Bool(_) => {
                mismatch("++", &self, r)
            }
        }
    }

    /// Builds a vector value from element values, collapsing to the flat
    /// homogeneous representation whenever the elements share a base type.
    ///
    /// The element type is derived by folding `ATyp::lub_equ` over the elements, so
    /// this both checks homogeneity and picks the carrier. Element types with no
    /// flat carrier (polynomials, records, nested vectors, unit, bool) stay as a
    /// boxed `Value::Vec`.
    ///
    /// # Panics
    /// Panics if `vec` is empty, if the element types have no least upper bound, or
    /// if an element does not match the derived carrier.
    pub fn value_vec(vec: Vec<Self>) -> Self {
        // The element type picks the vector's variant (every polynomial kind keeps
        // `Value::Vec`).
        let mut typ = vec[0].typ();
        for i in vec.iter().skip(1) {
            typ = ATyp::lub_equ(&i.typ(), &typ, &Nothing).unwrap();
        }
        let mut vec_value = Value::Vec(vec.into());
        match typ {
            ATyp::Base(ABase::Scalar) => {
                vec_value.into_vec_scalar_mut();
                vec_value
            }
            ATyp::Base(ABase::Fin(_r)) => match vec_value {
                Value::Vec(v) => Value::VecIndex(v.into_iter().map(|i| i.to_index()).collect()),
                Value::VecIndex(_) => vec_value,
                Value::Index(_)
                | Value::Scalar(_)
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
                | Value::Bool(_) => panic!("Expected Vec or VecIndex, found {}", vec_value),
            },
            ATyp::Base(ABase::G1) => {
                vec_value.to_vec_g1_mut();
                vec_value
            }
            ATyp::Base(ABase::G2) => {
                vec_value.to_vec_g2_mut();
                vec_value
            }
            ATyp::Base(ABase::GT) => {
                vec_value.to_vec_gt_mut();
                vec_value
            }
            ATyp::Base(ABase::Unit)
            | ATyp::Base(ABase::Bool)
            | ATyp::Poly(PolyTyp::Uni { .. })
            | ATyp::Poly(PolyTyp::Mle { .. })
            | ATyp::Poly(PolyTyp::General { .. })
            | ATyp::Record(_)
            | ATyp::Vec(_, _) => vec_value,
        }
    }

    /// Convert a vector Value into a Vec of element Values.
    pub fn into_elements(self) -> Vec<Value<C>> {
        match self {
            Value::VecScalar(v) => v.into_vec().into_iter().map(Value::Scalar).collect(),
            Value::VecIndex(v) => v.iter().map(|&i| Value::Index(i)).collect(),
            Value::VecG1(v) => v.into_vec().into_iter().map(Value::g1).collect(),
            Value::VecG2(v) => v
                .into_vec()
                .into_iter()
                .map(|g| Value::G2(Arc::new(g)))
                .collect(),
            Value::VecGT(v) => v
                .into_vec()
                .into_iter()
                .map(|g| Value::GT(Arc::new(g)))
                .collect(),
            Value::VecG1Affine(v) => v.into_vec().into_iter().map(Value::g1_affine).collect(),
            Value::VecG2Affine(v) => v
                .into_vec()
                .into_iter()
                .map(|g| Value::G2Affine(Arc::new(g)))
                .collect(),
            Value::Vec(v) => v.into_vec(),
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
            | Value::Bool(_) => panic!("Expected vector, found {}", self),
        }
    }
}
