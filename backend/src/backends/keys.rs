//! Keys: point vectors a harness declares as operands reused across operations
//! (commitment and verifier keys), and what a backend precomputes for them.
//!
//! A precomputation is data only. The backend's bulk operations ([`crate::Backend::msm_g1`],
//! [`crate::Backend::msm_g2`], [`crate::Backend::multi_pairing`]) receive an operand's
//! precomputation, when it serves the operand, through [`crate::value::points::Points::precomputed`];
//! every other operation sees the points. A backend that speeds up several operations
//! keeps the data for all of them in one precomputation type.

use std::ops::Range;

/// What a backend precomputes for a vector of points `P` declared as a key.
pub trait PreComputation<P>: Send + Sync + 'static + Sized {
    /// The borrowed part of the precomputation that serves a range of the points.
    type View<'a>;

    /// The precomputation for `points`, or `None` when none is worth keeping.
    fn prepare(points: &[P]) -> Option<Self>;

    /// What serves the points at `range` of those prepared, or `None` when nothing
    /// does (a precomputation that only serves the whole vector).
    fn view(&self, range: Range<usize>) -> Option<Self::View<'_>>;

    /// The precomputation for the points of `left` followed by those of `right`, at least
    /// one of them precomputed: it may keep what serves the two sides (preparing a side
    /// that has none), or `None` (the default) for nothing.
    fn concat(_left: Side<'_, Self, P>, _right: Side<'_, Self, P>) -> Option<Self> {
        None
    }
}

/// One side of a concatenation of point vectors: what serves its points, or the points
/// themselves when nothing does.
pub enum Side<'a, K: PreComputation<P> + 'a, P> {
    /// The part of the side's precomputation that serves it.
    PreComputed(K::View<'a>),
    /// The points of a side nothing serves.
    Points(&'a [P]),
}

/// Nothing precomputed: the precomputation of a backend that keeps none for keys.
pub enum NoPreComputation {}

impl<P> PreComputation<P> for NoPreComputation {
    type View<'a> = std::convert::Infallible;

    fn prepare(_: &[P]) -> Option<Self> {
        None
    }

    fn view(&self, _: Range<usize>) -> Option<std::convert::Infallible> {
        match *self {}
    }
}
