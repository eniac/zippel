//! Failures of [`PolyVariant`](super::PolyVariant) arithmetic, evaluation and conversion.

use lang::ast::BinOp;
use std::fmt;
use thiserror::Error;

/// What kind of polynomial an operand is.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PolyKind {
    /// Univariate, in coefficient form (dense or sparse).
    Univariate,
    /// Multilinear, as an evaluation table (dense or sparse).
    Multilinear,
    /// Multivariate, as sparse monomials.
    Multivariate,
}

/// An operand as an error reports it: its kind and number of variables, not its contents
/// (which can be a table of millions of entries).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PolyShape {
    /// What kind of polynomial it is.
    pub kind: PolyKind,
    /// Its number of variables.
    pub num_vars: usize,
}

impl fmt::Display for PolyShape {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.kind {
            PolyKind::Univariate => write!(f, "a univariate polynomial"),
            PolyKind::Multilinear => {
                write!(f, "a multilinear polynomial in {} variables", self.num_vars)
            }
            PolyKind::Multivariate => {
                write!(
                    f,
                    "a multivariate polynomial in {} variables",
                    self.num_vars
                )
            }
        }
    }
}

/// Failures raised by `PolyVariant` and `VirtualPolynomial` arithmetic, evaluation and
/// conversion: value-level runtime failures while a scheduled DAG node executes, as distinct
/// from the source-level `TypeError` produced by `lang` during inference.
#[derive(Error, Debug, Clone, PartialEq, Eq)]
pub enum PolyError {
    /// A binary operation is not defined on these operands as one stored polynomial: kinds
    /// that do not combine, or a product of multilinear ones (no longer multilinear; a
    /// `VirtualPolynomial` keeps it as a product), or a division of anything but univariates.
    #[error("`{op}` is not defined on {left} and {right}")]
    Unsupported {
        /// The binary operator that was attempted.
        op: BinOp,
        /// The left operand.
        left: PolyShape,
        /// The right operand.
        right: PolyShape,
    },

    /// A product of several factors does not collapse to one stored polynomial (a product of
    /// multilinear or multivariate factors, kept unexpanded).
    #[error(
        "a product of several factors in {num_vars} variables does not collapse to one polynomial"
    )]
    Unexpanded {
        /// The product's number of variables.
        num_vars: usize,
    },

    /// A divisor was the zero polynomial.
    #[error("division by zero")]
    DivisionByZero,

    /// An evaluation point has the wrong arity for the polynomial being evaluated or partially
    /// fixed.
    #[error(
        "Evaluation point dimension mismatch: expected {expected} variables, but received {actual}"
    )]
    DimensionMismatch {
        /// Number of coordinates the polynomial requires.
        expected: usize,
        /// Number of coordinates actually supplied.
        actual: usize,
    },
}
