//! Binary operators by name, and reductions of vectors by one.

use super::Value;
use crate::poly::virtual_polynomial::VirtualPolynomial;
use crate::{Backend, DivisionByZero};
use lang::ast::BinOp;
use rayon::prelude::*;

impl<C: Backend> Value<C> {
    /// `self op other`.
    ///
    /// # Errors
    /// [`DivisionByZero`] if `op` is `/` or `%` and a divisor is zero.
    pub fn value_bin(self, op: BinOp, other: Self) -> Result<Self, DivisionByZero> {
        // Each `value_*` writes its result into `other`.
        let mut other = other;
        match op {
            BinOp::Add => self.value_add(&mut other),
            BinOp::Sub => self.value_sub(&mut other),
            // && is multiplication in the GB encoding (Bool values are 0/1).
            BinOp::Mul | BinOp::And => self.value_mul(&mut other),
            BinOp::Div => self.value_div(&mut other)?,
            BinOp::Rem => self.value_rem(&mut other)?,
            BinOp::Pow => self.value_pow(&mut other),
            BinOp::Dot => self.value_dot(&mut other),
            BinOp::Concat => return Ok(self.value_concat(other)),
            BinOp::Equ => return Ok(Value::Bool(Value::equ(&self, &other))),
            BinOp::Neq => return Ok(Value::Bool(!Value::equ(&self, &other))),
        }
        Ok(other)
    }

    /// Reduce a vector using a binary operation.
    /// Commutative operations (Add, Mul) use parallel fold via rayon.
    /// Non-commutative operations use sequential left fold.
    ///
    /// # Errors
    /// [`DivisionByZero`] if `op` is `/` or `%` and a divisor is zero.
    pub fn value_reduce(self, op: BinOp) -> Result<Self, DivisionByZero> {
        let elements = self.into_elements();
        assert!(!elements.is_empty(), "Cannot reduce empty vector");
        Ok(match op {
            // A vector is homogeneous, so its first element says what the elements are.
            BinOp::Add if matches!(elements[0], Value::Poly(_)) => {
                let polys: Vec<&VirtualPolynomial<C::F>> =
                    elements.iter().map(Value::as_poly).collect();
                Value::poly(VirtualPolynomial::sum(&polys))
            }
            BinOp::Add => {
                let elem_typ = elements[0].typ();
                elements
                    .into_par_iter()
                    .reduce(|| Value::<C>::zero(&elem_typ), |a, b| a + b)
            }
            // && is multiplication in the GB encoding (Bool values are 0/1)
            BinOp::Mul | BinOp::And => {
                let elem_typ = elements[0].typ();
                elements
                    .into_par_iter()
                    .reduce(|| Value::<C>::one(&elem_typ), |a, b| a * b)
            }
            BinOp::Sub
            | BinOp::Div
            | BinOp::Pow
            | BinOp::Dot
            | BinOp::Concat
            | BinOp::Rem
            | BinOp::Equ
            | BinOp::Neq => {
                let mut iter = elements.into_iter();
                let first = iter.next().unwrap();
                return iter.try_fold(first, |acc, x| acc.value_bin(op, x));
            }
        })
    }
}
