//! Vector helpers over a [`Field`]: batch inversion and sampling.

use super::{DivisionByZero, Field};
use rand::Rng;
use rayon::prelude::*;

/// Inverts every entry in place with one field inversion (Montgomery's trick).
///
/// # Errors
/// [`DivisionByZero`] if an entry is zero; `a` is then unchanged.
pub(crate) fn batch_inverse<F: Field>(a: &mut [F]) -> Result<(), DivisionByZero> {
    const CHUNK: usize = 1 << 10;
    if a.par_iter().any(Field::is_zero) {
        return Err(DivisionByZero);
    }
    a.par_chunks_mut(CHUNK).for_each(|chunk| {
        let mut prefix = Vec::with_capacity(chunk.len());
        let mut acc = F::one();
        for x in chunk.iter() {
            prefix.push(acc);
            acc *= x;
        }
        let mut inv = acc.inverse().expect("a product of non-zero entries");
        for (x, before) in chunk.iter_mut().zip(prefix).rev() {
            let next = inv * *x;
            *x = inv * before;
            inv = next;
        }
    });
    Ok(())
}

/// `n` uniformly random elements.
pub(crate) fn vec_rand<F: Field, R: Rng + ?Sized>(rng: &mut R, n: usize) -> Vec<F> {
    (0..n).map(|_| F::rand(rng)).collect()
}
