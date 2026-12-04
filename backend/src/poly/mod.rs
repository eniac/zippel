//! Polynomials: concrete encodings, and sums of products of them kept unexpanded.

/// Concrete polynomial encodings (dense/sparse univariate, multilinear,
/// sparse multivariate) and the arithmetic defined over them.
pub mod variant;
/// Polynomials as sums of products of encoded factors.
pub mod virtual_polynomial;

/// Loops over at most this many table entries (or hypercube tails) run sequentially, larger
/// ones in parallel. The value is set by hand, not measured.
const PARALLEL_GRAIN: usize = 1 << 10;

/// The canonical form of a sparse list: `items` sorted by `key`, those with equal keys merged
/// into one by `merge`, then only those `keep` accepts (the non-zero ones).
pub(crate) fn canonical<T, K: Ord>(
    mut items: Vec<T>,
    key: impl Fn(&T) -> &K,
    merge: impl Fn(&mut T, T),
    keep: impl Fn(&T) -> bool,
) -> Vec<T> {
    items.sort_unstable_by(|a, b| key(a).cmp(key(b)));
    let mut out: Vec<T> = Vec::with_capacity(items.len());
    for item in items {
        match out.last_mut() {
            Some(last) if key(last) == key(&item) => merge(last, item),
            _ => out.push(item),
        }
    }
    out.retain(keep);
    out
}
