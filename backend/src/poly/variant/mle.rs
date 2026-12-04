//! Multilinear extensions as evaluation tables over the boolean hypercube: dense (`2^n`
//! values) or sparse (the non-zero `(index, value)` entries, by index; an unlisted one is
//! zero). Variable `i` is bit `i` of an index.
//!
//! Each operation reads the table alone. Sparse-input results are encoded by their actual
//! density, with dense scratch tables bounded by the number of stored input entries.

use crate::Field;
use crate::poly::canonical;
use rayon::iter::Either;
use rayon::prelude::*;
use std::borrow::Cow;
use std::collections::HashMap;
use std::ops::Range;

use super::{PolyVariant, fixed_index_for_var};
use crate::poly::PARALLEL_GRAIN;

/// The number of values of a table over `num_vars` variables, `2^num_vars`.
///
/// # Panics
/// Panics if it overflows `usize`.
pub(crate) fn table_len(num_vars: usize) -> usize {
    u32::try_from(num_vars)
        .ok()
        .and_then(|n| 1usize.checked_shl(n))
        .expect("2^num_vars overflows usize")
}

/// A multilinear extension by its values on the boolean hypercube: `2^num_vars` of them,
/// variable `i` being bit `i` of an index.
#[derive(Debug, Clone, Hash, PartialEq, Eq)]
pub struct DenseMle<F> {
    num_vars: usize,
    evals: Vec<F>,
}

impl<F> DenseMle<F> {
    /// The MLE over `num_vars` variables with table `evals`.
    ///
    /// # Panics
    /// Panics unless `evals` has `2^num_vars` entries.
    pub fn new(num_vars: usize, evals: Vec<F>) -> Self {
        assert_eq!(
            evals.len(),
            table_len(num_vars),
            "an MLE over {num_vars} variables has 2^{num_vars} values"
        );
        Self { num_vars, evals }
    }

    /// The number of variables.
    pub fn num_vars(&self) -> usize {
        self.num_vars
    }

    /// The `2^num_vars` values.
    pub fn evals(&self) -> &[F] {
        &self.evals
    }
}

/// A multilinear extension by its non-zero entries on the boolean hypercube: `(index,
/// value)` pairs sorted by index, each index once and below `2^num_vars` (variable `i` being
/// bit `i`), each value non-zero; an unlisted index is zero. Operations cost in the number of
/// entries rather than `2^num_vars` (Spartan's R1CS matrices: `2·log N` variables, about
/// `3·N` entries).
#[derive(Debug, Clone, Hash, PartialEq, Eq)]
pub struct SparseMle<F> {
    num_vars: usize,
    entries: Vec<(usize, F)>,
}

impl<F: Field> SparseMle<F> {
    /// The MLE over `num_vars` variables with these entries, in any order: an index listed
    /// twice takes the sum.
    ///
    /// # Panics
    /// Panics if an index is not below `2^num_vars`.
    pub fn new(num_vars: usize, entries: Vec<(usize, F)>) -> Self {
        let len = table_len(num_vars);
        if let Some((index, _)) = entries.iter().find(|(i, _)| *i >= len) {
            panic!("index {index} outside the table of 2^{num_vars} entries");
        }
        Self {
            num_vars,
            entries: canonical(
                entries,
                |(i, _)| i,
                |(_, sum), (_, v)| *sum += v,
                |(_, v)| !v.is_zero(),
            ),
        }
    }
}

impl<F> SparseMle<F> {
    /// The number of variables.
    pub fn num_vars(&self) -> usize {
        self.num_vars
    }

    /// The `(index, value)` entries.
    pub fn entries(&self) -> &[(usize, F)] {
        &self.entries
    }
}

/// A multilinear extension's table, by encoding.
#[derive(Clone, Copy)]
pub(crate) enum Table<'a, F> {
    /// All `2^n` values.
    Dense(&'a [F]),
    /// The non-zero `(index, value)` entries, by index (a [`SparseMle`]'s).
    Sparse(&'a [(usize, F)]),
}

/// A sparse result is kept while its non-zero entries fill at most `1 / SPARSE_MAX_FILL` of
/// its `2^num_vars` indices; a fuller table is cheaper dense, as a sparse entry stores an
/// index beside its value and is read through a lookup.
const SPARSE_MAX_FILL: usize = 4;

/// Temporary dense tables use at most this many field elements per stored input entry: a
/// memory budget (scratch within a small multiple of the input's own storage), set by hand and
/// not measured as a speed threshold; independent of the result's density threshold.
const DENSE_SCRATCH_FACTOR: usize = 4;

/// The MLE over `num_vars` variables with the given `count` entries (an index listed twice
/// takes the sum), encoded by density: a `SparseMle` while it is sparse enough (see
/// [`SPARSE_MAX_FILL`]), else a `DenseMle`. Dense scratch storage is bounded by `count`; the
/// result's encoding depends only on its non-zero values.
fn from_entries<F: Field>(
    num_vars: usize,
    count: usize,
    entries: impl IntoIterator<Item = (usize, F)>,
) -> PolyVariant<F> {
    enum Accumulated<F> {
        Dense(Vec<F>),
        Sparse(HashMap<usize, F>),
    }

    let entries = entries.into_iter();
    let len = table_len(num_vars);
    let mut sums = if len <= count.saturating_mul(DENSE_SCRATCH_FACTOR) {
        Accumulated::Dense(accumulate_dense(len, entries))
    } else {
        let mut sums: HashMap<usize, F> = HashMap::new();
        for (i, v) in entries {
            *sums.entry(i).or_insert_with(F::zero) += v;
        }
        Accumulated::Sparse(sums)
    };
    let nonzero = match &mut sums {
        Accumulated::Dense(values) => values.iter().filter(|v| !v.is_zero()).count(),
        Accumulated::Sparse(entries) => {
            entries.retain(|_, v| !v.is_zero());
            entries.len()
        }
    };
    if nonzero.saturating_mul(SPARSE_MAX_FILL) > len {
        let values = match sums {
            Accumulated::Dense(values) => values,
            Accumulated::Sparse(entries) => accumulate_dense(len, entries),
        };
        return PolyVariant::dense_mle(num_vars, values);
    }
    let evals = match sums {
        Accumulated::Dense(values) => values
            .into_iter()
            .enumerate()
            .filter(|(_, v)| !v.is_zero())
            .collect(),
        // `SparseMle::new` sorts them.
        Accumulated::Sparse(entries) => entries.into_iter().collect(),
    };
    PolyVariant::SparseMle(SparseMle::new(num_vars, evals))
}

/// The dense table of the sparse entries `evals` over `num_vars` variables.
pub(super) fn to_dense<F: Field>(num_vars: usize, evals: &[(usize, F)]) -> Vec<F> {
    let mut dense = vec![F::zero(); table_len(num_vars)];
    for &(i, v) in evals {
        dense[i] = v;
    }
    dense
}

/// `constant + Σ c·f` over the tables `terms`, all over `num_vars` variables: every
/// entry accumulated together, the result encoded by its density ([`from_entries`]).
pub(crate) fn sum<F: Field>(
    num_vars: usize,
    constant: F,
    terms: &[(F, Table<'_, F>)],
) -> PolyVariant<F> {
    let len = table_len(num_vars);
    let constants = if constant.is_zero() { 0 } else { len };
    let count = constants + terms.iter().map(|(_, t)| t.stored_len()).sum::<usize>();
    let entries = terms
        .iter()
        .flat_map(|&(c, table)| table.entries().map(move |(i, v)| (i, c * v)))
        .chain((0..constants).map(move |i| (i, constant)));
    from_entries(num_vars, count, entries)
}

/// One table summed over the variables outside a range: a dense table's sums, one per kept
/// index, or a sparse table's entries (their kept bits read as they are added).
enum Summed<'a, F> {
    Dense(Vec<F>),
    Sparse(&'a [(usize, F)]),
}

/// `constant + Σ c·t` over `terms` (tables over `num_vars` variables) summed over every
/// Boolean assignment to the variables outside `keep`: a table over the `keep.len()` kept
/// variables, encoded by density ([`from_entries`]). A dense table is summed in parallel: into
/// per-thread tables while the result has at most [`PARALLEL_GRAIN`] entries, else one result
/// entry per task; a sparse one entry by entry.
pub(crate) fn sum_outside<F: Field>(
    num_vars: usize,
    constant: F,
    terms: &[(F, Table<'_, F>)],
    keep: &Range<usize>,
) -> PolyVariant<F> {
    let kept = keep.len();
    let len = table_len(kept);
    let tails = table_len(num_vars - kept);
    // The kept bits of index `i`, and the index with kept bits `j` and the others `tail`.
    let project = |i: usize| (i >> keep.start) & (len - 1);
    let spread = |j: usize, tail: usize| {
        let low = tail & ((1 << keep.start) - 1);
        low | (j << keep.start) | ((tail >> keep.start) << keep.end)
    };
    let dense_sums = |values: &[F]| -> Vec<F> {
        if len <= PARALLEL_GRAIN {
            values
                .par_iter()
                .enumerate()
                .with_min_len(PARALLEL_GRAIN)
                .fold(
                    || vec![F::zero(); len],
                    |mut acc, (i, v)| {
                        acc[project(i)] += v;
                        acc
                    },
                )
                .reduce(
                    || vec![F::zero(); len],
                    |mut a, b| {
                        a.iter_mut().zip(b).for_each(|(x, y)| *x += y);
                        a
                    },
                )
        } else {
            (0..len)
                .into_par_iter()
                .map(|j| (0..tails).map(|tail| values[spread(j, tail)]).sum())
                .collect()
        }
    };
    let constants = if constant.is_zero() { 0 } else { len };
    let tail_constant = constant * F::from(tails as u64);
    let summed: Vec<(F, Summed<'_, F>)> = terms
        .iter()
        .map(|&(c, table)| match table {
            Table::Dense(values) => (c, Summed::Dense(dense_sums(values))),
            Table::Sparse(entries) => (c, Summed::Sparse(entries)),
        })
        .collect();
    let count = constants
        + summed
            .iter()
            .map(|(_, s)| match s {
                Summed::Dense(sums) => sums.len(),
                Summed::Sparse(entries) => entries.len(),
            })
            .sum::<usize>();
    let entries = summed
        .iter()
        .flat_map(|(c, s)| {
            let c = *c;
            match s {
                Summed::Dense(sums) => {
                    Either::Left(sums.iter().enumerate().map(move |(j, v)| (j, c * v)))
                }
                Summed::Sparse(entries) => {
                    Either::Right(entries.iter().map(move |&(i, v)| (project(i), c * v)))
                }
            }
        })
        .chain((0..constants).map(move |j| (j, tail_constant)));
    from_entries(kept, count, entries)
}

/// [`sum`] as its dense table of `2^num_vars` values.
pub(crate) fn dense_sum<F: Field>(
    num_vars: usize,
    constant: F,
    terms: &[(F, Table<'_, F>)],
) -> Vec<F> {
    match terms {
        [(c, table)] if constant.is_zero() && c.is_one() => table.to_dense(num_vars),
        _ => {
            let mut values = vec![constant; table_len(num_vars)];
            for &(c, table) in terms {
                table.entries().for_each(|(i, v)| values[i] += c * v);
            }
            values
        }
    }
}

impl<'a, F: Field> Table<'a, F> {
    /// The value every one of the `len` entries has, if they are all equal (an empty sparse
    /// table's is zero).
    pub(crate) fn constant(self, len: usize) -> Option<F> {
        match self {
            Table::Dense([first, rest @ ..]) => rest.iter().all(|v| v == first).then_some(*first),
            Table::Dense([]) => None,
            Table::Sparse([]) => Some(F::zero()),
            Table::Sparse(entries @ [(_, first), ..]) => {
                (entries.len() == len && entries.iter().all(|(_, v)| v == first)).then_some(*first)
            }
        }
    }

    /// All `2^num_vars` values, a sparse table's unlisted ones zero.
    pub(crate) fn to_dense(self, num_vars: usize) -> Vec<F> {
        match self {
            Table::Dense(values) => values.to_vec(),
            Table::Sparse(entries) => to_dense(num_vars, entries),
        }
    }

    /// The number of values stored.
    fn stored_len(&self) -> usize {
        match self {
            Table::Dense(values) => values.len(),
            Table::Sparse(entries) => entries.len(),
        }
    }

    /// The stored `(index, value)` pairs: every value of a dense table, the entries of a
    /// sparse one.
    fn entries(self) -> impl Iterator<Item = (usize, F)> + 'a {
        match self {
            Table::Dense(values) => Either::Left(values.iter().copied().enumerate()),
            Table::Sparse(entries) => Either::Right(entries.iter().copied()),
        }
    }
}

/// The extension at `point`, which fixes every variable.
pub(super) fn evaluate<F: Field>(table: Table<'_, F>, point: &[F]) -> F {
    match table {
        Table::Dense(values) => evaluate_block(values, point),
        Table::Sparse(evals) => {
            let weights = EqualityWeights::new(point, evals.len());
            evals.par_iter().map(|&(i, v)| weights.apply(i, v)).sum()
        }
    }
}

/// The dense table of `len` values summing `entries` by index.
fn accumulate_dense<F: Field>(len: usize, entries: impl IntoIterator<Item = (usize, F)>) -> Vec<F> {
    let mut out = vec![F::zero(); len];
    for (i, v) in entries {
        out[i] += v;
    }
    out
}

enum EqualityWeights<'a, F> {
    Table(Vec<F>),
    Factors { point: &'a [F], one_minus: Vec<F> },
}

impl<'a, F: Field> EqualityWeights<'a, F> {
    fn new(point: &'a [F], entries: usize) -> Self {
        if Self::table_pays_off(point.len(), entries) {
            Self::Table(Self::table(point))
        } else {
            Self::Factors {
                point,
                one_minus: point.iter().map(|r| F::one() - r).collect(),
            }
        }
    }

    fn apply(&self, index: usize, value: F) -> F {
        match self {
            Self::Table(weights) => value * weights[index & (weights.len() - 1)],
            Self::Factors { point, one_minus } => (0..point.len()).fold(value, |acc, j| {
                acc * if (index >> j) & 1 == 1 {
                    point[j]
                } else {
                    one_minus[j]
                }
            }),
        }
    }

    /// Whether the table of `2^k` weights for a `k`-coordinate point costs no more than the
    /// direct calculation for `entries` entries: its storage within the scratch budget
    /// ([`DENSE_SCRATCH_FACTOR`]) and its `2^k` multiplications within the direct ones'
    /// `k - 1` per entry.
    fn table_pays_off(k: usize, entries: usize) -> bool {
        u32::try_from(k)
            .ok()
            .and_then(|k| 1usize.checked_shl(k))
            .is_some_and(|len| {
                len <= entries.saturating_mul(DENSE_SCRATCH_FACTOR)
                    && len <= entries.saturating_mul(k.saturating_sub(1))
            })
    }

    /// `eq(point, i)` for every low-bit index; each pair takes one multiplication.
    fn table(point: &[F]) -> Vec<F> {
        let mut weights = Vec::with_capacity(1 << point.len());
        weights.push(F::one());
        for &r in point {
            let half = weights.len();
            weights.resize(half * 2, F::zero());
            for i in 0..half {
                let right = weights[i] * r;
                weights[half + i] = right;
                weights[i] -= right;
            }
        }
        weights
    }
}

/// The extension over `num_vars` variables with every variable outside `free` fixed to the
/// next value of `fixed` (see [`fixed_index_for_var`]), the free ones kept in order; `free`
/// is non-empty.
///
/// A dense table fixed only to 0s and 1s is read off directly. Otherwise its high fixed
/// variables are folded away ([`fix_high`]), then its low ones block by block: entry `j` of
/// the result is the block `values[j·2^k..(j+1)·2^k]` evaluated at the `k` low fixed values.
/// A sparse table weighs each entry by `eq(fixed, its fixed bits)` and adds it to the entry
/// of its free bits (through a shared equality table when only low variables are fixed and
/// that is cheaper, see [`EqualityWeights`]).
pub(super) fn restrict<F: Field>(
    num_vars: usize,
    table: Table<'_, F>,
    free: &Range<usize>,
    fixed: &[F],
) -> PolyVariant<F> {
    let free_len = free.len();
    let (low, high) = fixed.split_at(free.start);
    match table {
        Table::Dense(values) => {
            let table = match boolean(fixed) {
                Some(bits) => restrict_to_bits(num_vars, values, free, &bits),
                None => {
                    let folded: Cow<'_, [F]> = if high.is_empty() {
                        Cow::Borrowed(values)
                    } else {
                        Cow::Owned(fix_high(values, high))
                    };
                    if low.is_empty() {
                        folded.into_owned()
                    } else {
                        folded
                            .par_chunks(1 << low.len())
                            .map(|block| evaluate_block(block, low))
                            .collect()
                    }
                }
            };
            PolyVariant::dense_mle(free_len, table)
        }
        Table::Sparse(entries) if high.is_empty() => {
            let weights = EqualityWeights::new(low, entries.len());
            from_entries(
                free_len,
                entries.len(),
                entries
                    .iter()
                    .map(|&(i, v)| (i >> low.len(), weights.apply(i, v))),
            )
        }
        Table::Sparse(entries) => from_entries(
            free_len,
            entries.len(),
            restricted_entries(num_vars, entries.iter().copied(), free, fixed),
        ),
    }
}

/// The table at the free variables' bits when every fixed variable is 0 or 1 (`bits`): each
/// output entry is one input entry.
fn restrict_to_bits<F: Field>(
    num_vars: usize,
    values: &[F],
    free: &Range<usize>,
    bits: &[bool],
) -> Vec<F> {
    let entry = |free_idx: usize| {
        let mut idx = 0usize;
        for var in 0..num_vars {
            let bit = match fixed_index_for_var(free, var) {
                None => (free_idx >> (var - free.start)) & 1 == 1,
                Some(i) => bits[i],
            };
            idx |= usize::from(bit) << var;
        }
        values[idx]
    };
    let len = 1usize << free.len();
    if len <= PARALLEL_GRAIN {
        (0..len).map(entry).collect()
    } else {
        (0..len).into_par_iter().map(entry).collect()
    }
}

/// The table with its high `point.len()` variables fixed to `point`, the low ones kept in
/// order: the highest variable at a time, each fold combining the table's halves as
/// `lo + r·(hi - lo)`. Scratch is at most half the input.
///
/// # Panics
/// Panics if `point` is empty (no variable to fix).
fn fix_high<F: Field>(values: &[F], point: &[F]) -> Vec<F> {
    let (&r, rest) = point.split_last().expect("a point to fix");
    let (lo, hi) = values.split_at(values.len() / 2);
    let mut out: Vec<F> = lo
        .par_iter()
        .zip(hi)
        .with_min_len(PARALLEL_GRAIN)
        .map(|(&a, &b)| a + r * (b - a))
        .collect();
    for &r in rest.iter().rev() {
        let half = out.len() / 2;
        let (lo, hi) = out.split_at_mut(half);
        lo.par_iter_mut()
            .zip(&*hi)
            .with_min_len(PARALLEL_GRAIN)
            .for_each(|(a, &b)| *a += r * (b - *a));
        out.truncate(half);
    }
    out.shrink_to_fit();
    out
}

/// Each entry weighted by the fixed variables' values and moved to its index among the free
/// variables; entries landing on the same index are to be summed.
fn restricted_entries<'a, F: Field>(
    num_vars: usize,
    entries: impl Iterator<Item = (usize, F)> + 'a,
    free: &'a Range<usize>,
    fixed: &'a [F],
) -> impl Iterator<Item = (usize, F)> + 'a {
    entries.map(move |(idx, value)| {
        let mut free_idx = 0usize;
        let mut factor = value;
        for var in 0..num_vars {
            let bit = (idx >> var) & 1 == 1;
            match fixed_index_for_var(free, var) {
                None => free_idx |= usize::from(bit) << (var - free.start),
                Some(i) => factor *= if bit { fixed[i] } else { F::one() - fixed[i] },
            }
        }
        (free_idx, factor)
    })
}

/// `values` as bits when each is 0 or 1.
fn boolean<F: Field>(values: &[F]) -> Option<Vec<bool>> {
    values
        .iter()
        .map(|v| {
            if v.is_zero() {
                Some(false)
            } else if v.is_one() {
                Some(true)
            } else {
                None
            }
        })
        .collect()
}

/// The extension of `block` (`2^point.len()` values) at `point`: the halves on the last
/// variable, combined.
fn evaluate_block<F: Field>(block: &[F], point: &[F]) -> F {
    let Some((&r, rest)) = point.split_last() else {
        return block[0];
    };
    let (lo, hi) = block.split_at(block.len() / 2);
    let (a, b) = if block.len() > PARALLEL_GRAIN {
        rayon::join(|| evaluate_block(lo, rest), || evaluate_block(hi, rest))
    } else {
        (evaluate_block(lo, rest), evaluate_block(hi, rest))
    };
    a + r * (b - a)
}
