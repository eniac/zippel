//! Tests of IR operations: construction and the type each operation reports.

mod construction;
mod typ;

use crate::{ArkBls12_381, Backend, Field, Value};

/// The backend these tests run over.
type TestConfig = ArkBls12_381;

/// The scalar `n`.
fn scalar<C: Backend>(n: u64) -> Value<C> {
    Value::Scalar(C::F::from_usize(
        usize::try_from(n).expect("a small test scalar"),
    ))
}
