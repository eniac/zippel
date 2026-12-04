use ark_ff::{One, UniformRand, Zero};
use backend::{ArkBls12_381, Backend, Value};
use lang::id::Vid;
use share::Ctx;

use crate::common::{self, size};

/// `v = X^D` (monic) and `p = v * q` for a random `q` of degree `S - D`.
fn make_inputs(sizes: &Ctx<lang::id::Tid, usize>) -> Ctx<Vid, Value<ArkBls12_381>> {
    type F = <ArkBls12_381 as Backend>::F;
    let mut rng = rand::rngs::OsRng;
    let (n, d) = (size(sizes, "S"), size(sizes, "D"));

    let mut v_coeffs = vec![F::zero(); d + 1];
    v_coeffs[d] = F::one();
    let q_coeffs: Vec<F> = (0..=n - d).map(|_| F::rand(&mut rng)).collect();
    let mut p_coeffs = vec![F::zero(); d];
    p_coeffs.extend(&q_coeffs);

    Ctx::<Vid, Value<ArkBls12_381>>::from_iter([
        (
            Vid("p".to_string()),
            Value::vec_scalar(p_coeffs).value_poly(),
        ),
        (
            Vid("v".to_string()),
            Value::vec_scalar(v_coeffs).value_poly(),
        ),
    ])
}

pub fn spec() -> common::ExampleSpec<ArkBls12_381> {
    common::ExampleSpec {
        source: "examples/zerocheck/zerocheck.zippel",
        run_defaults: &[("S", 524_288), ("D", 524_288)],
        analysis_defaults: &[("S", 1), ("D", 1)],
        validate: None,
        make_inputs,
        analyses: &[common::Analysis::Completeness],
    }
}
