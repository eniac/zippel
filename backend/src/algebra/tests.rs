//! Tests of the field algorithms every backend shares, against arkworks.

use crate::Field;
use crate::algebra::{batch_inverse, radix2};
use ark_bls12_381::Fr;
use ark_std::test_rng;

/// `batch_inverse` inverts every entry as scalar inversion does (across its chunk boundaries),
/// and a zero entry is an error that leaves the input unchanged.
#[test]
fn batch_inverse_agrees_with_scalar_inverse() {
    let mut rng = test_rng();
    let values: Vec<Fr> = (0..2500)
        .map(|_| {
            loop {
                let x = Fr::rand(&mut rng);
                if !x.is_zero() {
                    break x;
                }
            }
        })
        .collect();

    let mut inverses = values.clone();
    batch_inverse(&mut inverses).unwrap();
    let expected: Vec<Fr> = values.iter().map(|v| v.inverse().unwrap()).collect();
    assert_eq!(inverses, expected);

    let mut with_zero = values.clone();
    with_zero[1234] = Fr::zero();
    let before = with_zero.clone();
    assert!(batch_inverse(&mut with_zero).is_err());
    assert_eq!(with_zero, before, "a failed inversion leaves the input");
}

/// The generic radix-2 FFT (the default `Field::fft`, used by backends with no
/// FFT of their own) agrees with arkworks' and inverts.
#[test]
fn radix2_fft_matches_arkworks() {
    let mut rng = test_rng();
    for log_n in 0..=10 {
        let a: Vec<Fr> = (0..1 << log_n).map(|_| Fr::rand(&mut rng)).collect();
        let mut ours = a.clone();
        radix2(&mut ours, false);
        let mut theirs = a.clone();
        Fr::fft(&mut theirs);
        assert_eq!(ours, theirs, "n = 2^{log_n}");
        radix2(&mut ours, true);
        assert_eq!(ours, a, "n = 2^{log_n}");
    }
}
