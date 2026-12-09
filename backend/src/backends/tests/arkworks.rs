//! Tests of the arkworks backends: pairings and prepared G2 keys.

use crate::backends::ArkBls12_381;
use crate::backends::{G2Points, PreComputation};
use crate::{Backend, Group, Pairing};
use ark_bls12_381::{Bls12_381, G1Projective, G2Projective};
use ark_ec::pairing::Pairing as ArkPairingEngine;
use ark_std::test_rng;
use std::panic::catch_unwind;

type C = ArkBls12_381;
type P = <C as Backend>::P;

/// `multi_pairing` is the sum of the pairings, with one final exponentiation.
#[test]
fn multi_pairing_matches_pairing_fold() {
    let mut rng = test_rng();
    for n in [0, 1, 2, 4] {
        let g1: Vec<G1Projective> = (0..n).map(|_| G1Projective::rand(&mut rng)).collect();
        let g2: Vec<G2Projective> = (0..n).map(|_| G2Projective::rand(&mut rng)).collect();
        let reference = g1
            .iter()
            .zip(&g2)
            .fold(<P as Pairing>::GT::zero(), |acc, (a, b)| {
                acc + P::pairing(a, b)
            });
        assert_eq!(P::multi_pairing(&g1, &g2), reference, "{n} pairs");
    }
}

/// `g2` declared as a key of the BLS12-381 backend.
fn arkworks_g2_key(g2: &[G2Projective]) -> G2Points<ArkBls12_381> {
    let affine = <ArkBls12_381 as Backend>::G2::to_affine_batch(g2);
    let key = G2Points::<ArkBls12_381>::keyed(affine, PreComputation::prepare);
    assert!(
        key.precomputed().is_some(),
        "a pairing backend keeps G2 preparations"
    );
    key
}

// The key's chunked pairing must equal one `multi_pairing` over all pairs, including at
// and around the chunk boundary and for no pairs at all.
#[test]
fn prepared_vec_dot_equals_multi_pairing() {
    let mut rng = test_rng();
    for n in [0, 1, 31, 32, 33, 70] {
        let g1: Vec<G1Projective> = (0..n).map(|_| G1Projective::rand(&mut rng)).collect();
        let g2: Vec<G2Projective> = (0..n).map(|_| G2Projective::rand(&mut rng)).collect();
        let chunked = ArkBls12_381::multi_pairing(&g1, &arkworks_g2_key(&g2));
        let whole = Bls12_381::multi_pairing(g1.clone(), g2.clone());
        assert_eq!(chunked, whole, "{n} pairs");
    }
}

// A length mismatch must panic, as `multi_pairing` does, whether or not the
// two sides fall into the same number of chunks: a zip of the chunks alone
// would drop the unmatched tail of (32, 33) or (32, 64), and return the
// identity for (0, n).
#[test]
fn prepared_vec_dot_rejects_unequal_lengths() {
    let mut rng = test_rng();
    for (n1, n2) in [
        (0, 1),
        (1, 0),
        (0, 40),
        (10, 20),
        (32, 33),
        (33, 32),
        (32, 64),
        (64, 32),
        (33, 64),
    ] {
        let g1: Vec<G1Projective> = (0..n1).map(|_| G1Projective::rand(&mut rng)).collect();
        let g2: Vec<G2Projective> = (0..n2).map(|_| G2Projective::rand(&mut rng)).collect();
        let key = arkworks_g2_key(&g2);
        let result = catch_unwind(|| ArkBls12_381::multi_pairing(&g1, &key));
        assert!(result.is_err(), "({n1}, {n2}) pairs were accepted");
    }
}
