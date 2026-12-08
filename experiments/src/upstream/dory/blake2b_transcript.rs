//! Transcript (blake2b_transcript.rs). Test builds use
//! `crate::cross::FixedChallengeBlake2bTranscript` in its place (see `mod.rs`).

use ark_bls12_381::Fr;
use ark_ff::{BigInteger, PrimeField, Zero};
use ark_serialize::CanonicalSerialize;
use blake2::Blake2b512;
use digest::Digest;

#[derive(Clone)]
pub struct Blake2bTranscript {
    hasher: Blake2b512,
}

impl Blake2bTranscript {
    pub fn new(domain_label: &[u8]) -> Self {
        let mut hasher = Blake2b512::default();
        hasher.update(domain_label);
        Self { hasher }
    }

    fn append_bytes(&mut self, label: &[u8], bytes: &[u8]) {
        self.hasher.update(label);
        self.hasher.update((bytes.len() as u64).to_le_bytes());
        self.hasher.update(bytes);
    }

    /// `append_serde`: compressed serialization.
    pub fn append_serde<S: CanonicalSerialize>(&mut self, label: &[u8], s: &S) {
        let mut bytes = Vec::new();
        s.serialize_compressed(&mut bytes)
            .expect("serialization should not fail");
        self.append_bytes(label, &bytes);
    }

    pub fn append_field(&mut self, label: &[u8], x: &Fr) {
        self.append_bytes(label, &x.into_bigint().to_bytes_le());
    }

    pub fn challenge_scalar(&mut self, label: &[u8]) -> Fr {
        self.hasher.update(label);
        let repr = self.hasher.clone().finalize().to_vec();
        let fe = Fr::from_le_bytes_mod_order(&repr);
        assert!(!fe.is_zero(), "Challenge scalar cannot be zero");
        self.hasher.update(&repr);
        fe
    }
}
