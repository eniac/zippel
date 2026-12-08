//! Cross-verification against native baselines (see `docs/CROSS_VERIFY_PLAN.md`).
//!
//! Both sides of a cross-test draw the same fixed [`Challenges`] sequence. Zippel takes
//! it as a [`Challenger`]. A native that takes its sponge as a parameter takes it
//! directly, and libspartan takes it through its `ProofTranscript` trait. The other
//! vendored baselines get it from a transcript stand-in that test builds put in place
//! of their own ([`FixedChallengeTranscript`] for merlin,
//! [`FixedChallengeBlake2bTranscript`] for Dory; see [`crate::upstream`]). Benchmarks
//! keep the real transcripts. Fixed challenges check proof arithmetic and conversion,
//! not transcript binding.

use backend::{Backend, Field, Value};
use lang::id::Tid;
use rand::{RngCore, SeedableRng, rngs::StdRng};
use share::Ctx;
use std::path::PathBuf;
use zippel::runtime::Challenger;
use zippel::{CompileOptions, CompiledProver, CompiledVerifier, ParsedSource};

impl crate::upstream::libspartan::transcript::ProofTranscript for Challenges {
    fn append_message(&mut self, _: &'static [u8], _: &[u8]) {}

    fn challenge_scalar(
        &mut self,
        _: &'static [u8],
    ) -> crate::upstream::libspartan::scalar::Scalar {
        crate::upstream::libspartan::scalar::Scalar::from_bytes_wide(&self.next_bytes())
    }
}

/// Which implementation produces the proof in a cross-verification test.
#[derive(Clone, Copy)]
pub enum Direction {
    /// The native prover produces a proof for Zippel's verifier.
    NativeToZippel,
    /// Zippel's prover produces a proof for the native verifier.
    ZippelToNative,
}

/// `examples/<name>/<name>.zippel`, compiled at `sizes` and projected.
///
/// # Panics
/// If the example fails to load, compile or project.
pub fn compile<C: Backend>(
    name: &str,
    sizes: &[(&str, usize)],
) -> (CompiledProver<C>, CompiledVerifier<C>) {
    let path =
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(format!("../examples/{name}/{name}.zippel"));
    let mut ctx = Ctx::new();
    for (name, size) in sizes {
        ctx.insert(&Tid::new(name), size);
    }
    let protocol = ParsedSource::load(&path)
        .expect("parse protocol")
        .compile::<C>(&ctx, CompileOptions::default())
        .expect("compile protocol");
    (
        protocol.project_prover(),
        protocol.project_verifier().expect("project verifier"),
    )
}

/// A seeded challenge sequence. Each challenge is the next `BYTES` bytes reduced modulo
/// the field order, so every field implementation gets the same element. `BYTES` is what
/// the native's transcript squeezes per challenge: 64 for most, 24 for PARI, which
/// reduces its own 24 bytes from [`FixedChallengeTranscript`].
#[derive(Clone)]
pub struct Challenges<const BYTES: usize = 64>(StdRng);

/// The constructors make 64-byte sequences only, so `Challenges::seeded(..)` needs no
/// annotation; [`Self::squeezing`] changes the width.
impl Challenges {
    /// The sequence for `seed`.
    #[must_use]
    pub fn seeded(seed: u64) -> Self {
        Self(StdRng::seed_from_u64(seed))
    }

    /// The same sequence, drawing `B` bytes per challenge.
    #[must_use]
    pub fn squeezing<const B: usize>(self) -> Challenges<B> {
        Challenges(self.0)
    }
}

impl<const BYTES: usize> Challenges<BYTES> {

    /// The bytes of the next challenge.
    #[must_use]
    pub fn next_bytes(&mut self) -> [u8; BYTES] {
        let mut bytes = [0; BYTES];
        self.0.fill_bytes(&mut bytes);
        bytes
    }

    /// Fills `dest` with the next bytes of the sequence: a `BYTES`-byte request is exactly
    /// [`Self::next_bytes`].
    fn fill(&mut self, dest: &mut [u8]) {
        self.0.fill_bytes(dest);
    }

    /// The next challenge, in an arkworks field.
    pub fn next_scalar<F: ark_ff::PrimeField>(&mut self) -> F {
        F::from_le_bytes_mod_order(&self.next_bytes())
    }
}

/// What the vendored baselines' merlin `Transcript` is in test builds (see
/// [`crate::upstream::fiat_shamir`]): merlin's methods, with messages ignored and every
/// challenge drawn from a fresh [`Challenges::default`] sequence.
#[derive(Clone)]
pub struct FixedChallengeTranscript(Challenges);

impl FixedChallengeTranscript {
    /// A transcript at the start of the sequence; the label is ignored.
    #[must_use]
    pub fn new(_label: &'static [u8]) -> Self {
        Self(Challenges::default())
    }

    /// Ignored: the challenges do not depend on the messages.
    pub fn append_message(&mut self, _label: &'static [u8], _message: &[u8]) {}

    /// Ignored: the challenges do not depend on the messages.
    pub fn append_u64(&mut self, _label: &'static [u8], _x: u64) {}

    /// The next `dest.len()` bytes of the sequence.
    pub fn challenge_bytes(&mut self, _label: &'static [u8], dest: &mut [u8]) {
        self.0.fill(dest);
    }
}

/// What the Dory port's `Blake2bTranscript` is in test builds (see
/// [`crate::upstream::dory`]): its methods, with messages ignored and every challenge
/// drawn from a fresh [`Challenges::default`] sequence.
#[derive(Clone)]
pub struct FixedChallengeBlake2bTranscript(Challenges);

impl FixedChallengeBlake2bTranscript {
    /// A transcript at the start of the sequence; the label is ignored.
    #[must_use]
    pub fn new(_domain_label: &[u8]) -> Self {
        Self(Challenges::default())
    }

    /// Ignored: the challenges do not depend on the messages.
    pub fn append_serde<S: ark_serialize::CanonicalSerialize>(&mut self, _label: &[u8], _s: &S) {}

    /// The next challenge.
    pub fn challenge_scalar(&mut self, _label: &[u8]) -> ark_bls12_381::Fr {
        self.0.next_scalar()
    }
}

/// The sequence the vendored transcripts draw from.
impl Default for Challenges {
    fn default() -> Self {
        Self::seeded(0)
    }
}

/// Zippel's absorbed values are ignored: the challenges are fixed.
impl<C: Backend, const BYTES: usize> Challenger<C> for Challenges<BYTES> {
    fn instance(&mut self, _: &Value<C>, _: &backend::ATyp) {}

    fn message(&mut self, _: &Value<C>, _: &backend::ATyp) {}

    fn challenge(&mut self) -> Value<C> {
        Value::Scalar(C::F::from_le_bytes_mod_order(&self.next_bytes()))
    }
}

/// For natives that take their sponge as a parameter (arkworks'
/// `CryptographicSponge`): absorbs are ignored, and field elements are the sequence.
impl ark_crypto_primitives::sponge::CryptographicSponge for Challenges {
    type Config = ();

    fn new((): &()) -> Self {
        Self::default()
    }

    fn absorb(&mut self, _: &impl ark_crypto_primitives::sponge::Absorb) {}

    fn squeeze_bytes(&mut self, num_bytes: usize) -> Vec<u8> {
        let mut bytes = vec![0; num_bytes];
        self.0.fill_bytes(&mut bytes);
        bytes
    }

    fn squeeze_bits(&mut self, num_bits: usize) -> Vec<bool> {
        let bytes = self.squeeze_bytes(num_bits.div_ceil(8));
        (0..num_bits)
            .map(|i| bytes[i / 8] >> (i % 8) & 1 == 1)
            .collect()
    }

    fn squeeze_field_elements<F: ark_ff::PrimeField>(&mut self, num_elements: usize) -> Vec<F> {
        (0..num_elements).map(|_| self.next_scalar()).collect()
    }
}
