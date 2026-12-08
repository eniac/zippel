//! Native baseline implementations vendored for protocol comparisons.
//!
//! Each tree retains its provenance and local changes. Keep benchmark setup and
//! cross-verification adapters in the corresponding protocol harness.
//!
//! Cross-verification needs both sides to draw the same challenges, so test builds
//! swap a baseline's Fiat–Shamir transcript for a stand-in in [`crate::cross`] that
//! ignores messages and returns the fixed [`crate::cross::Challenges`] sequence. The
//! swap happens where the transcript type is named, never inside protocol code: merlin
//! users import `Transcript` from [`fiat_shamir`] instead of from merlin, and Dory's
//! `mod.rs` selects its `Blake2bTranscript`. Benchmarks (non-test builds) use the real
//! transcripts. libspartan is test-only and keeps real merlin, since its compatibility
//! tests exchange proofs with the crates.io crate; its cross-tests pass `Challenges`
//! through its `ProofTranscript` trait.

pub mod ark_spartan;
pub mod dekart;
pub mod dory;
pub mod fiat_shamir;
pub mod hyperplonk;
pub mod hyrax;
pub mod kzh;
#[cfg(test)]
pub(crate) mod libspartan;
pub mod pari;
pub mod pst13;
pub mod sumcheck;
