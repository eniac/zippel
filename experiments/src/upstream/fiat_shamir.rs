//! The Fiat–Shamir transcript of the vendored baselines built on merlin.
//!
//! Ordinary builds (the benchmarks) use merlin's `Transcript` itself. Test builds use
//! [`crate::cross::FixedChallengeTranscript`], whose challenges are the fixed
//! [`crate::cross::Challenges`] sequence that Zippel's side draws too, so each side can
//! verify the other's proofs. A vendored file differs from upstream only in importing
//! `Transcript` from here instead of from merlin.

#[cfg(not(test))]
pub use merlin::Transcript;

#[cfg(test)]
pub use crate::cross::FixedChallengeTranscript as Transcript;
