//! Compile, execute and analyze cryptographic protocols written in Zippel.
//!
//! [`ParsedSource`] is a source file that parsed, with its size parameters.
//! [`ParsedSource::compile`] returns a joint [`CompiledProtocol`]. Explicit projection
//! produces a [`CompiledProver`] or [`CompiledVerifier`] ready to execute.
//! [`CompiledProtocol::prepare_analysis`] lowers relations and propagates qualifiers,
//! returning a [`PreparedAnalysis`] that can run several passes without further graph work.
//! All source and execution errors are returned to the caller; the library does not exit.
// Unit tests live in a `#[cfg(test)]` module, apart from the code they test.
#![warn(clippy::tests_outside_test_module)]

mod analysis;
mod compiler;
mod execution;

pub use analysis::{Analysis, PreparedAnalysis};
pub use compiler::{CompileError, CompileOptions, CompiledProtocol, ParsedSource};
pub use execution::{CompiledProver, CompiledVerifier};

// Re-export workspace crates so library users only need a dependency on zippel.
pub use analyses;
pub use backend;
pub use graph;
pub use lang;
pub use runtime;
pub use share;

use backend::{ArkConfig, Value, value_to_bytes};

/// Compute the total serialized size (in bytes) of a proof certificate.
pub fn proof_size_bytes<C: ArkConfig>(proof: &[Value<C>]) -> usize {
    proof
        .iter()
        .filter_map(|v| value_to_bytes(v).ok())
        .map(|b| b.len())
        .sum()
}

#[cfg(test)]
mod tests;
