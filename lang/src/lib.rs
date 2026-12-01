//! Zippel surface language: parser, AST, and type system.
//!
//! This crate turns `.zippel` source text into a `ParsedModule` (symbolic sizes)
//! and then a `ConcreteModule` (concrete `usize` sizes), which the `graph` crate
//! lowers into DAG IR. It owns the language types (`UTyp` as parsed, `CTyp` concrete),
//! kind-directed inference, and the diagnostics reported for both.
#![feature(deref_patterns)]
#![feature(deref_pure_trait)]
#![allow(clippy::result_large_err)]
// Unit tests live in a `#[cfg(test)]` module, apart from the code they test.
#![warn(clippy::tests_outside_test_module)]

// Allow proc-macro generated code to reference `lang::diagnostic::...`
// even when the derive is used inside the `lang` crate itself.
extern crate self as lang;

/// Untyped/typed abstract syntax: modules, declarations, expressions, spans.
pub mod ast;
pub mod diagnostic;
mod display;
/// Gensym-backed identifiers: `Tid` for size/type variables, `Vid` for values.
pub mod id;
pub mod parser;
pub mod semantic;
#[cfg(any(test, feature = "testing"))]
pub mod testing;

/// Source-level types, kinds, least-upper-bounds, unification, and inference.
pub mod typ;
pub use ast::spanned::Spanned;
pub use lang_derive::stack_guard;
