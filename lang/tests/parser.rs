//! Parser error snapshot tests.
//!
//! Each test parses a source with a common parse error and snapshots the
//! rendered diagnostic output. Snapshots live in `snapshots/parser/`.

mod common;

use common::{assert_snap, render_all};
use lang::ast::module::ParsedModule;
use lang::ast::{Exp, Size};
use lang::diagnostic::{Diagnostic, Severity};

const SNAP_DIR: &str = "snapshots/parser";

// ── Existing parse error snapshots ──────────────────────────────────────

#[test]
fn parse_error_missing_typevar_name() {
    let rendered = render_all("fn f<: Field>(instance a: F) -> F { a }");
    assert!(!rendered.is_empty(), "expected parse error");
    assert_snap!(SNAP_DIR, "parse_error_missing_typevar_name", rendered);
}

#[test]
fn parse_error_recovery_multiple() {
    let src = "fn f<: Field>(instance a: F) -> F { a }\n\
               fn g<F: Field>(instance a: F) -> F { a }\n\
               fn h<: Field>(instance a: F) -> F { a }";
    let rendered = render_all(src);
    let (module, _) = ParsedModule::parse(src);
    assert!(module.is_some(), "expected module to be built");
    assert_snap!(SNAP_DIR, "parse_error_recovery_multiple", rendered);
}

// ── New parse error snapshots ───────────────────────────────────────────

#[test]
fn parse_error_expression_boundary() {
    // `;` at the start of an expression — chumsky labels this "expression".
    let rendered = render_all("fn f<F: Field>(instance a: F) -> F { ; }");
    assert_snap!(SNAP_DIR, "parse_error_expression_boundary", rendered);
}

#[test]
fn parse_error_expression_interior() {
    // `a +` then `}` — interior failure retains raw expected patterns.
    let rendered = render_all("fn f<F: Field>(instance a: F) -> F { a + }");
    assert_snap!(SNAP_DIR, "parse_error_expression_interior", rendered);
}

#[test]
fn parse_error_type_boundary() {
    // `)` where a type is expected — chumsky labels this "type".
    let rendered = render_all("fn f<F: Field>(instance a: ) -> F { a }");
    assert_snap!(SNAP_DIR, "parse_error_type_boundary", rendered);
}

#[test]
fn parse_error_missing_rparen() {
    // Missing `)` before `->` in argument list.
    let rendered = render_all("fn f<F: Field>(instance a: F -> F { a }");
    assert_snap!(SNAP_DIR, "parse_error_missing_rparen", rendered);
}

#[test]
fn parse_error_missing_rbrace() {
    // Missing `}` at end of declaration body.
    let rendered = render_all("fn f<F: Field>(instance a: F) -> F { a");
    assert_snap!(SNAP_DIR, "parse_error_missing_rbrace", rendered);
}

#[test]
fn parse_error_missing_kind_in_tvar() {
    // `proto p<N: >` — missing kind after `:` in generic params.
    let rendered = render_all("proto p<N: >(instance a: F) where a == a { a }");
    assert_snap!(SNAP_DIR, "parse_error_missing_kind_in_tvar", rendered);
}

#[test]
fn parse_error_unexpected_token_after_fn() {
    // `fn f F: Field>` — missing `<` to open generics.
    let rendered = render_all("fn f F: Field>(instance a: F) -> F { a }");
    assert_snap!(SNAP_DIR, "parse_error_unexpected_token_after_fn", rendered);
}

#[test]
fn parse_error_missing_semi_in_where() {
    // `where a == b c == d` — missing `;` between where constraints.
    let rendered = render_all("proto p<F: Field>(instance a: F) where a == b c == d { () }");
    assert_snap!(SNAP_DIR, "parse_error_missing_semi_in_where", rendered);
}

#[test]
fn parse_error_type_alias_missing_eq() {
    // `type MyAlias F;` — missing `=` in type alias.
    let rendered = render_all("type MyAlias F;");
    assert_snap!(SNAP_DIR, "parse_error_type_alias_missing_eq", rendered);
}

#[test]
fn parse_error_type_alias_missing_semi() {
    // `type MyAlias = F` — missing `;` at end.
    let rendered = render_all("type MyAlias = F");
    assert_snap!(SNAP_DIR, "parse_error_type_alias_missing_semi", rendered);
}

// ── Numeric literal domains ─────────────────────────────────────────────

/// Expression literals keep every digit; size positions take exactly the values that fit in
/// `usize` and report an error located at the literal beyond it.
#[test]
fn numeric_literal_domain_boundaries() {
    use lang::diagnostic::Phase;
    use lang::parser::parse_decls;
    use num::BigUint;

    let parses = |src: &str| {
        let (decls, diags) = parse_decls(src);
        assert!(
            diags.is_empty(),
            "unexpected diagnostics for `{src}`: {diags:?}"
        );
        decls
    };
    for digits in ["34545435435435435435435", "4294967296"] {
        let mut decls = parses(&format!("fn f<F: Field>() -> F {{ {digits} }}"));
        let body = decls.remove(0).node.body.body().expect("a body");
        assert!(
            matches!(body.node(), Exp::Lit(Size::Lit(n)) if n.to_string() == digits),
            "{:?}",
            body.node()
        );
    }
    // A size above `u32::MAX` is still a valid 64-bit shape.
    if usize::BITS == 64 {
        parses("fn f<F: Field>(instance xs: [F; 4294967296]) -> F { xs[0] }");
    }
    parses("fn f<K: 7, F: Field>() -> F { 1 }");

    let too_big = (BigUint::from(usize::MAX) + 1u8).to_string();
    for src in [
        format!("fn f<F: Field>(instance xs: [F; {too_big}]) -> F {{ xs[0] }}"),
        format!("fn f<K: {too_big}, F: Field>() -> F {{ 1 }}"),
    ] {
        let (_, diags) = parse_decls(&src);
        let start = src.find(&too_big).unwrap();
        assert!(
            diags.iter().any(|d| d.phase == Phase::Parse
                && d.span == (start..start + too_big.len())
                && d.summary == "size literal exceeds target usize range"),
            "`{src}`: {diags:?}"
        );
    }
}

// ── Nested brackets ─────────────────────────────────────────────────────

/// `fn f` whose body binds `v` to `exp`.
fn body_with(exp: &str) -> String {
    format!("fn f<F: Field>(instance a: F) -> F {{ let _v = {exp}; a }}")
}

/// The error diagnostics of parsing `src`, except the missing `proto` (E0001).
fn parse_errors(src: &str) -> Vec<Diagnostic> {
    let (_, diags) = ParsedModule::parse(src);
    diags
        .into_iter()
        .filter(|d| d.severity == Severity::Error && d.code.as_deref() != Some("E0001"))
        .collect()
}

#[test]
fn nested_vectors_parse_in_linear_time() {
    // Each `[` used to be parsed twice, as a comprehension and then as a vector: 2^depth.
    let depth = 64;
    let src = body_with(&format!("{}a{}", "[".repeat(depth), "]".repeat(depth)));
    let errors = parse_errors(&src);
    assert!(errors.is_empty(), "{errors:?}");
    // A malformed element deep inside fails once, not at every level twice.
    let src = body_with(&format!("{}a +{}", "[".repeat(depth), "]".repeat(depth)));
    assert!(!parse_errors(&src).is_empty());
}

#[test]
fn bracket_forms() {
    for ok in [
        "[]",
        "[a]",
        "[a, a,]",
        "[a for x in [a]]",
        "[let y = a; y for x in [a]]",
    ] {
        let errors = parse_errors(&body_with(ok));
        assert!(errors.is_empty(), "{ok}: {errors:?}");
    }
    // A sequence is a comprehension body, never a vector element.
    assert!(!parse_errors(&body_with("[let y = a; y, a]")).is_empty());
}

// ── Range and bracket errors ────────────────────────────────────────────

/// `fn _f` over `x: [F; M]` whose body is `exp`, in a file with a `proto`.
fn indexed_body(exp: &str) -> String {
    format!(
        "fn _f<F: Field, M: Size>(instance x: [F; M]) -> F {{ {exp} }}\n\
         proto p<F: Field>(instance a: F) where a == a {{ verify(a == a) }}"
    )
}

#[test]
fn parse_error_range_bound_not_a_size() {
    let rendered = render_all(&indexed_body("x[f(M)..M]"));
    assert_snap!(SNAP_DIR, "parse_error_range_bound_not_a_size", rendered);
}

/// `exp` as the whole body of a function whose argument it need not read, in a file with a
/// `proto`.
fn whole_body(exp: &str) -> String {
    format!(
        "fn _f<F: Field, M: Size>(instance _x: [F; M]) -> F {{ {exp} }}\n\
         proto p<F: Field>(instance a: F) where a == a {{ verify(a == a) }}"
    )
}

// A range directly in a body has no enclosing bracket: its errors must still be the range's own.
#[test]
fn parse_error_range_bound_not_a_size_in_body() {
    let rendered = render_all(&whole_body("0..(M ++ M)"));
    assert_snap!(
        SNAP_DIR,
        "parse_error_range_bound_not_a_size_in_body",
        rendered
    );
}

#[test]
fn parse_error_range_chain() {
    let rendered = render_all(&whole_body("0..M..M"));
    assert_snap!(SNAP_DIR, "parse_error_range_chain", rendered);
}

/// A bound with an operator sizes lack, `%` included, is not a size; a range is not a bound.
#[test]
fn range_bound_errors() {
    for (exp, expected) in [
        ("0..(M ++ M)", "a range bound is a size"),
        ("0..M % 2", "a range bound is a size"),
        ("0..M..M", "`..` does not chain"),
        ("(0..M)..M", "`..` does not chain"),
    ] {
        let errors = parse_errors(&whole_body(exp));
        assert!(
            errors.len() == 1 && errors[0].summary.starts_with(expected),
            "{exp}: {errors:?}"
        );
    }
}

#[test]
fn parse_error_comma_without_stepped_range() {
    let rendered = render_all(&indexed_body("x[0, 1]"));
    assert_snap!(
        SNAP_DIR,
        "parse_error_comma_without_stepped_range",
        rendered
    );
}

#[test]
fn parse_error_sequence_as_vector_element() {
    let rendered = render_all(&indexed_body("[let y = x[0]; y, x[0]]"));
    assert_snap!(SNAP_DIR, "parse_error_sequence_as_vector_element", rendered);
}
