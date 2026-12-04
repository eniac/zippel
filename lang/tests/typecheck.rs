//! Type error snapshot tests.
//!
//! Each test parses, concretizes, and type-checks a program via `ConcreteModule::typecheck`, renders
//! the resulting diagnostics, and compares them against insta snapshots in
//! `snapshots/typecheck/`.

mod common;

use common::assert_snap;
use lang::ast::module::ParsedModule;
use lang::diagnostic::{Severity, render_diagnostic};
use lang::id::Tid;
use share::Ctx;

const SNAP_DIR: &str = "snapshots/typecheck";

/// Type-check `src` under `sizes` and render every diagnostic.
fn render_type_errors(src: &str, sizes: &[(&str, usize)]) -> String {
    let (module, diags) = ParsedModule::parse(src);
    assert!(
        diags.iter().all(|d| d.severity == Severity::Warning),
        "expected no parse/semantic errors: {diags:?}"
    );
    let mut ctx = Ctx::new();
    for (name, value) in sizes {
        ctx.insert(&Tid::new(name), value);
    }
    let cmodule = module.unwrap().concretize(&ctx).unwrap();
    let diags = cmodule.typecheck().err().unwrap_or_default();
    assert!(!diags.is_empty(), "expected a type error");
    diags
        .iter()
        .map(|d| render_diagnostic(d, "test.zippel", src))
        .collect::<Vec<_>>()
        .join("\n---\n")
}

#[test]
fn well_typed_module_has_no_type_errors() {
    let src = r"
proto schnorr<G: Group, F: Scalar<G>>(witness x: F, vkey g: G, instance h: G) where h == g * x {
    let r = random<F>;
    u <- g * r;
    c <- challenge<F>;
    z <- r + x * c;
    verify(g * z == u + h * c)
}
";
    let (module, _) = ParsedModule::parse(src);
    let cmodule = module.unwrap().concretize(&Ctx::new()).unwrap();
    assert!(cmodule.typecheck().is_ok());
}

/// An argument hides the function of its name: applying the value `p` is an error rather than a
/// call of `fn p`.
#[test]
fn a_variable_hides_a_function_of_its_name() {
    let src = "fn p<F: Field>(instance a: F) -> F { a }
proto t<F: Field>(instance p: F, instance x: F) where x == x {
    u <- p(x);
    verify(u == u)
}";
    assert_snap!(
        SNAP_DIR,
        "variable_hides_function",
        render_type_errors(src, &[])
    );
}

/// A polynomial named like a function is evaluated, not called: `fn p` returns a vector, so
/// `p([x, x]) == x` type-checks only as `eval(p, [x, x])`.
#[test]
fn a_polynomial_hides_a_function_of_its_name() {
    let src = "fn p<F: Field>(instance a: [F; 2]) -> [F; 3] { [a[0], a[1], a[0]] }
proto t<F: Field>(instance a: Mle<F, 2>, instance x: F) where x == x {
    let p = a * a;
    verify(p([x, x]) == x)
}";
    let (module, _) = ParsedModule::parse(src);
    let cmodule = module.unwrap().concretize(&Ctx::new()).unwrap();
    assert!(cmodule.typecheck().is_ok());
}

#[test]
fn a_value_cannot_be_applied() {
    let src = "proto t<F: Field>(instance v: F) where v == v {
    u <- v(v);
    verify(u == u)
}";
    assert!(
        render_type_errors(src, &[])
            .contains("`v` is a variable of type F (Field), which cannot be applied")
    );
}

// ── Proto `verify` requirement (E0013) ──────────────────────────────────

/// Whether `src`, type-checked under `sizes`, reports E0013.
fn reports_no_verify(src: &str, sizes: &[(&str, usize)]) -> bool {
    let (module, _) = ParsedModule::parse(src);
    let mut ctx = Ctx::new();
    for (name, value) in sizes {
        ctx.insert(&Tid::new(name), value);
    }
    let cmodule = module.unwrap().concretize(&ctx).unwrap();
    cmodule
        .typecheck()
        .err()
        .unwrap_or_default()
        .iter()
        .any(|d| d.code.as_deref() == Some("E0013"))
}

/// Element-wise `/`, `%` and `^` keep operand order: a scalar divided by a vector of group
/// elements is a scalar divided by a group element, which is no operation (#235 item 3.1).
#[test]
fn a_scalar_divided_by_group_vector_is_rejected() {
    let src = "proto p<G: Group, F: Scalar<G>>(instance g: G, instance x: F) where x == x {
    let v = x / [g, g];
    verify(x == x)
}";
    let (module, _) = ParsedModule::parse(src);
    let cmodule = module.unwrap().concretize(&Ctx::new()).unwrap();
    assert!(cmodule.typecheck().is_err());
}

// ── Public polynomial arguments (E0015) ─────────────────────────────────

#[test]
fn public_general_polynomial_argument() {
    let src = r"
type P = Poly<F, 2, 2>;
proto p<F: Field>(
    instance a: Poly<F, 2, 2>,
    vkey b: [P; 2],
    instance c: Mle<F, 2>,
    witness d: Poly<F, 2, 2>,
    instance u: Poly<F, 1, 2>,
) where c == c {
    verify(eval(a, [0, 0]) == eval(d, [0, 0]) + eval(b[0], [0, 0]) + u(0))
}
";
    assert_snap!(
        SNAP_DIR,
        "public_general_polynomial_argument",
        render_type_errors(src, &[])
    );
}

#[test]
fn proto_without_verify() {
    let src = "proto p<F: Field>(instance a: F) where a == a { let _b = a; }";
    assert_snap!(
        SNAP_DIR,
        "proto_without_verify",
        render_type_errors(src, &[])
    );
}

#[test]
fn proto_with_empty_body_has_no_verify() {
    assert!(reports_no_verify(
        "proto p<F: Field>(instance a: F) where a == a { }",
        &[]
    ));
}

#[test]
fn proto_reaches_verify_through_calls() {
    // `check` verifies; `outer` only calls `check`; the proto only calls `outer`.
    let src = "fn check<F: Field>(instance a: F) { verify(a == a) }\n\
               fn outer<F: Field>(instance a: F) { check(a) }\n\
               proto p<F: Field>(instance a: F) where a == a { outer(a) }";
    assert!(!reports_no_verify(src, &[]));
}

#[test]
fn proto_calling_a_function_without_verify_has_no_verify() {
    let src = "fn f<F: Field>(instance a: F) -> F { a }\n\
               proto p<F: Field>(instance a: F) where a == a { let _b = f(a); }";
    assert!(reports_no_verify(src, &[]));
}

#[test]
fn proto_verify_follows_the_overload_its_sizes_select() {
    // Only the length-1 overload verifies, so the proto reaches a `verify` at `N = 1` only.
    let src = "fn check<F: Field>(instance a: [F; 1]) { verify(a == a) }\n\
               fn check<F: Field>(instance _a: [F; 2]) { () }\n\
               proto p<F: Field, N: Size>(instance a: [F; N]) where a == a { check(a) }";
    assert!(!reports_no_verify(src, &[("N", 1)]));
    assert!(reports_no_verify(src, &[("N", 2)]));
}

/// A helper declared `-> Bool` can be used in a `where` clause. `Bool` used
/// to parse as a type variable named `Bool`, which never matched the result
/// of `==`.
#[test]
fn bool_returning_helper_in_where_clause() {
    let src = r"
fn both_eq<G: Group>(instance a: G, instance b: G, instance c: G) -> Bool {
    a == b && b == c
}
proto t<G: Group, F: Scalar<G>>(witness x: F, vkey g: G, instance h: G, instance k: G)
    where h == g * x && both_eq(h, k, g * x) {
    verify(h == k)
}
";
    let (module, _) = ParsedModule::parse(src);
    let cmodule = module.unwrap().concretize(&Ctx::new()).unwrap();
    assert!(cmodule.typecheck().is_ok());
}

/// A body of higher degree than the declared return type is rejected.
#[test]
fn typecheck_return_of_higher_degree() {
    let src = r"
fn shrink<F: Field>(instance p: Uni<F, 5>) -> Uni<F, 3> {
    p
}
proto t<F: Field>(instance p: Uni<F, 5>, instance x: F) where x == x {
    let q = shrink(p);
    verify(q(x) == p(x))
}
";
    assert_snap!(
        SNAP_DIR,
        "return_of_higher_degree",
        render_type_errors(src, &[])
    );
}

/// Updating a record field with a value of higher degree than the field is rejected.
#[test]
fn typecheck_record_update_of_higher_degree() {
    let src = r"
proto t<F: Field>(instance p: Uni<F, 3>, instance q: Uni<F, 5>, instance x: F) where x == x {
    let r = {| c: p |};
    let s = r.set(c, q);
    let t = s.c;
    verify(t(x) == p(x))
}
";
    assert_snap!(
        SNAP_DIR,
        "record_update_of_higher_degree",
        render_type_errors(src, &[])
    );
}

#[test]
fn typecheck_binop_mismatch() {
    let src = r"
proto p<G: Group, F: Scalar<G>>(witness x: F, vkey g: G, instance h: G) where h == g * x {
    u <- g * x;
    verify(x + g == u)
}
";
    assert_snap!(SNAP_DIR, "binop_mismatch", render_type_errors(src, &[]));
}

#[test]
fn typecheck_nested_subexpression() {
    let src = r"
proto p<G: Group, F: Scalar<G>>(witness x: F, vkey g: G, instance h: G) where h == g * x {
    let y = g * x;
    let z = ((y + x) * x) * x;
    verify(z == h)
}
";
    assert_snap!(
        SNAP_DIR,
        "nested_subexpression",
        render_type_errors(src, &[])
    );
}

#[test]
fn typecheck_long_operand() {
    let src = r"
proto p<G: Group, F: Scalar<G>>(witness x: F, instance g: G, instance v: [F; 4]) where g == g {
    verify(reduce(+, [v[i] * x + v[i] * x * x for i in 0..4]) + g == g)
}
";
    assert_snap!(SNAP_DIR, "long_operand", render_type_errors(src, &[]));
}

#[test]
fn typecheck_vector_elements_of_different_types() {
    let src = r"
proto p<G: Group, F: Scalar<G>>(witness x: F, instance g: G) where g == g {
    let v = [x, g];
    verify(g == g)
}
";
    assert_snap!(SNAP_DIR, "vector_mixed_types", render_type_errors(src, &[]));
}

#[test]
fn typecheck_map_over_non_vector() {
    let src = r"
proto p<F: Field>(instance x: F) where x == x {
    let v = [y for y in x];
    verify(x == x)
}
";
    assert_snap!(
        SNAP_DIR,
        "map_over_non_vector",
        render_type_errors(src, &[])
    );
}

#[test]
fn typecheck_index_out_of_bounds() {
    let src = r"
proto p<F: Field>(instance a: [F; 2]) where a[0] == a[0] {
    verify(a[5] == a[0])
}
";
    assert_snap!(
        SNAP_DIR,
        "index_out_of_bounds",
        render_type_errors(src, &[])
    );
}

/// A strided index may name an end past the vector's length as long as its
/// last element, `end - step`, is in bounds: `a[1, 2..5]` reads `a[1], a[3]`.
#[test]
fn typecheck_strided_index_bounds_use_the_last_element() {
    let typecheck = |index: &str| {
        let src = format!(
            "proto p<F: Field>(instance a: [F; 4]) where a[0] == a[0] {{\n    let b = a[{index}];\n    verify(b[0] == b[1])\n}}\n"
        );
        let (module, _) = ParsedModule::parse(&src);
        module.unwrap().concretize(&Ctx::new()).unwrap().typecheck()
    };
    assert!(
        typecheck("1, 2..5").is_ok(),
        "odd entries of a length-4 vector"
    );
    assert!(
        typecheck("0, 2..4").is_ok(),
        "even entries of a length-4 vector"
    );
    assert!(typecheck("1, 2..7").is_err(), "a[5] is out of bounds");
}

#[test]
fn typecheck_size_dependent_index() {
    // Well-typed at N = 2, ill-typed at N = 1.
    let src = r"
proto p<F: Field, N: Size>(instance a: [F; N]) where a[1] == a[1] {
    verify(a[1] == a[1])
}
";
    assert_snap!(
        SNAP_DIR,
        "size_dependent_index",
        render_type_errors(src, &[("N", 1)])
    );
}

#[test]
fn typecheck_unknown_function_suggests_similar_names() {
    let src = r"
fn double<F: Field>(instance a: F) -> F { a + a }
proto p<F: Field>(instance a: F) where a == a {
    verify(duble(a) == a)
}
";
    assert_snap!(SNAP_DIR, "unknown_function", render_type_errors(src, &[]));
}

/// `assert` is not part of the language, and not a keyword either:
/// `assert(…)` is an ordinary call. An undeclared one is an unknown function,
/// and a function may be named `assert` like any other.
#[test]
fn assert_is_an_ordinary_name() {
    let undeclared = r"
proto p<F: Field>(instance a: F) where a == a {
    assert(a == a);
    verify(a == a)
}
";
    let rendered = render_type_errors(undeclared, &[]);
    assert!(
        rendered.contains("No function named `assert`"),
        "{rendered}"
    );

    let declared = r"
fn assert<F: Field>(instance x: F, instance y: F) -> Bool { x == y }
proto p<F: Field>(instance a: F) where assert(a, a) {
    verify(assert(a, a))
}
";
    let (module, diags) = ParsedModule::parse(declared);
    assert!(
        diags.iter().all(|d| d.severity == Severity::Warning),
        "{diags:?}"
    );
    let cmodule = module.unwrap().concretize(&Ctx::new()).unwrap();
    assert!(cmodule.typecheck().is_ok());
}

#[test]
fn typecheck_call_with_wrong_argument_types() {
    let src = r"
fn f<G: Group, F: Scalar<G>>(instance x: F) -> F { x }
proto p<G: Group, F: Scalar<G>>(witness x: F, instance g: G) where g == g {
    verify(f(g) == x)
}
";
    assert_snap!(
        SNAP_DIR,
        "call_wrong_argument_types",
        render_type_errors(src, &[])
    );
}

#[test]
fn typecheck_where_clause_mismatch() {
    let src = r"
proto p<G: Group, F: Scalar<G>>(witness x: F, instance h: G) where h == x {
    verify(h == h)
}
";
    assert_snap!(
        SNAP_DIR,
        "where_clause_mismatch",
        render_type_errors(src, &[])
    );
}

#[test]
fn typecheck_sample_excluding_a_scalar() {
    let src = r"
proto p<F: Field>(instance a: F) where a == a {
    c <- challenge<F - a>;
    verify(c == c)
}
";
    assert_snap!(
        SNAP_DIR,
        "sample_excluding_a_scalar",
        render_type_errors(src, &[])
    );
}

#[test]
fn typecheck_sample_excluding_every_value() {
    let src = r"
proto p<F: Field, K: Size>(instance a: F) where a == a {
    c <- challenge<F - roots_of_unity(K - K)>;
    verify(c == c)
}
";
    assert_snap!(
        SNAP_DIR,
        "sample_excluding_every_value",
        render_type_errors(src, &[("K", 2)])
    );
}

#[test]
fn typecheck_verify_non_boolean() {
    let src = r"
proto p<G: Group, F: Scalar<G>>(witness x: F, vkey g: G) where g == g {
    verify(g * x)
}
";
    assert_snap!(SNAP_DIR, "verify_non_boolean", render_type_errors(src, &[]));
}

#[test]
fn typecheck_sending_a_polynomial() {
    let src = r"
proto p<F: Field>(instance c: [F; 2]) where c == c {
    q <- poly(c);
    r <- challenge<F>;
    verify(q(r) == q(r))
}
";
    assert_snap!(
        SNAP_DIR,
        "sending_a_polynomial",
        render_type_errors(src, &[])
    );
}

#[test]
fn typecheck_sending_a_vector_of_polynomials() {
    let src = r"
proto p<F: Field>(instance c: [F; 2]) where c == c {
    qs <- [poly(c), poly(c)];
    verify(c == c)
}
";
    assert_snap!(
        SNAP_DIR,
        "sending_a_vector_of_polynomials",
        render_type_errors(src, &[])
    );
}

#[test]
fn typecheck_protocol_body_ending_in_a_value() {
    let src = r"
proto p<F: Field>(instance a: F) where a == a {
    verify(a == a);
    a
}
";
    assert_snap!(
        SNAP_DIR,
        "protocol_body_ends_in_value",
        render_type_errors(src, &[])
    );
}

#[test]
fn typecheck_func_return_type() {
    let src = r"
fn f<G: Group, F: Scalar<G>>(vkey g: G, instance x: F) -> F {
    g * x
}
proto p<G: Group, F: Scalar<G>>(witness x: F, instance g: G) where g == g {
    verify(f(g, x) == x)
}
";
    assert_snap!(SNAP_DIR, "func_return_type", render_type_errors(src, &[]));
}

#[test]
fn typecheck_function_with_empty_body() {
    let src = r"
fn f<F: Field>(instance a: F) -> F { }
proto p<F: Field>(instance a: F) where a == a {
    verify(f(a) == a)
}
";
    assert_snap!(
        SNAP_DIR,
        "function_empty_body",
        render_type_errors(src, &[])
    );
}

#[test]
fn typecheck_error_in_every_instance_reported_once() {
    let src = r"
fn f<F: Field, G: Group, N: 1..4>(instance a: [F; N], instance g: G) -> F {
    a[0] + g
}
proto p<F: Field, G: Group>(instance a: [F; 3], instance g: G) where a[0] == a[0] {
    verify(f(a, g) == a[0])
}
";
    let rendered = render_type_errors(src, &[]);
    assert_eq!(rendered.matches("error:").count(), 1, "{rendered}");
    assert_snap!(SNAP_DIR, "error_in_every_instance", rendered);
}

#[test]
fn typecheck_errors_in_several_declarations() {
    let src = r"
fn f<G: Group, F: Scalar<G>>(vkey g: G, instance x: F) -> F {
    g * x
}
proto p<G: Group, F: Scalar<G>>(witness x: F, instance g: G) where g == g {
    verify(x + g == g)
}
";
    let rendered = render_type_errors(src, &[]);
    assert_eq!(rendered.matches("error:").count(), 2, "{rendered}");
    assert_snap!(SNAP_DIR, "errors_in_several_declarations", rendered);
}

/// Type-check `src` (no size parameters) and return every diagnostic.
fn type_diagnostics(src: &str) -> Vec<lang::diagnostic::Diagnostic> {
    let (module, diags) = ParsedModule::parse(src);
    assert!(
        diags.iter().all(|d| d.severity == Severity::Warning),
        "expected no parse/semantic errors: {diags:?}"
    );
    module
        .unwrap()
        .concretize(&Ctx::new())
        .unwrap()
        .typecheck()
        .err()
        .unwrap_or_default()
}

/// An integer is a vector index only within the finite-index range; beyond it, or negated,
/// it is a field element, rejected as an index at the index itself and accepted where the
/// field is pinned by a typed operand.
#[test]
fn numeric_literal_finite_index_boundary() {
    const BIG: &str = "34545435435435435435435";
    let max = usize::MAX.to_string();

    let ok = |src: &str| {
        let diags = type_diagnostics(src);
        assert!(diags.is_empty(), "`{src}`: {diags:?}");
    };
    ok("proto p<F: Field>(instance xs: [F; 2]) where xs[1] == xs[1] { verify(xs[0] == xs[0]) }");
    for index in [BIG, max.as_str(), "-1"] {
        let src = format!(
            "proto p<F: Field>(instance xs: [F; 2]) where xs[{index}] == xs[0] {{ verify(xs[0] == xs[0]) }}"
        );
        let diags = type_diagnostics(&src);
        let start = src.find(&format!("[{index}]")).unwrap() + 1;
        assert!(
            diags.iter().any(|d| d.span == (start..start + index.len())
                && d.summary == "An integer outside the finite-index range cannot index a vector"),
            "`{src}`: {diags:?}"
        );
    }

    // A big or negated literal is a field element of the declared return type.
    ok(&format!(
        "fn big<F: Field>() -> F {{ {BIG} }}
         fn neg<F: Field>() -> F {{ -1 }}
         proto p<F: Field>(instance a: F) where a == a {{ verify(a == a) }}"
    ));

    // A typed argument pins a generic field parameter; two literals cannot choose between
    // the caller's fields.
    let first = "fn first<X: Field>(instance x: X, instance y: X) -> X { x }
                 proto p<F: Field>(instance a: F) where a == a { verify(a == a) }";
    ok(&format!(
        "{first} fn g<F: Field, K: Field>(instance a: F) -> F {{ first(a, {BIG}) }}"
    ));
    let diags = type_diagnostics(&format!(
        "{first} fn g<F: Field, K: Field>(instance a: F) -> F {{ first({BIG}, 1) }}"
    ));
    assert!(
        diags
            .iter()
            .any(|d| d.summary == "Cannot infer type parameter `X` of `first`"),
        "two literals cannot choose between F and K: {diags:?}"
    );

    // A polynomial pins the field of its points even with two scalar fields in scope.
    ok(&format!(
        "proto t<G: Group, H: Group, F: Scalar<G>, K: Scalar<H>>(
             instance p: Uni<F, 1>, instance m: Mle<F, 2>, instance y: F,
         ) where p({BIG}) == y && eval(m, [{BIG}, 0]) == y {{ verify(y == y) }}"
    ));
}

#[test]
fn typecheck_rejects_ill_typed_pair_and_sum() {
    // `pair` needs elements of pairing-friendly groups; `+` needs operands of one type.
    for src in [
        "fn f<F: Field, G1: Group, G2: Group, GT: Pairing<G1, G2>>(instance a: F, instance b: G2) -> GT { pair(a, b) }",
        "fn f<F: Field, G: Group>(instance a: F, instance b: G) -> G { a + b }",
    ] {
        let (module, _) = ParsedModule::parse(src);
        let cmodule = module.unwrap().concretize(&Ctx::new()).unwrap();
        assert!(cmodule.typecheck().is_err(), "{src}");
    }
}

#[test]
fn a_sample_of_a_group_names_its_sampler() {
    for (sampler, sample) in [("random", "random<G>"), ("challenge", "challenge<G>")] {
        let src = format!(
            "proto p<G: Group, F: Scalar<G>>(instance g: G) where g == g {{\n    \
             let s = {sample};\n    u <- g + s;\n    verify(u == g)\n}}\n"
        );
        let rendered = render_type_errors(&src, &[]);
        assert!(
            rendered.contains(&format!(
                "`{sampler}` draws field elements, but G has kind Group"
            )),
            "{rendered}"
        );
    }
}

/// A Schnorr-shaped `proto` over `G` whose blinding is `sample`.
fn sampling_proto(sample: &str) -> String {
    format!(
        "proto p<G: Group, F: Scalar<G>>(vkey g: G, instance a: F) where g == g {{\n    \
         let s = {sample};\n    u <- g * s;\n    verify(u == g)\n}}\n"
    )
}

#[test]
fn typecheck_random_of_group() {
    let rendered = render_type_errors(&sampling_proto("random<G>"), &[]);
    assert_snap!(SNAP_DIR, "random_of_group", rendered);
}

#[test]
fn typecheck_challenge_of_group() {
    let rendered = render_type_errors(&sampling_proto("challenge<G>"), &[]);
    assert_snap!(SNAP_DIR, "challenge_of_group", rendered);
}

#[test]
fn typecheck_sample_exclusion_error_before_kind() {
    // Both the sampled type and the exclusion are wrong: the exclusion, a child, is checked
    // before the sample itself.
    let rendered = render_type_errors(&sampling_proto("random<G - [g + a]>"), &[]);
    assert_snap!(SNAP_DIR, "sample_exclusion_error_before_kind", rendered);
}

#[test]
fn typecheck_set_value_error_before_field() {
    // Both the field and the value are wrong: the value is computed before the update.
    let src = "fn f<G: Group, F: Scalar<G>>(instance a: F, instance g: G) -> { p: F } {\n    \
               {| p: a |}.set(z, g + a)\n}\n\
               proto p<F: Field>(instance a: F) where a == a { verify(a == a) }\n";
    let rendered = render_type_errors(src, &[]);
    assert_snap!(SNAP_DIR, "set_value_error_before_field", rendered);
}
