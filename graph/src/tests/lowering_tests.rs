//! Lowering whole modules to Graph IR, with a PDF of each graph when `dot` is installed.

use super::test_helpers::{lowered, parse_and_check};
use crate::*;
use backend::ArkBls12_381;
use share::unwrap;

#[test]
fn graph_sum() {
    let ex = r#"
        fn sum<N: 1..4, F: Field>(instance a: [F; 2^N]) -> F {
            sum(a[0..2^(N-1)]) + sum(a[2^(N-1)..2^N])
        }

        fn sum<F: Field>(instance a: [F; 1]) -> F {
           a[0]
        }"#;
    let m = parse_and_check(ex, &Ctx::new());
    assert_eq!(m.module().len(), 4);
    let gs = unwrap!(UDags::<ArkBls12_381>::lower(&m, Relations::Lower));
    gs.write_pdf("graph_sum").unwrap_or_else(|e| {
        debug!(
            "Error writing to PDF, maybe [dot] is not installed? \n\n {}",
            e
        );
    });
}

#[test]
fn graph_foo() {
    let ex = r#"
        proto foo<F: Field>(witness s: F, instance v: [F; 10]) where s == s {
            let r = random<F>;
            c <- challenge<F>;
            a <- r * c;
            b <- r + c + s;
            x <- v[1..5];
            verify(a * s == b * x[3])
        }"#;
    let gs = unwrap!(lowered::<ArkBls12_381>(ex, &Ctx::new()));
    // Output graph
    gs.write_pdf("graph_foo").unwrap_or_else(|e| {
        debug!(
            "Error writing to PDF, maybe [dot] is not installed? \n\n {}",
            e
        );
    });
}

#[test]
fn graph_poly() {
    let ex = r#"
        proto poly_mul<F: Field>(instance a: Uni<F, 4>, instance b: Uni<F, 4>) where a == a {
            let r = random<F>;
            let p = a * b;
            verify(p(r) == (a(r) * b(r)))
        }"#;
    let gs = unwrap!(lowered::<ArkBls12_381>(ex, &Ctx::new()));
    gs.write_pdf("graph_poly").unwrap_or_else(|e| {
        debug!(
            "Error writing to PDF, maybe [dot] is not installed? \n\n {}",
            e
        );
    });
}

#[test]
fn graph_reduce() {
    let ex = r#"
        fn reduction_foo<F: Field>(instance a: [F; 10]) -> F {
            reduce(+, a)
        }"#;
    let gs = unwrap!(lowered::<ArkBls12_381>(ex, &Ctx::new()));
    gs.write_pdf("graph_reduce").unwrap_or_else(|e| {
        debug!(
            "Error writing to PDF, maybe [dot] is not installed? \n\n {}",
            e
        );
    });
}

#[test]
fn graph_fn_call_in_where() {
    // Function call in where clause: double(a) == a + a
    let ex = r#"
        fn double<F: Field>(instance x: F) -> F { x + x }
        proto test<F: Field>(instance a: F)
        where double(a) == a + a {
            verify(a == a)
        }"#;
    let gs = unwrap!(lowered::<ArkBls12_381>(ex, &Ctx::new()));
    gs.write_pdf("graph_fn_in_where").unwrap_or_else(|e| {
        debug!(
            "Error writing to PDF, maybe [dot] is not installed? \n\n {}",
            e
        );
    });
}
