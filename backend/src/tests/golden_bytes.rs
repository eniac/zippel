//! The transcript encoding of every `Value` variant, pinned: prover and
//! verifier absorb these bytes, so a change to them changes every challenge.

use crate::backends::{ArkBls12_381, ArkSecp256k1, Backend};
use crate::poly::variant::{DenseMle, DenseUni, Multivariate, SparseUni, Term};
use crate::{
    ATyp, Group, Pairing, PolyVariant, Value, VirtualPolynomial, value_to_bytes, value_to_bytes_at,
};
use share::Ctx;
use std::fmt::Write;

fn f<C: Backend>(i: u64) -> C::F {
    C::F::from(i)
}

/// One polynomial of each encoding, with the type it is absorbed as.
fn polys<C: Backend>() -> Vec<(&'static str, VirtualPolynomial<C::F>, ATyp)> {
    let dense_uni = PolyVariant::DenseUni(DenseUni::new(vec![f::<C>(1), f::<C>(2), f::<C>(3)]));
    let sparse_uni = PolyVariant::SparseUni(SparseUni::new(vec![(0, f::<C>(1)), (5, f::<C>(2))]));
    let dense_mle = PolyVariant::DenseMle(DenseMle::new(2, (1..=4).map(f::<C>).collect()));
    let sparse_mle = PolyVariant::sparse_mle(3, vec![(1, f::<C>(7)), (6, f::<C>(9))]);
    let multivariate = PolyVariant::SparseMultivariate(Multivariate::new(
        2,
        vec![
            (f::<C>(3), Term::new(vec![(0, 2), (1, 1)])),
            (f::<C>(4), Term::new(vec![])),
        ],
    ));
    let mle = VirtualPolynomial::from_poly(dense_mle);
    vec![
        (
            "poly_dense_uni",
            VirtualPolynomial::from_poly(dense_uni),
            ATyp::uni(2),
        ),
        (
            "poly_sparse_uni",
            VirtualPolynomial::from_poly(sparse_uni),
            ATyp::uni(5),
        ),
        ("poly_dense_mle", mle, ATyp::mle(2)),
        (
            "poly_sparse_mle",
            VirtualPolynomial::from_poly(sparse_mle),
            ATyp::mle(3),
        ),
        (
            "poly_multivariate",
            VirtualPolynomial::from_poly(multivariate),
            ATyp::vpoly(2, 2),
        ),
    ]
}

/// Every variant a pairing-free backend can hold.
fn group_values<C: Backend>() -> Vec<(&'static str, Value<C>)> {
    let g1 = C::G1::generator() * f::<C>(3);
    let g2 = C::G2::generator() * f::<C>(4);
    let mut record = Ctx::new();
    record.insert(&"a".to_string(), &Value::Scalar(f::<C>(5)));
    record.insert(&"b".to_string(), &Value::Bool(true));
    let values = vec![
        ("index", Value::Index(7)),
        ("scalar", Value::Scalar(f::<C>(5))),
        ("vec_index", Value::VecIndex(vec![1, 2, 3].into())),
        (
            "vec_scalar",
            Value::VecScalar((1..=3).map(f::<C>).collect::<Vec<_>>().into()),
        ),
        ("g1", Value::g1(g1)),
        ("g2", Value::g2(g2)),
        ("vec_g1", Value::vec_g1(vec![g1, g1 + g1])),
        ("vec_g2", Value::vec_g2(vec![g2, g2 + g2])),
        ("g1_affine", Value::g1_affine(g1.normalize())),
        ("g2_affine", Value::g2_affine(g2.normalize())),
        (
            "vec_g1_affine",
            Value::vec_g1_affine(vec![g1.normalize(), (g1 + g1).normalize()]),
        ),
        (
            "vec_g2_affine",
            Value::vec_g2_affine(vec![g2.normalize(), (g2 + g2).normalize()]),
        ),
        (
            "vec",
            Value::Vec(vec![Value::Scalar(f::<C>(2)), Value::Index(3)].into()),
        ),
        ("record", Value::Record(record)),
        ("unit", Value::Unit),
        ("bool", Value::Bool(true)),
    ];
    values
}

/// The pairing variants.
fn pairing_values<C: Backend>() -> Vec<(&'static str, Value<C>)> {
    let g1 = C::G1::generator() * f::<C>(3);
    let g2 = C::G2::generator() * f::<C>(4);
    let gt = C::P::pairing(&g1, &g2);
    vec![
        ("gt", Value::gt(gt)),
        ("vec_gt", Value::vec_gt(vec![gt, gt + gt])),
        (
            "vec_g2_prepared",
            Value::vec_g2_key(vec![g2.normalize(), (g2 + g2).normalize()]),
        ),
    ]
}

fn render<C: Backend>(values: Vec<(&'static str, Value<C>)>) -> String {
    let mut out = String::new();
    let mut line = |name: &str, bytes: Vec<u8>| {
        let hex: String = bytes.iter().map(|b| format!("{b:02x}")).collect();
        writeln!(out, "{name}: {hex}").unwrap();
    };
    for (name, value) in values {
        line(name, value_to_bytes(&value));
    }
    for (name, poly, typ) in polys::<C>() {
        line(name, value_to_bytes_at(&Value::<C>::poly(poly), &typ));
    }
    out
}

#[test]
fn transcript_bytes_bls12_381() {
    let mut values = group_values::<ArkBls12_381>();
    values.extend(pairing_values::<ArkBls12_381>());
    insta::assert_snapshot!(render(values));
}

#[test]
fn transcript_bytes_secp256k1() {
    insta::assert_snapshot!(render(group_values::<ArkSecp256k1>()));
}

/// Sparse multivariate polynomials with the same terms over different
/// variable counts are different polynomials.
#[test]
fn multivariates_over_different_variable_counts_differ() {
    type F = <ArkBls12_381 as Backend>::F;
    let terms = vec![(F::from(3u64), Term::new(vec![(0, 1)]))];
    let two = PolyVariant::SparseMultivariate(Multivariate::new(2, terms.clone()));
    let three = PolyVariant::SparseMultivariate(Multivariate::new(3, terms));
    assert_ne!(two, three);
}

/// A polynomial's transcript bytes depend on the polynomial and its declared type, not on
/// how it is stored: each group holds one polynomial of one type in several encodings.
#[test]
fn a_polynomial_has_one_transcript_encoding() {
    type C = ArkBls12_381;
    type F = <C as Backend>::F;
    let (z, four, five, nine) = (F::from(0u64), F::from(4u64), F::from(5u64), F::from(9u64));
    let bytes = |p: &PolyVariant<F>, typ: &ATyp| {
        value_to_bytes_at(
            &Value::<C>::poly(VirtualPolynomial::from_poly(p.clone())),
            typ,
        )
    };
    let mle = PolyVariant::dense_mle(2, vec![z, z, z, four]);
    let groups = [
        // An `Mle<2>` stored dense, stored sparse, and computed as a sum with zero.
        (
            ATyp::mle(2),
            vec![
                mle.clone(),
                PolyVariant::sparse_mle(2, vec![(3, four)]),
                VirtualPolynomial::from_poly(mle)
                    .add_constant(z)
                    .normalize()
                    .into_owned(),
            ],
        ),
        // `4 + 5x` as a `Uni<3>`, dense and sparse coefficients.
        (
            ATyp::uni(3),
            vec![
                PolyVariant::DenseUni(DenseUni::new(vec![four, five])),
                PolyVariant::SparseUni(SparseUni::new(vec![(0, four), (1, five)])),
            ],
        ),
        // An `Mle<1>`: its two evaluations, dense and sparse.
        (
            ATyp::mle(1),
            vec![
                PolyVariant::dense_mle(1, vec![four, nine]),
                PolyVariant::sparse_mle(1, vec![(0, four), (1, nine)]),
            ],
        ),
        // A constant `Mle<2>` stored as a constant and as tables.
        (
            ATyp::mle(2),
            vec![
                PolyVariant::constant(five, 2),
                PolyVariant::dense_mle(2, vec![five; 4]),
                PolyVariant::sparse_mle(2, (0..4).map(|i| (i, five)).collect()),
            ],
        ),
    ];
    for (typ, group) in &groups {
        let first = bytes(&group[0], typ);
        for p in &group[1..] {
            assert_eq!(
                bytes(p, typ),
                first,
                "{p} as {typ} encodes like {}",
                group[0]
            );
        }
    }
    // The type's size is part of the value: a constant `Mle<1>` is not a constant `Mle<2>`.
    assert_ne!(
        bytes(&PolyVariant::constant(five, 1), &ATyp::mle(1)),
        bytes(&PolyVariant::constant(five, 2), &ATyp::mle(2))
    );
}

/// An index declared as a field element absorbs as that element, so `Index(3)` and
/// `Scalar(3)` of type `F` (and index and scalar vectors of type `[F; n]`) give the same bytes;
/// an index declared `Fin` keeps its integer encoding.
#[test]
fn an_index_declared_as_a_field_element_absorbs_as_one() {
    type C = ArkBls12_381;
    let f = |i: u64| <C as Backend>::F::from(i);
    assert_eq!(
        value_to_bytes_at(&Value::<C>::Index(3), &ATyp::scalar()),
        value_to_bytes_at(&Value::<C>::Scalar(f(3)), &ATyp::scalar())
    );
    assert_eq!(
        value_to_bytes_at(
            &Value::<C>::VecIndex(vec![1, 2].into()),
            &ATyp::vec_scalar(2)
        ),
        value_to_bytes_at(
            &Value::<C>::vec_scalar(vec![f(1), f(2)]),
            &ATyp::vec_scalar(2)
        )
    );
    let index = Value::<C>::Index(3);
    assert_eq!(
        value_to_bytes_at(&index, &ATyp::fin(lang::typ::CRange::from_raw(0, 1, 4))),
        value_to_bytes(&index)
    );
}
