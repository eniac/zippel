use crate::backends::ArkBls12_381;
use crate::{ABase, ATyp, Backend, Field, G1Affine, Group, PolyVariant, Value};
use ark_bls12_381::Fr;
use ark_std::test_rng;
use lang::typ::CRange;
use lang::typ::PolyTyp;
use share::assert_deq;
use std::sync::Arc;

type TestConfig = ArkBls12_381;

// Tests moved from values.rs
#[test]
fn test_add_comm() {
    // Scalar + Scalar
    let mut rng = test_rng();
    let a = Value::<TestConfig>::random(&mut rng, &ATyp::scalar());
    let b = Value::<TestConfig>::random(&mut rng, &ATyp::scalar());
    assert_deq!(&a + &b, &b + &a);

    // Group1 + Group1
    let a = Value::<TestConfig>::random(&mut rng, &ATyp::g1());
    let b = Value::<TestConfig>::random(&mut rng, &ATyp::g1());
    assert_deq!(&a + &b, &b + &a);

    // Group2 + Group2
    let a = Value::<TestConfig>::random(&mut rng, &ATyp::g2());
    let b = Value::<TestConfig>::random(&mut rng, &ATyp::g2());
    assert_deq!(&a + &b, &b + &a);

    // GT + GT
    let a = Value::<TestConfig>::random(&mut rng, &ATyp::gt());
    let b = Value::<TestConfig>::random(&mut rng, &ATyp::gt());
    assert_deq!(&a + &b, &b + &a);

    // Vec<Scalar> + Vec<Scalar>
    let a = Value::<TestConfig>::random(&mut rng, &ATyp::vec_scalar(10));
    let b = Value::<TestConfig>::random(&mut rng, &ATyp::vec_scalar(10));
    assert_deq!(&a + &b, &b + &a);

    // Vec<Index> + Vec<Index>
    let a = Value::<TestConfig>::random(&mut rng, &ATyp::vec_fin(CRange::singleton(10), 10));
    let b = Value::<TestConfig>::random(&mut rng, &ATyp::vec_fin(CRange::singleton(10), 10));
    assert_deq!(&a + &b, &b + &a);

    // Vec<Scalar> + Vec<Index>
    let a = Value::<TestConfig>::random(&mut rng, &ATyp::vec_scalar(10));
    let b = Value::<TestConfig>::random(&mut rng, &ATyp::vec_fin(CRange::from_raw(0, 1, 10), 10));
    assert_deq!(&a + &b, &b + &a);
}

#[test]
fn test_mul_comm() {
    // Scalar * Scalar
    let mut rng = test_rng();
    let a = Value::<TestConfig>::random(&mut rng, &ATyp::scalar());
    let b = Value::<TestConfig>::random(&mut rng, &ATyp::scalar());
    assert_deq!(&a * &b, &b * &a);

    // Vec<Scalar> * Vec<Scalar>
    let a = Value::<TestConfig>::random(&mut rng, &ATyp::Vec(Box::new(ATyp::scalar()), 10));
    let b = Value::<TestConfig>::random(&mut rng, &ATyp::Vec(Box::new(ATyp::scalar()), 10));
    assert_deq!(&a * &b, &b * &a);

    // Vec<Index> * Vec<Index>
    let a = Value::<TestConfig>::random(&mut rng, &ATyp::vec_fin(CRange::singleton(10), 10));
    let b = Value::<TestConfig>::random(&mut rng, &ATyp::vec_fin(CRange::singleton(10), 10));
    assert_deq!(&a * &b, &b * &a);

    // Vec<Scalar> * Vec<Index>
    let a = Value::<TestConfig>::random(&mut rng, &ATyp::vec_scalar(10));
    let b = Value::<TestConfig>::random(&mut rng, &ATyp::vec_fin(CRange::singleton(10), 10));
    assert_deq!(&a * &b, &b * &a);

    let mut a = Value::<TestConfig>::random(&mut rng, &ATyp::g1());
    let mut b1 = Value::<TestConfig>::random(&mut rng, &ATyp::g2());
    let b2 = b1.clone();
    Value::value_pair(&a, &mut b1);
    Value::value_pair(&b2, &mut a);
    assert_deq!(b1, a);
}

/// FFT runs over the coefficient count the type promises: a `Uni(3)` whose top
/// coefficients are zero is stored without them, and used to transform over a
/// two-point domain.
#[test]
fn fft_of_a_polynomial_with_zero_top_coefficients_uses_its_declared_domain() {
    let coeffs = [Fr::from(1u64), Fr::from(2u64), Fr::zero(), Fr::zero()];
    let poly = Value::<TestConfig>::vec_scalar(coeffs.to_vec()).value_poly();
    let Value::VecScalar(evals) = poly.value_fft(&ATyp::uni(3)) else {
        panic!("fft gives a scalar vector");
    };
    let mut expected = coeffs.to_vec();
    <TestConfig as Backend>::F::fft(&mut expected);
    assert_eq!(evals.to_vec(), expected);
}

#[test]
fn coef_eval_test() {
    let mut rng = test_rng();
    let coeffs = Value::<TestConfig>::random(&mut rng, &ATyp::vec_scalar(8));
    let poly = coeffs.value_poly();
    let recovered_poly = poly
        .value_fft(&ATyp::uni(7))
        .value_interpolate(None)
        .unwrap();
    assert_same(&recovered_poly, &poly);

    // Vec(F, 8) -[ifft]-> Poly(F, 1, 8) -[fft]-> Vec(F, 8) round-trips.
    let a = Value::<TestConfig>::random(&mut rng, &ATyp::vec_scalar(8));
    let c = a.value_interpolate(None).unwrap().value_fft(&ATyp::uni(7));
    assert_same(&c, &a);

    // Poly(F, 1, 7) -[fft]-> Vec(F, 8) -[ifft]-> Poly(F, 1, 7) round-trips.
    // Use max_degree 7 so the coefficient count (m+1 = 8) is already a power
    // of two — FFT then produces 8 evaluations and IFFT recovers exactly 8
    // coefficients without padding.
    let p = Value::<TestConfig>::random(&mut rng, &ATyp::uni(7));
    let p2 = p.value_fft(&ATyp::uni(7)).value_interpolate(None).unwrap();
    assert_same(p2.value_coef(&ATyp::uni(7)), p.value_coef(&ATyp::uni(7)));
}

#[test]
fn interpolate_with_points_uses_general_interpolation() {
    let coeffs = Value::<TestConfig>::vec_scalar(vec![
        Fr::from(3u64),
        Fr::from(2u64),
        Fr::from(5u64),
        Fr::from(7u64),
    ]);
    let poly = coeffs.value_poly();
    let point_scalars = [
        Fr::from(1u64),
        Fr::from(2u64),
        Fr::from(4u64),
        Fr::from(8u64),
    ];
    let points = Value::<TestConfig>::vec_scalar(point_scalars.to_vec());
    // Evaluate the univariate poly at each point individually (post-ban form:
    // batched eval(Uni, vector) is no longer supported; univariate evaluation
    // is single-scalar via the (Poly, Scalar) arm).
    let evals = Value::<TestConfig>::vec_scalar(
        point_scalars
            .iter()
            .map(
                |x| match poly.clone().value_eval(Value::<TestConfig>::Scalar(*x)) {
                    Value::Scalar(s) => s,
                    other => panic!("expected scalar eval, got {other:?}"),
                },
            )
            .collect(),
    );

    let recovered_poly = evals.value_interpolate(Some(&points)).unwrap();
    assert_same(&recovered_poly, &poly);
}

// Equivalence relation tests for value_equ
#[test]
fn test_value_eq_reflexivity() {
    // For all values x, x == x (reflexivity)
    let mut rng = test_rng();

    // Scalar
    let x = Value::<TestConfig>::random(&mut rng, &ATyp::scalar());
    assert_deq!(&x, &x);

    // Group1
    let x = Value::<TestConfig>::random(&mut rng, &ATyp::g1());
    assert_deq!(&x, &x);

    // Group2
    let x = Value::<TestConfig>::random(&mut rng, &ATyp::g2());
    assert_deq!(&x, &x);

    // GT
    let x = Value::<TestConfig>::random(&mut rng, &ATyp::gt());
    assert_deq!(&x, &x);

    // Vec<Scalar>
    let x = Value::<TestConfig>::random(&mut rng, &ATyp::vec_scalar(10));
    assert_deq!(&x, &x);

    // Vec<Index>
    let x = Value::<TestConfig>::random(&mut rng, &ATyp::vec_fin(CRange::singleton(10), 10));
    assert_deq!(&x, &x);
}

#[test]
fn test_value_eq_symmetry() {
    // For all values x, y: if x == y then y == x (symmetry)
    let mut rng = test_rng();

    // Scalar
    let x = Value::<TestConfig>::random(&mut rng, &ATyp::scalar());
    let y = x.clone();
    assert_deq!(&x, &y);
    assert_deq!(&y, &x);

    // Group1
    let x = Value::<TestConfig>::random(&mut rng, &ATyp::g1());
    let y = x.clone();
    assert_deq!(&x, &y);
    assert_deq!(&y, &x);

    // Group2
    let x = Value::<TestConfig>::random(&mut rng, &ATyp::g2());
    let y = x.clone();
    assert_deq!(&x, &y);
    assert_deq!(&y, &x);

    // GT
    let x = Value::<TestConfig>::random(&mut rng, &ATyp::gt());
    let y = x.clone();
    assert_deq!(&x, &y);
    assert_deq!(&y, &x);
}

#[test]
fn test_value_eq_transitivity() {
    // For all values x, y, z: if x == y and y == z then x == z (transitivity)
    let mut rng = test_rng();

    // Scalar
    let x = Value::<TestConfig>::random(&mut rng, &ATyp::scalar());
    let y = x.clone();
    let z = y.clone();
    assert_deq!(&x, &y);
    assert_deq!(&y, &z);
    assert_deq!(&x, &z);

    // Group1
    let x = Value::<TestConfig>::random(&mut rng, &ATyp::g1());
    let y = x.clone();
    let z = y.clone();
    assert_deq!(&x, &y);
    assert_deq!(&y, &z);
    assert_deq!(&x, &z);

    // Group2
    let x = Value::<TestConfig>::random(&mut rng, &ATyp::g2());
    let y = x.clone();
    let z = y.clone();
    assert_deq!(&x, &y);
    assert_deq!(&y, &z);
    assert_deq!(&x, &z);

    // GT
    let x = Value::<TestConfig>::random(&mut rng, &ATyp::gt());
    let y = x.clone();
    let z = y.clone();
    assert_deq!(&x, &y);
    assert_deq!(&y, &z);
    assert_deq!(&x, &z);

    // Vec<Scalar>
    let x = Value::<TestConfig>::random(&mut rng, &ATyp::vec_scalar(5));
    let y = x.clone();
    let z = y.clone();
    assert_deq!(&x, &y);
    assert_deq!(&y, &z);
    assert_deq!(&x, &z);
}

#[test]
fn test_value_eq_normalization() {
    // Test that cloned values are always equal (tests internal normalization)
    let mut rng = test_rng();

    // Test with random points - clones should be equal
    let g1_random = Value::<TestConfig>::random(&mut rng, &ATyp::g1());
    let g1_clone = g1_random.clone();
    assert_deq!(&g1_random, &g1_clone);

    let g2_random = Value::<TestConfig>::random(&mut rng, &ATyp::g2());
    let g2_clone = g2_random.clone();
    assert_deq!(&g2_random, &g2_clone);

    let gt_random = Value::<TestConfig>::random(&mut rng, &ATyp::gt());
    let gt_clone = gt_random.clone();
    assert_deq!(&gt_random, &gt_clone);
}

#[test]
fn pairing_test() {
    let mut rng = test_rng();
    let p = Value::<TestConfig>::random(&mut rng, &ATyp::g1());
    let q = Value::<TestConfig>::random(&mut rng, &ATyp::g1());
    let s = Value::<TestConfig>::random(&mut rng, &ATyp::g2());
    let pair1 = (p.clone() + q.clone()).pair(s.clone());
    let pair2 = p.clone().pair(s.clone());
    let pair3 = q.clone().pair(s.clone());
    let pair4 = pair2 + pair3;
    assert_deq!(&pair1, &pair4);
}

#[test]
fn inverse_test() {
    let mut rng = test_rng();
    let a = Value::<TestConfig>::random(&mut rng, &ATyp::scalar());
    let b = Value::<TestConfig>::random(&mut rng, &ATyp::scalar());
    let c = (&a * &b) / b;
    assert_same(&a, &c);

    let a = Value::<TestConfig>::random(&mut rng, &ATyp::vec_g1(10));
    let b = Value::<TestConfig>::random(&mut rng, &ATyp::scalar());
    let c = (&a * &b) / b;
    assert_same(&a, &c);

    let a = Value::<TestConfig>::random(&mut rng, &ATyp::vec_g2(10));
    let b = Value::<TestConfig>::random(&mut rng, &ATyp::scalar());
    let c = (&a * &b) / b;
    assert_same(&a, &c);

    let a = Value::<TestConfig>::random(&mut rng, &ATyp::g1());
    let b = Value::<TestConfig>::random(&mut rng, &ATyp::scalar());
    let c = (&a * &b) / b;
    assert_same(&a, &c);

    let a = Value::<TestConfig>::random(&mut rng, &ATyp::g2());
    let b = Value::<TestConfig>::random(&mut rng, &ATyp::scalar());
    let c = (&a * &b) / b;
    assert_same(&a, &c);

    let a = Value::<TestConfig>::random(&mut rng, &ATyp::vec_scalar(10));
    let b = Value::<TestConfig>::random(&mut rng, &ATyp::vec_scalar(10));
    let c = &(&b.clone() / &b.clone()) * &a;
    assert_same(&a, &c);
    assert_same(
        &a * &(&b.clone() / &b.clone()),
        &(&b.clone() / &b.clone()) * &a,
    );
    assert_same((&a * &b.clone()) / b.clone(), a);

    let a = Value::<TestConfig>::random(&mut rng, &ATyp::vec_g1(10));
    let b = Value::<TestConfig>::random(&mut rng, &ATyp::vec_scalar(10));
    let c = &(&b.clone() / &b.clone()) * &a;
    assert_same(&a, &c);

    let a = Value::<TestConfig>::random(&mut rng, &ATyp::vec_g2(10));
    let b = Value::<TestConfig>::random(&mut rng, &ATyp::vec_scalar(10));
    let c = &(&b.clone() / &b.clone()) * &a;
    assert_same(&a, &c);

    let a = Value::<TestConfig>::scalar_from_usize(1);
    let b = Value::<TestConfig>::random(&mut rng, &ATyp::vec_scalar(10));
    let c = (&a / &b).dot(b.clone());
    assert_same(&c, Value::<TestConfig>::scalar_from_usize(10));

    let a = Value::<TestConfig>::random(&mut rng, &ATyp::Poly(PolyTyp::Uni { degree: 1 }));
    let b = a.clone() * a.clone();
    let c = b.clone() / a.clone();
    assert_same(&a, &c);
}

// Existing tests below

#[test]
fn test_scalar_from_usize() {
    let val = Value::<TestConfig>::scalar_from_usize(42);
    match val {
        Value::Scalar(f) => assert_eq!(f, Fr::from(42u32)),
        _ => panic!("Expected Scalar"),
    }
}

#[test]
fn test_zero_scalar() {
    let val = Value::<TestConfig>::zero(&ATyp::scalar());
    match val {
        Value::Scalar(f) => assert!(f.is_zero()),
        _ => panic!("Expected Scalar"),
    }
}

#[test]
fn test_zero_g1() {
    let val = Value::<TestConfig>::zero(&ATyp::g1());
    match val {
        Value::G1(g) => assert!(g.is_zero()),
        _ => panic!("Expected G1"),
    }
}

#[test]
fn test_zero_vec() {
    let val = Value::<TestConfig>::zero(&ATyp::vec_scalar(5));
    match &val {
        Value::VecScalar(v) => {
            assert_eq!(v.len(), 5);
            for f in v {
                assert!(f.is_zero());
            }
        }
        _ => panic!("Expected VecScalar"),
    }
}

#[test]
fn test_is_zero_true() {
    let val = Value::<TestConfig>::Scalar(Fr::zero());
    assert!(val.is_zero());
}

#[test]
fn test_is_zero_false() {
    let val = Value::<TestConfig>::Scalar(Fr::from(1u32));
    assert!(!val.is_zero());
}

#[test]
fn test_value_vec_construction() {
    let vec = vec![
        Value::<TestConfig>::Scalar(Fr::from(1u32)),
        Value::<TestConfig>::Scalar(Fr::from(2u32)),
        Value::<TestConfig>::Scalar(Fr::from(3u32)),
    ];
    let val = Value::value_vec(vec);
    match &val {
        Value::VecScalar(v) => assert_eq!(v.len(), 3),
        _ => panic!("Expected VecScalar"),
    }
}

#[test]
fn test_is_vec_true() {
    let val = Value::<TestConfig>::Vec(vec![].into());
    assert!(val.is_vec());
}

#[test]
fn test_is_vec_false() {
    let val = Value::<TestConfig>::Scalar(Fr::zero());
    assert!(!val.is_vec());
}

#[test]
fn test_add_scalars() {
    let a = Value::<TestConfig>::Scalar(Fr::from(10u32));
    let b = Value::<TestConfig>::Scalar(Fr::from(20u32));
    let result = a + b;
    match result {
        Value::Scalar(f) => assert_eq!(f, Fr::from(30u32)),
        _ => panic!("Expected Scalar"),
    }
}

#[test]
fn test_sub_scalars() {
    let a = Value::<TestConfig>::Scalar(Fr::from(50u32));
    let b = Value::<TestConfig>::Scalar(Fr::from(20u32));
    let result = a - b;
    match result {
        Value::Scalar(f) => assert_eq!(f, Fr::from(30u32)),
        _ => panic!("Expected Scalar"),
    }
}

#[test]
fn test_mul_scalars() {
    let a = Value::<TestConfig>::Scalar(Fr::from(6u32));
    let b = Value::<TestConfig>::Scalar(Fr::from(7u32));
    let result = a * b;
    match result {
        Value::Scalar(f) => assert_eq!(f, Fr::from(42u32)),
        _ => panic!("Expected Scalar"),
    }
}

#[test]
fn test_div_scalars() {
    let a = Value::<TestConfig>::Scalar(Fr::from(42u32));
    let b = Value::<TestConfig>::Scalar(Fr::from(6u32));
    let result = a / b;
    match result {
        Value::Scalar(f) => assert_eq!(f, Fr::from(7u32)),
        _ => panic!("Expected Scalar"),
    }
}

#[test]
fn test_equ_scalars_equal() {
    let a = Value::<TestConfig>::Scalar(Fr::from(42u32));
    let b = Value::<TestConfig>::Scalar(Fr::from(42u32));
    assert!(Value::equ(&a, &b));
}

#[test]
fn test_equ_scalars_not_equal() {
    let a = Value::<TestConfig>::Scalar(Fr::from(42u32));
    let b = Value::<TestConfig>::Scalar(Fr::from(43u32));
    assert!(!Value::equ(&a, &b));
}

#[test]
fn test_into_scalar() {
    let val = Value::<TestConfig>::Scalar(Fr::from(42u32));
    let f = val.into_scalar();
    assert_eq!(f, Fr::from(42u32));
}

#[test]
fn test_into_index() {
    let val = Value::<TestConfig>::Index(7);
    let idx = val.to_index();
    assert_eq!(idx, 7);
}

#[test]
fn test_typ_scalar() {
    let val = Value::<TestConfig>::Scalar(Fr::zero());
    assert_eq!(val.typ(), ATyp::scalar());
}

#[test]
fn test_typ_g1() {
    let val = Value::<TestConfig>::G1(Arc::new(<TestConfig as Backend>::G1::generator()));
    assert_eq!(val.typ(), ATyp::g1());
}

#[test]
fn test_typ_g2() {
    let val = Value::<TestConfig>::G2(<TestConfig as Backend>::G2::generator().into());
    assert_eq!(val.typ(), ATyp::g2());
}

#[test]
fn test_typ_index() {
    let val = Value::<TestConfig>::Index(0);
    // Index types have a Fin range, just verify it's a Fin type
    match val.typ() {
        ATyp::Base(ABase::Fin(_)) => {}
        _ => panic!("Expected Fin type for Index"),
    }
}

#[test]
fn test_add_assign() {
    let mut val = Value::<TestConfig>::Scalar(Fr::from(10u32));
    val += Value::<TestConfig>::Scalar(Fr::from(5u32));
    match val {
        Value::Scalar(f) => assert_eq!(f, Fr::from(15u32)),
        _ => panic!("Expected Scalar"),
    }
}

#[test]
fn test_mul_assign() {
    let mut val = Value::<TestConfig>::Scalar(Fr::from(10u32));
    val *= Value::<TestConfig>::Scalar(Fr::from(5u32));
    match val {
        Value::Scalar(f) => assert_eq!(f, Fr::from(50u32)),
        _ => panic!("Expected Scalar"),
    }
}

#[test]
fn test_add_vectors() {
    let v1 = Value::<TestConfig>::vec_scalar(vec![Fr::from(1u32), Fr::from(2u32)]);
    let v2 = Value::<TestConfig>::vec_scalar(vec![Fr::from(10u32), Fr::from(20u32)]);
    let result = v1 + v2;
    match &result {
        Value::VecScalar(v) => {
            assert_eq!(v.len(), 2);
            assert_eq!(v[0], Fr::from(11u32));
            assert_eq!(v[1], Fr::from(22u32));
        }
        _ => panic!("Expected VecScalar"),
    }
}

#[test]
fn test_value_concat() {
    let v1 = Value::<TestConfig>::vec_scalar(vec![Fr::from(1u32)]);
    let v2 = Value::<TestConfig>::vec_scalar(vec![Fr::from(2u32)]);
    let result = v1.value_concat(v2);
    match &result {
        Value::VecScalar(v) => {
            assert_eq!(v.len(), 2);
        }
        _ => panic!("Expected VecScalar"),
    }
}

#[test]
fn test_discriminant_order() {
    // Just verify it returns something consistent
    let scalar = Value::<TestConfig>::Scalar(Fr::zero());
    let g1 = Value::<TestConfig>::G1(Arc::new(<TestConfig as Backend>::G1::generator()));
    let vec = Value::<TestConfig>::Vec(vec![].into());

    assert!(scalar.discriminant_order() < 20);
    assert!(g1.discriminant_order() < 20);
    assert!(vec.discriminant_order() < 20);
}

// New comprehensive algebraic property tests
#[test]
fn test_scalar_associativity_addition() {
    let mut rng = test_rng();
    let a = Value::<TestConfig>::random(&mut rng, &ATyp::scalar());
    let b = Value::<TestConfig>::random(&mut rng, &ATyp::scalar());
    let c = Value::<TestConfig>::random(&mut rng, &ATyp::scalar());

    let left = (a.clone() + b.clone()) + c.clone();
    let right = a + (b + c);
    assert_deq!(left, right);
}

#[test]
fn test_scalar_associativity_multiplication() {
    let mut rng = test_rng();
    let a = Value::<TestConfig>::random(&mut rng, &ATyp::scalar());
    let b = Value::<TestConfig>::random(&mut rng, &ATyp::scalar());
    let c = Value::<TestConfig>::random(&mut rng, &ATyp::scalar());

    let left = (a.clone() * b.clone()) * c.clone();
    let right = a * (b * c);
    assert_deq!(left, right);
}

#[test]
fn test_scalar_distributivity() {
    let mut rng = test_rng();
    let a = Value::<TestConfig>::random(&mut rng, &ATyp::scalar());
    let b = Value::<TestConfig>::random(&mut rng, &ATyp::scalar());
    let c = Value::<TestConfig>::random(&mut rng, &ATyp::scalar());

    let left = a.clone() * (b.clone() + c.clone());
    let right = (a.clone() * b) + (a * c);
    assert_deq!(left, right);
}

#[test]
fn test_scalar_additive_identity() {
    let mut rng = test_rng();
    let a = Value::<TestConfig>::random(&mut rng, &ATyp::scalar());
    let zero = Value::<TestConfig>::zero(&ATyp::scalar());

    assert_deq!(a.clone() + zero, a);
}

#[test]
fn test_scalar_multiplicative_identity() {
    let mut rng = test_rng();
    let a = Value::<TestConfig>::random(&mut rng, &ATyp::scalar());
    let one = Value::<TestConfig>::Scalar(Fr::from(1u32));

    assert_deq!(a.clone() * one, a);
}

#[test]
fn test_scalar_additive_inverse() {
    let mut rng = test_rng();
    let a = Value::<TestConfig>::random(&mut rng, &ATyp::scalar());
    let zero = Value::<TestConfig>::zero(&ATyp::scalar());

    let result = a.clone() - a;
    assert_deq!(result, zero);
}

#[test]
fn test_g1_associativity_addition() {
    let mut rng = test_rng();
    let a = Value::<TestConfig>::random(&mut rng, &ATyp::g1());
    let b = Value::<TestConfig>::random(&mut rng, &ATyp::g1());
    let c = Value::<TestConfig>::random(&mut rng, &ATyp::g1());

    let left = (a.clone() + b.clone()) + c.clone();
    let right = a + (b + c);
    assert_deq!(left, right);
}

#[test]
fn test_g1_additive_identity() {
    let mut rng = test_rng();
    let a = Value::<TestConfig>::random(&mut rng, &ATyp::g1());
    let zero = Value::<TestConfig>::zero(&ATyp::g1());

    assert_deq!(a.clone() + zero, a);
}

#[test]
fn test_g1_scalar_distributivity() {
    let mut rng = test_rng();
    let g = Value::<TestConfig>::random(&mut rng, &ATyp::g1());
    let a = Value::<TestConfig>::random(&mut rng, &ATyp::scalar());
    let b = Value::<TestConfig>::random(&mut rng, &ATyp::scalar());

    let left = g.clone() * (a.clone() + b.clone());
    let right = (g.clone() * a) + (g * b);

    // Subtract to check if difference is zero (mathematical equality)
    let diff = left.clone() - right.clone();
    assert!(
        diff.is_zero(),
        "G1 scalar distributivity failed: left - right = {:?}",
        diff
    );
}

#[test]
fn test_g2_associativity_addition() {
    let mut rng = test_rng();
    let a = Value::<TestConfig>::random(&mut rng, &ATyp::g2());
    let b = Value::<TestConfig>::random(&mut rng, &ATyp::g2());
    let c = Value::<TestConfig>::random(&mut rng, &ATyp::g2());

    let left = (a.clone() + b.clone()) + c.clone();
    let right = a + (b + c);
    assert_deq!(left, right);
}

#[test]
fn test_g2_additive_identity() {
    let mut rng = test_rng();
    let a = Value::<TestConfig>::random(&mut rng, &ATyp::g2());
    let zero = Value::<TestConfig>::zero(&ATyp::g2());

    assert_deq!(a.clone() + zero, a);
}

#[test]
fn test_vec_scalar_associativity_addition() {
    let mut rng = test_rng();
    let a = Value::<TestConfig>::random(&mut rng, &ATyp::vec_scalar(5));
    let b = Value::<TestConfig>::random(&mut rng, &ATyp::vec_scalar(5));
    let c = Value::<TestConfig>::random(&mut rng, &ATyp::vec_scalar(5));

    let left = (a.clone() + b.clone()) + c.clone();
    let right = a + (b + c);
    assert_deq!(left, right);
}

#[test]
fn test_vec_scalar_distributivity() {
    let mut rng = test_rng();
    let a = Value::<TestConfig>::random(&mut rng, &ATyp::vec_scalar(5));
    let b = Value::<TestConfig>::random(&mut rng, &ATyp::vec_scalar(5));
    let c = Value::<TestConfig>::random(&mut rng, &ATyp::vec_scalar(5));

    let left = a.clone() * (b.clone() + c.clone());
    let right = (a.clone() * b) + (a * c);
    assert_deq!(left, right);
}

#[test]
fn test_index_commutativity() {
    let a = Value::<TestConfig>::Index(5);
    let b = Value::<TestConfig>::Index(7);
    assert_deq!(a.clone() + b.clone(), b.clone() + a.clone());
    assert_deq!(a.clone() * b.clone(), b * a);
}

#[test]
fn test_poly_operations() {
    let mut rng = test_rng();
    let a = Value::<TestConfig>::random(&mut rng, &ATyp::vec_scalar(4));
    let b = Value::<TestConfig>::random(&mut rng, &ATyp::vec_scalar(4));

    let p1 = a.value_poly();
    let p2 = b.value_poly();

    let sum = p1 + p2;
    match sum {
        Value::Poly(_) => {}
        _ => panic!("Expected Poly"),
    }
}

#[test]
fn test_mle_operations() {
    let mut rng = test_rng();
    let a = Value::<TestConfig>::random(&mut rng, &ATyp::vec_scalar(8));

    let mle = a.value_mle();
    match mle {
        Value::Poly(p) => {
            assert!(matches!(
                &*p.normalize(),
                PolyVariant::DenseMle(_) | PolyVariant::SparseMle(_)
            ));
            assert_eq!(p.num_vars(), 3);
        }
        _ => panic!("Expected Poly(MLE)"),
    }
}

// New comprehensive tests for uncovered operations

#[test]
fn test_division_operations() {
    let a = Value::<TestConfig>::scalar_from_usize(10);
    let b = Value::<TestConfig>::scalar_from_usize(2);
    let c = &a / &b;
    let expected = Value::<TestConfig>::scalar_from_usize(5);
    assert_deq!(&c, &expected);

    // Division by one
    let one = Value::<TestConfig>::scalar_from_usize(1);
    let result = &a / &one;
    assert_deq!(&result, &a);
}

#[test]
fn test_remainder_operations() {
    // value_rem computes self % other and stores in other
    let a = Value::<TestConfig>::Index(10);
    let mut b = Value::<TestConfig>::Index(3);
    a.value_rem(&mut b).unwrap();
    assert_deq!(&b, &Value::<TestConfig>::Index(1));

    // Using % operator with references
    let a = Value::<TestConfig>::Index(10);
    let b = Value::<TestConfig>::Index(3);
    let c = &a % &b;
    assert_deq!(&c, &Value::<TestConfig>::Index(1));
}

#[test]
fn test_bitxor_as_pow() {
    // In this DSL, ^ operator is used for exponentiation, not XOR
    let base = Value::<TestConfig>::scalar_from_usize(2);
    let exp = Value::<TestConfig>::Index(3);
    let result = &base ^ &exp;
    assert_deq!(&result, &Value::<TestConfig>::scalar_from_usize(8));

    // Test with Index ^ Index
    let base = Value::<TestConfig>::Index(3);
    let exp = Value::<TestConfig>::Index(2);
    let result = &base ^ &exp;
    assert_deq!(&result, &Value::<TestConfig>::Index(9));
}

#[test]
fn test_value_pow() {
    // value_pow(a, b) computes a^b and stores result in b
    let base = Value::<TestConfig>::scalar_from_usize(2);
    let mut exp = Value::<TestConfig>::Index(3);
    base.value_pow(&mut exp);
    // Result is 2^3 = 8, stored in exp
    assert_deq!(&exp, &Value::<TestConfig>::scalar_from_usize(8));
}

#[test]
fn test_value_pow_index_even_composite_exponent() {
    let base = Value::<TestConfig>::Index(2);
    let exp = Value::<TestConfig>::Index(6);
    let result = &base ^ &exp;

    assert_deq!(&result, &Value::<TestConfig>::Index(64));
}

#[test]
fn test_value_dot() {
    let mut rng = test_rng();
    let a = Value::<TestConfig>::random(&mut rng, &ATyp::vec_scalar(5));
    let mut b = Value::<TestConfig>::random(&mut rng, &ATyp::vec_scalar(5));
    // value_dot(a, b) computes dot product and stores in b
    a.value_dot(&mut b);
    match b {
        Value::Scalar(_) => {}
        _ => panic!("Expected Scalar result from dot product"),
    }
}

#[test]
fn test_value_concat_extended() {
    let a = Value::<TestConfig>::vec_scalar(vec![Fr::from(1u64), Fr::from(2u64)]);
    let b = Value::<TestConfig>::vec_scalar(vec![Fr::from(3u64), Fr::from(4u64)]);
    let c = a.value_concat(b);
    match c {
        Value::VecScalar(v) => assert_eq!(v.len(), 4),
        _ => panic!("Expected VecScalar"),
    }

    let a = Value::<TestConfig>::VecIndex(vec![1, 2].into());
    let b = Value::<TestConfig>::VecIndex(vec![3, 4].into());
    let c = a.value_concat(b);
    match c {
        Value::VecIndex(v) => assert_eq!(v.len(), 4),
        _ => panic!("Expected VecIndex"),
    }
}

#[test]
fn test_elliptic_curve_pairing() {
    // value_pair and pair() perform pairing operations G1 x G2 -> GT
    let g1 = Value::<TestConfig>::G1(Arc::new(<TestConfig as Backend>::G1::generator()));
    let g2 = Value::<TestConfig>::G2(<TestConfig as Backend>::G2::generator().into());

    let gt_result = g1.pair(g2);
    match gt_result {
        Value::GT(_) => {}
        _ => panic!("Expected GT result from pairing"),
    }
}

#[test]
fn test_equ_static() {
    let a = Value::<TestConfig>::scalar_from_usize(5);
    let b = Value::<TestConfig>::scalar_from_usize(5);
    let c = Value::<TestConfig>::scalar_from_usize(3);

    assert!(Value::<TestConfig>::equ(&a, &b));
    assert!(!Value::<TestConfig>::equ(&a, &c));
}

#[test]
fn test_is_one() {
    let one = Value::<TestConfig>::scalar_from_usize(1);
    let two = Value::<TestConfig>::scalar_from_usize(2);

    assert!(one.is_one());
    assert!(!two.is_one());

    let one_idx = Value::<TestConfig>::Index(1);
    assert!(one_idx.is_one());
}

#[test]
fn test_zero_creation() {
    let scalar_zero = Value::<TestConfig>::zero(&ATyp::scalar());
    match scalar_zero {
        Value::Scalar(s) => assert!(s.is_zero()),
        _ => panic!("Expected Scalar"),
    }

    let g1_zero = Value::<TestConfig>::zero(&ATyp::g1());
    match g1_zero {
        Value::G1(_) => {}
        _ => panic!("Expected G1"),
    }

    let index_zero = Value::<TestConfig>::zero(&ATyp::fin(CRange::from_raw(0, 1, 10)));
    assert_deq!(index_zero, Value::<TestConfig>::Index(0));
}

#[test]
fn test_discriminant_order_extended() {
    let idx_val = Value::<TestConfig>::Index(5);
    let scalar_val = Value::<TestConfig>::scalar_from_usize(10);

    // Just ensure they return different values and don't panic
    let _d2 = idx_val.discriminant_order();
    let _d3 = scalar_val.discriminant_order();
}

#[test]
fn test_typ_method() {
    let scalar = Value::<TestConfig>::scalar_from_usize(5);
    let typ = scalar.typ();
    assert!(typ.is_scalar());

    let idx = Value::<TestConfig>::Index(5);
    let _typ = idx.typ();
}

#[test]
fn test_serialize_value() {
    use crate::value::value_to_bytes;

    let scalar = Value::<TestConfig>::scalar_from_usize(42);
    assert_eq!(value_to_bytes(&scalar).len(), 32);

    let idx = Value::<TestConfig>::Index(10);
    assert_eq!(value_to_bytes(&idx).len(), 8);
}

#[test]
fn test_value_eval() {
    use crate::VirtualPolynomial;
    use crate::poly::variant::DenseUni;
    // Create a polynomial from coefficients [1, 2, 3]
    // This represents 1 + 2x + 3x^2
    let coeffs_vec = vec![Fr::from(1u64), Fr::from(2u64), Fr::from(3u64)];
    let poly_variant = PolyVariant::DenseUni(DenseUni::new(coeffs_vec));
    let poly = Value::<TestConfig>::Poly(Arc::new(VirtualPolynomial::from_poly(poly_variant)));

    // Evaluate at a single scalar point x = 2: 1 + 2·2 + 3·4 = 17.
    let result = poly
        .clone()
        .value_eval(Value::<TestConfig>::Scalar(Fr::from(2u64)));
    assert_deq!(result, Value::<TestConfig>::Scalar(Fr::from(17u64)));

    // The same point given as an Index yields the same scalar evaluation.
    let result_idx = poly.value_eval(Value::<TestConfig>::Index(2));
    assert_deq!(result_idx, Value::<TestConfig>::Scalar(Fr::from(17u64)));
}

#[test]
fn test_ram_operation() {
    let arr =
        Value::<TestConfig>::vec_scalar(vec![Fr::from(10u64), Fr::from(20u64), Fr::from(30u64)]);
    let idx = Value::<TestConfig>::Index(1);
    let result = arr.ram(idx);
    assert_deq!(result, Value::<TestConfig>::Scalar(Fr::from(20u64)));
}

#[test]
fn test_vec_operations() {
    let mut rng = test_rng();

    // Vec<G1> operations
    let a = Value::<TestConfig>::random(&mut rng, &ATyp::vec_g1(5));
    let b = Value::<TestConfig>::random(&mut rng, &ATyp::vec_g1(5));
    let _c = &a + &b;

    // Vec<G2> operations
    let a = Value::<TestConfig>::random(&mut rng, &ATyp::vec_g2(5));
    let b = Value::<TestConfig>::random(&mut rng, &ATyp::vec_g2(5));
    let _c = &a + &b;

    // Vec<GT> operations
    let a = Value::<TestConfig>::random(&mut rng, &ATyp::vec_gt(5));
    let b = Value::<TestConfig>::random(&mut rng, &ATyp::vec_gt(5));
    let _c = &a + &b;
}

#[test]
fn test_scalar_multiplication_variants() {
    let scalar = Value::<TestConfig>::scalar_from_usize(5);

    // Scalar * G1
    let g1 = Value::<TestConfig>::G1(Arc::new(<TestConfig as Backend>::G1::generator()));
    let _result = &scalar * &g1;
    let _result = &g1 * &scalar;

    // Scalar * G2
    let g2 = Value::<TestConfig>::G2(<TestConfig as Backend>::G2::generator().into());
    let _result = &scalar * &g2;
    let _result = &g2 * &scalar;

    // Scalar * G1Affine
    let g1_affine = Value::<TestConfig>::G1Affine(Arc::new(
        <TestConfig as Backend>::G1::generator().normalize(),
    ));
    let _result = &scalar * &g1_affine;

    // Scalar * G2Affine
    let g2_affine =
        Value::<TestConfig>::G2Affine(<TestConfig as Backend>::G2::generator().normalize().into());
    let _result = &scalar * &g2_affine;
}

#[test]
fn test_vec_scalar_operations() {
    let mut rng = test_rng();

    // VecScalar * Scalar
    let vec_scalar = Value::<TestConfig>::random(&mut rng, &ATyp::vec_scalar(5));
    let scalar = Value::<TestConfig>::scalar_from_usize(3);
    let _result = &vec_scalar * &scalar;

    // VecIndex * Index
    let vec_idx =
        Value::<TestConfig>::random(&mut rng, &ATyp::vec_fin(CRange::from_raw(0, 1, 10), 5));
    let idx = Value::<TestConfig>::Index(2);
    let _result = &vec_idx * &idx;
}

#[test]
fn test_mutable_operations() {
    let mut a = Value::<TestConfig>::scalar_from_usize(5);
    let b = Value::<TestConfig>::scalar_from_usize(3);

    a += b.clone();
    assert_deq!(&a, &Value::<TestConfig>::scalar_from_usize(8));

    let mut a = Value::<TestConfig>::scalar_from_usize(2);
    a *= b;
    assert_deq!(&a, &Value::<TestConfig>::scalar_from_usize(6));
}

#[test]
fn test_sub_operations() {
    let a = Value::<TestConfig>::scalar_from_usize(10);
    let b = Value::<TestConfig>::scalar_from_usize(3);
    let c = &a - &b;
    assert_deq!(&c, &Value::<TestConfig>::scalar_from_usize(7));

    let mut rng = test_rng();
    let a = Value::<TestConfig>::random(&mut rng, &ATyp::g1());
    let b = Value::<TestConfig>::random(&mut rng, &ATyp::g1());
    let _c = &a - &b;
}

#[test]
fn test_div_by_constant_poly() {
    use crate::VirtualPolynomial;

    // Test Index / constant polynomial
    let index_val = Value::<TestConfig>::Index(20);
    let const_poly = VirtualPolynomial::<Fr>::constant(Fr::from(5u64), 1);
    let poly_val = Value::<TestConfig>::Poly(Arc::new(const_poly));

    let result = &index_val / &poly_val;
    // 20 / 5 = 4
    assert_deq!(&result, &Value::<TestConfig>::scalar_from_usize(4));

    // Test Scalar / constant polynomial
    let scalar_val = Value::<TestConfig>::Scalar(Fr::from(100u64));
    let const_poly = VirtualPolynomial::<Fr>::constant(Fr::from(4u64), 1);
    let poly_val = Value::<TestConfig>::Poly(Arc::new(const_poly));

    let result = &scalar_val / &poly_val;
    // 100 / 4 = 25
    assert_deq!(&result, &Value::<TestConfig>::scalar_from_usize(25));
}

#[test]
fn test_div_by_product_of_constants() {
    use crate::VirtualPolynomial;
    use std::sync::Arc;

    // Create a virtual polynomial that is a product of constants: 2 * 3 * 4 = 24
    let c1 = VirtualPolynomial::from_poly(PolyVariant::<Fr>::constant(Fr::from(3u64), 1));
    let c2 = VirtualPolynomial::from_poly(PolyVariant::<Fr>::constant(Fr::from(4u64), 1));
    let vp = c1.poly_mul(&c2).poly_mul_scalar(Fr::from(2u64));

    // Verify the polynomial is indeed constant with value 24
    assert_eq!(vp.clone().to_scalar(), Some(Fr::from(24u64)));

    // Test division: 240 / 24 = 10
    let scalar_val = Value::<TestConfig>::Scalar(Fr::from(240u64));
    let poly_val = Value::<TestConfig>::Poly(Arc::new(vp));

    let result = &scalar_val / &poly_val;
    assert_deq!(&result, &Value::<TestConfig>::scalar_from_usize(10));
}

#[test]
#[should_panic(expected = "Cannot divide by non-constant polynomial")]
fn test_div_by_non_constant_poly_panics() {
    use crate::VirtualPolynomial;
    use crate::poly::variant::DenseUni;

    // Create a non-constant polynomial: 1 + 2x
    let poly = PolyVariant::DenseUni(DenseUni::new(vec![Fr::from(1u64), Fr::from(2u64)]));
    let vp = VirtualPolynomial::from_poly(poly);

    // Verify it's not constant
    assert_eq!(vp.clone().to_scalar(), None);

    // This should panic
    let scalar_val = Value::<TestConfig>::Scalar(Fr::from(100u64));
    let poly_val = Value::<TestConfig>::Poly(Arc::new(vp));
    let _result = &scalar_val / &poly_val;
}

// A product of MLE factors in two variables is a true multivariate polynomial (a
// `General<2, 2>`): it is absorbed by its monomials, whatever the order of its factors.
#[test]
fn a_product_of_tables_is_absorbed_by_its_monomials() {
    use crate::VirtualPolynomial;
    use crate::value::value_to_bytes_at;

    let table = |values: [u64; 4]| VirtualPolynomial::dense_mle(2, values.map(Fr::from).to_vec());
    let (f, g) = (table([1, 2, 3, 4]), table([5, 6, 7, 9]));
    let typ = ATyp::vpoly(2, 2);
    let bytes =
        |p: VirtualPolynomial<Fr>| value_to_bytes_at(&Value::<TestConfig>::Poly(Arc::new(p)), &typ);
    let expanded =
        VirtualPolynomial::from_poly(PolyVariant::SparseMultivariate(f.poly_mul(&g).expand()));
    assert_eq!(bytes(f.poly_mul(&g)), bytes(g.poly_mul(&f)));
    assert_eq!(bytes(f.poly_mul(&g)), bytes(expanded));
}

#[cfg(test)]
mod test_into_scalar {
    use crate::poly::variant::{DenseMle, DenseUni};
    use ark_bls12_381::Fr;
    use ark_ff::Zero;

    #[test]
    fn test_poly_variant_into_scalar() {
        use crate::PolyVariant;

        // Constant univariate
        let const_uni = PolyVariant::<Fr>::DenseUni(DenseUni::new(vec![Fr::from(42u64)]));
        assert_eq!(const_uni.to_scalar(), Some(Fr::from(42u64)));

        // Non-constant univariate
        let non_const =
            PolyVariant::<Fr>::DenseUni(DenseUni::new(vec![Fr::from(1u64), Fr::from(2u64)]));
        assert_eq!(non_const.to_scalar(), None);

        // Constant MLE (0 vars)
        let const_mle = PolyVariant::<Fr>::DenseMle(DenseMle::new(0, vec![Fr::from(7u64)]));
        assert_eq!(const_mle.to_scalar(), Some(Fr::from(7u64)));

        // Non-constant MLE
        let non_const_mle =
            PolyVariant::<Fr>::DenseMle(DenseMle::new(1, vec![Fr::from(1u64), Fr::from(2u64)]));
        assert_eq!(non_const_mle.to_scalar(), None);
    }

    #[test]
    fn test_virtual_polynomial_into_scalar() {
        use crate::{PolyVariant, VirtualPolynomial};

        // Scalar virtual polynomial
        let vp_scalar = VirtualPolynomial::<Fr>::constant(Fr::from(100u64), 1);
        assert_eq!(vp_scalar.to_scalar(), Some(Fr::from(100u64)));

        // Product of constants: 2 * 3 * 4 = 24
        let c1 = VirtualPolynomial::from_poly(PolyVariant::<Fr>::constant(Fr::from(3u64), 1));
        let c2 = VirtualPolynomial::from_poly(PolyVariant::<Fr>::constant(Fr::from(4u64), 1));
        let vp_product = c1.poly_mul(&c2).poly_mul_scalar(Fr::from(2u64));
        assert_eq!(vp_product.to_scalar(), Some(Fr::from(24u64)));

        // Sum of constants: 5 + 7 = 12
        let vp_sum =
            VirtualPolynomial::<Fr>::constant(Fr::from(5u64), 1).add_constant(Fr::from(7u64));
        assert_eq!(vp_sum.to_scalar(), Some(Fr::from(12u64)));

        // Mixed with non-constant
        let c = VirtualPolynomial::from_poly(PolyVariant::<Fr>::constant(Fr::from(5u64), 1));
        let nc = VirtualPolynomial::from_poly(PolyVariant::<Fr>::DenseUni(DenseUni::new(vec![
            Fr::from(1u64),
            Fr::from(2u64),
        ])));
        let vp_mixed = c.poly_mul(&nc);
        assert_eq!(vp_mixed.to_scalar(), None);

        // Empty polynomial (zero)
        let vp_empty = VirtualPolynomial::<Fr>::constant(Fr::zero(), 1);
        assert_eq!(vp_empty.to_scalar(), Some(Fr::zero()));
    }
}

#[test]
fn test_poly_vector_reduction_pbt() {
    arbtest::arbtest(|u| {
        let mut rng = test_rng();
        // Generate vector length 1..=6
        let len: usize = u.int_in_range(1..=6)?;

        // Generate polynomial type:
        // 0: Uni
        // 1: Mle
        // 2: VPoly
        let poly_type_choice: u8 = u.int_in_range(0..=2)?;
        let atyp = match poly_type_choice {
            0 => {
                let deg: usize = u.int_in_range(0..=4)?;
                ATyp::uni(deg)
            }
            1 => {
                let vars: usize = u.int_in_range(1..=3)?;
                ATyp::mle(vars)
            }
            _ => {
                let vars: usize = u.int_in_range(2..=3)?;
                let deg: usize = u.int_in_range(1..=3)?;
                ATyp::vpoly(vars, deg)
            }
        };

        // Generate 'len' random polynomials of the chosen type
        let mut elems = Vec::with_capacity(len);
        for _ in 0..len {
            elems.push(Value::<TestConfig>::random(&mut rng, &atyp));
        }

        // Test value_vec construction
        let vec_val = Value::value_vec(elems.clone());

        // Assert it is constructed as Value::Vec(v)
        let Value::Vec(ref internal_vec) = vec_val else {
            panic!(
                "Expected Value::Vec for vector of polynomials, found {}",
                vec_val
            );
        };
        assert_eq!(internal_vec.len(), len);

        // Test reduction under Addition
        let reduced_add = vec_val.clone().value_reduce(lang::ast::BinOp::Add).unwrap();
        assert!(matches!(reduced_add, Value::Poly(_)));

        // Test reduction under Multiplication
        let reduced_mul = vec_val.value_reduce(lang::ast::BinOp::Mul).unwrap();
        assert!(matches!(reduced_mul, Value::Poly(_)));

        Ok(())
    });
}

#[test]
fn test_value_concat_pbt() {
    arbtest::arbtest(|u| {
        let mut rng = test_rng();
        // Generate random vector lengths from 0 to 10
        let len1: usize = u.int_in_range(0..=10)?;
        let len2: usize = u.int_in_range(0..=10)?;

        // Choose a value type:
        // 0: Scalar
        // 1: G1
        // 2: G2
        // 3: GT
        let ty: u8 = u.int_in_range(0..=3)?;
        let atyp = match ty {
            0 => ATyp::scalar(),
            1 => ATyp::g1(),
            2 => ATyp::g2(),
            _ => ATyp::gt(),
        };

        // Generate flat elements for left and right operands using random generator
        let mut elems1 = Vec::with_capacity(len1);
        for _ in 0..len1 {
            elems1.push(Value::<TestConfig>::random(&mut rng, &atyp));
        }

        let mut elems2 = Vec::with_capacity(len2);
        for _ in 0..len2 {
            elems2.push(Value::<TestConfig>::random(&mut rng, &atyp));
        }

        // Construct left and right Values using random representation format:
        // 0: Natural vector representation (VecScalar, VecG1, etc.)
        // 1: Generic Value::Vec
        // 2: Single element (only if len == 1)
        let make_value = |elems: Vec<Value<TestConfig>>, format: u8| -> Value<TestConfig> {
            match format {
                0 => {
                    if elems.is_empty() {
                        match ty {
                            0 => Value::vec_scalar(vec![]),
                            1 => Value::vec_g1(vec![]),
                            2 => Value::vec_g2(vec![]),
                            _ => Value::vec_gt(vec![]),
                        }
                    } else {
                        match ty {
                            0 => Value::vec_scalar(
                                elems
                                    .iter()
                                    .map(|e| match e {
                                        Value::Scalar(s) => *s,
                                        _ => panic!(),
                                    })
                                    .collect(),
                            ),
                            1 => Value::vec_g1(
                                elems
                                    .iter()
                                    .map(|e| match e {
                                        Value::G1(g) => **g,
                                        _ => panic!(),
                                    })
                                    .collect(),
                            ),
                            2 => Value::vec_g2(
                                elems
                                    .iter()
                                    .map(|e| match e {
                                        Value::G2(g) => **g,
                                        _ => panic!(),
                                    })
                                    .collect(),
                            ),
                            _ => Value::vec_gt(
                                elems
                                    .iter()
                                    .map(|e| match e {
                                        Value::GT(g) => **g,
                                        _ => panic!(),
                                    })
                                    .collect(),
                            ),
                        }
                    }
                }
                1 => Value::Vec(elems.into()),
                _ => {
                    assert_eq!(elems.len(), 1);
                    elems[0].clone()
                }
            }
        };

        let make_format_range = |len: usize| -> std::ops::RangeInclusive<u8> {
            if len == 0 {
                0..=0
            } else if len == 1 {
                0..=2
            } else {
                0..=1
            }
        };

        let format1 = u.int_in_range(make_format_range(len1))?;
        let left = make_value(elems1.clone(), format1);

        let format2 = u.int_in_range(make_format_range(len2))?;
        let right = make_value(elems2.clone(), format2);

        // 1. Direct evaluation via Value::value_concat
        let result_val = left.clone().value_concat(right.clone());

        // Extract elements from resulting value
        let value_elements = |val: Value<TestConfig>| -> Vec<Value<TestConfig>> {
            match val {
                Value::Scalar(s) => vec![Value::Scalar(s)],
                Value::VecScalar(v) => v.into_vec().into_iter().map(Value::Scalar).collect(),
                Value::G1(g) => vec![Value::G1(g)],
                Value::VecG1(v) => v.into_vec().into_iter().map(Value::g1).collect(),
                Value::G2(g) => vec![Value::G2(g)],
                Value::VecG2(v) => v.into_vec().into_iter().map(Value::g2).collect(),
                Value::GT(g) => vec![Value::GT(g)],
                Value::VecGT(v) => v.into_vec().into_iter().map(Value::gt).collect(),
                Value::Vec(v) => v.into_vec(),
                _ => panic!("Unexpected value type in concat test: {:?}", val),
            }
        };

        let mut expected_elems = elems1.clone();
        expected_elems.extend(elems2.clone());
        let actual_elems = value_elements(result_val);
        assert_eq!(actual_elems, expected_elems);

        // 2. Compiler simplification evaluation via Op::concat
        let expected_typ = ATyp::Vec(Box::new(atyp.clone()), len1 + len2);

        let make_op = |elems: Vec<Value<TestConfig>>,
                       format: u8|
         -> crate::ir::op::Op<TestConfig, crate::ir::op::Ref> {
            match format {
                0 => {
                    let val = make_value(elems, format);
                    crate::ir::op::Op::Value(val)
                }
                1 => {
                    let ops: Vec<crate::ir::op::HOp<TestConfig>> = elems
                        .into_iter()
                        .map(|e| crate::ir::op::mk::<TestConfig>(crate::ir::op::Op::Value(e)))
                        .collect();
                    crate::ir::op::Op::Vec(ops)
                }
                _ => {
                    assert_eq!(elems.len(), 1);
                    crate::ir::op::Op::Value(elems[0].clone())
                }
            }
        };

        let op_left = make_op(elems1, format1);
        let op_right = make_op(elems2, format2);

        let op_res = crate::ir::op::Op::concat(op_left, op_right, expected_typ);

        fn eval_op_local(
            op: &crate::ir::op::Op<TestConfig, crate::ir::op::Ref>,
        ) -> Value<TestConfig> {
            match op {
                crate::ir::op::Op::Value(val) => val.clone(),
                crate::ir::op::Op::Vec(ops) => {
                    let vals: Vec<Value<TestConfig>> = ops
                        .iter()
                        .map(|op_ref| eval_op_local(op_ref.get()))
                        .collect();
                    Value::Vec(vals.into())
                }
                crate::ir::op::Op::Bin(lang::ast::BinOp::Concat, op1, op2, _) => {
                    let val1 = eval_op_local(op1.get());
                    let val2 = eval_op_local(op2.get());
                    val1.value_concat(val2)
                }
                _ => panic!("Unsupported Op in eval_op_local: {:?}", op),
            }
        }

        let eval_res = eval_op_local(&op_res);
        let eval_elems = value_elements(eval_res);
        assert_eq!(eval_elems, expected_elems);

        Ok(())
    });
}

// A slice `v[a..b]` lowers to `ram_ref` with a contiguous index run and is a
// view of `v`; it must be indistinguishable from the gathered copy it replaces:
// equal, and with the same transcript bytes.
#[test]
fn ram_ref_slice_matches_the_gathered_copy() {
    use crate::value::value_to_bytes;
    let mut rng = test_rng();
    let points: Vec<G1Affine<TestConfig>> = (0..8)
        .map(|_| <TestConfig as Backend>::G1::rand(&mut rng).normalize())
        .collect();
    let scalars: Vec<Fr> = (0..8u64).map(Fr::from).collect();
    let run = Value::<TestConfig>::VecIndex((2..6).collect());
    for (v, copy) in [
        (
            Value::<TestConfig>::vec_g1_affine(points.clone()),
            Value::<TestConfig>::vec_g1_affine(points[2..6].to_vec()),
        ),
        (
            Value::<TestConfig>::vec_scalar(scalars.clone()),
            Value::<TestConfig>::vec_scalar(scalars[2..6].to_vec()),
        ),
    ] {
        let view = v.ram_ref(&run);
        assert_eq!(view, copy);
        assert_eq!(value_to_bytes(&view), value_to_bytes(&copy));
    }
}

// Slicing a G2 key is a view of both its points and the backend's precomputations for
// them: equal (and serialized identically) to a key of the copied points, and its
// keyed multi-pairing over the view is the plain one.
#[test]
fn ram_ref_slice_of_a_g2_key_matches_the_copy() {
    use crate::value::value_to_bytes;
    type G2 = <TestConfig as Backend>::G2;
    let mut rng = test_rng();
    let points: Vec<_> = (0..6).map(|_| G2::rand(&mut rng).normalize()).collect();
    let v = Value::<TestConfig>::vec_g2_key(points.clone());
    let view = v.ram_ref(&Value::VecIndex((1..4).collect()));
    let copy = Value::<TestConfig>::vec_g2_key(points[1..4].to_vec());
    assert_eq!(view, copy);
    assert_eq!(value_to_bytes(&view), value_to_bytes(&copy));
    let Value::VecG2Affine(p) = &view else {
        unreachable!()
    };
    let g1: Vec<_> = (0..3)
        .map(|_| <TestConfig as Backend>::G1::rand(&mut rng))
        .collect();
    let g2: Vec<G2> = points[1..4].iter().map(|&p| p.into()).collect();
    let keyed = p.precomputed().map(|_| TestConfig::multi_pairing(&g1, p));
    assert_eq!(
        keyed,
        Some(<<TestConfig as Backend>::P as crate::Pairing>::multi_pairing(&g1, &g2))
    );
}

/// The address of a value's heap payload, if it has one. Exhaustive on
/// purpose: a new variant must say here whether it owns heap data, and
/// [`cloning_a_value_shares_its_heap_payload`] then checks that a clone shares
/// it instead of copying it.
fn heap_payload(v: &Value<ArkBls12_381>) -> Option<*const u8> {
    match v {
        Value::VecIndex(x) => Some(x.as_ptr().cast()),
        Value::VecScalar(x) => Some(x.as_ptr().cast()),
        Value::VecG1(x) => Some(x.as_ptr().cast()),
        Value::VecG2(x) => Some(x.as_ptr().cast()),
        Value::VecGT(x) => Some(x.as_ptr().cast()),
        Value::VecG1Affine(x) => Some(x.as_ptr().cast()),
        Value::VecG2Affine(x) => Some(x.as_ptr().cast()),
        Value::Vec(x) => Some(x.as_ptr().cast()),
        Value::G2(x) => Some(Arc::as_ptr(x).cast()),
        Value::GT(x) => Some(Arc::as_ptr(x).cast()),
        Value::G2Affine(x) => Some(Arc::as_ptr(x).cast()),
        Value::Poly(x) => Some(Arc::as_ptr(x).cast()),
        // Inline (no heap data), or a structurally shared `im` map.
        Value::Index(_)
        | Value::Scalar(_)
        | Value::G1(_)
        | Value::G1Affine(_)
        | Value::Record(_)
        | Value::Unit
        | Value::Bool(_) => None,
    }
}

/// A `Value` is a cheap handle: cloning one never copies heap data. The
/// runtime hands every reader a clone, and a caller lends an input by passing
/// one, so a clone that copied would cost memory and break the benchmarks'
/// like-for-like accounting.
#[test]
fn cloning_a_value_shares_its_heap_payload() {
    type C = ArkBls12_381;
    let g2 = <C as Backend>::G2::zero();
    let g2a = g2.normalize();
    let values: Vec<Value<C>> = vec![
        Value::VecIndex(vec![1, 2, 3].into()),
        Value::vec_scalar(vec![Fr::from(1u64); 3]),
        Value::vec_g1(vec![<C as Backend>::G1::zero(); 3]),
        Value::vec_g2(vec![g2; 3]),
        Value::vec_gt(vec![Default::default(); 3]),
        Value::vec_g1_affine(vec![<C as Backend>::G1::zero().normalize(); 3]),
        Value::vec_g2_affine(vec![g2a; 3]),
        Value::vec_g2_key(vec![g2a; 3]),
        Value::Vec(vec![Value::Index(1), Value::Index(2)].into()),
        Value::g2(g2),
        Value::gt(Default::default()),
        Value::g2_affine(g2a),
        Value::vec_scalar(vec![Fr::from(1u64); 2]).value_poly(),
    ];
    for v in &values {
        let payload = heap_payload(v).unwrap_or_else(|| panic!("{v} has no heap payload"));
        let clone = v.clone();
        assert_eq!(heap_payload(&clone), Some(payload), "cloning {v} copied it");
    }
}

/// `Value` is a handle the runtime copies once per holder, so its size is
/// a memory cost on every protocol; clippy's `large_enum_variant` cannot see
/// it (type parameters count as zero-sized). Grow it only on purpose.
#[test]
fn a_value_is_forty_bytes() {
    assert_eq!(size_of::<Value<ArkBls12_381>>(), 40);
}

#[test]
fn conforms_to_accepts_every_representation_of_a_type() {
    use share::Ctx;
    type V = Value<TestConfig>;
    type G1 = <TestConfig as Backend>::G1;
    type G2 = <TestConfig as Backend>::G2;
    let mut rng = test_rng();
    let g1 = G1::rand(&mut rng);
    let g2 = G2::rand(&mut rng);
    let evens = CRange::from_raw(0, 2, 8);
    let vec = |elem: ATyp, n| ATyp::Vec(Box::new(elem), n);

    let accepted: Vec<(V, ATyp)> = vec![
        (V::Scalar(Fr::from(3u64)), ATyp::scalar()),
        (V::Index(3), ATyp::scalar()),
        (V::Index(6), ATyp::fin(evens.clone())),
        (V::g1(g1), ATyp::g1()),
        (V::g1_affine(g1.normalize()), ATyp::g1()),
        (V::g2_affine(g2.normalize()), ATyp::g2()),
        (V::Bool(true), ATyp::bool()),
        (V::vec_scalar(vec![Fr::from(1u64); 3]), ATyp::vec_scalar(3)),
        (
            V::VecIndex(vec![0, 4, 6].into()),
            vec(ATyp::fin(evens.clone()), 3),
        ),
        (V::vec_g1(vec![g1; 2]), ATyp::vec_g1(2)),
        (V::vec_g1_affine(vec![g1.normalize(); 2]), ATyp::vec_g1(2)),
        (V::vec_g2_key(vec![g2.normalize(); 2]), ATyp::vec_g2(2)),
        (
            V::vec_g2_key(vec![g2.normalize(); 3]).ram_ref(&V::VecIndex(vec![0, 1].into())),
            ATyp::vec_g2(2),
        ),
        (
            V::Vec(
                vec![
                    V::vec_scalar(vec![Fr::zero(); 2]),
                    V::vec_scalar(vec![Fr::zero(); 2]),
                ]
                .into(),
            ),
            vec(ATyp::vec_scalar(2), 2),
        ),
        (
            V::Record(Ctx::singleton("x".to_string(), V::g1(g1))),
            ATyp::Record(Ctx::singleton("x".to_string(), ATyp::g1())),
        ),
    ];
    for (value, typ) in &accepted {
        assert!(value.conforms_to(typ), "{value} should be a {typ}");
    }

    let rejected: Vec<(V, ATyp)> = vec![
        (V::g1(g1), ATyp::scalar()),
        (V::Scalar(Fr::from(3u64)), ATyp::fin(evens.clone())),
        (V::Index(3), ATyp::fin(evens.clone())),
        (V::Index(8), ATyp::fin(evens.clone())),
        (V::g2_affine(g2.normalize()), ATyp::g1()),
        (V::vec_scalar(vec![Fr::from(1u64); 3]), ATyp::vec_scalar(4)),
        (V::vec_scalar(vec![Fr::from(1u64); 3]), ATyp::scalar()),
        (V::Scalar(Fr::from(1u64)), ATyp::vec_scalar(1)),
        (
            V::VecIndex(vec![0, 5].into()),
            vec(ATyp::fin(evens.clone()), 2),
        ),
        (V::vec_g1(vec![g1; 2]), ATyp::vec_g2(2)),
        (
            V::vec_g2_key(vec![g2.normalize(); 3]).ram_ref(&V::VecIndex(vec![0, 1].into())),
            ATyp::vec_g2(3),
        ),
        (
            V::Vec(
                vec![
                    V::vec_scalar(vec![Fr::zero(); 2]),
                    V::vec_scalar(vec![Fr::zero(); 3]),
                ]
                .into(),
            ),
            vec(ATyp::vec_scalar(2), 2),
        ),
        (V::Vec(Vec::new().into()), vec(ATyp::scalar(), 1)),
        (
            V::Record(Ctx::singleton("y".to_string(), V::g1(g1))),
            ATyp::Record(Ctx::singleton("x".to_string(), ATyp::g1())),
        ),
    ];
    for (value, typ) in &rejected {
        assert!(!value.conforms_to(typ), "{value} should not be a {typ}");
    }
}

#[test]
fn conforms_to_bounds_a_polynomial_by_its_type() {
    use crate::poly::virtual_polynomial::VirtualPolynomial;
    type V = Value<TestConfig>;
    let fr = |xs: &[u64]| xs.iter().map(|&x| Fr::from(x)).collect::<Vec<_>>();
    let cubic = VirtualPolynomial::univariate(fr(&[1, 2, 3, 4]));
    let m = VirtualPolynomial::dense_mle(2, fr(&[1, 2, 3, 4]));
    let sparse = VirtualPolynomial::sparse_mle(2, vec![(1, Fr::from(2)), (3, Fr::from(4))]);
    let product = &m * &sparse;

    let cases = [
        (cubic.clone(), ATyp::Poly(PolyTyp::Uni { degree: 3 }), true),
        (cubic.clone(), ATyp::Poly(PolyTyp::Uni { degree: 2 }), false),
        (cubic, ATyp::Poly(PolyTyp::Mle { vars: 2 }), false),
        (m.clone(), ATyp::Poly(PolyTyp::Mle { vars: 2 }), true),
        (m.clone(), ATyp::Poly(PolyTyp::Mle { vars: 3 }), false),
        (m.clone(), ATyp::Poly(PolyTyp::Uni { degree: 4 }), false),
        (sparse.clone(), ATyp::Poly(PolyTyp::Mle { vars: 2 }), true),
        // A sum of multilinear polynomials stays multilinear.
        (&m + &sparse, ATyp::Poly(PolyTyp::Mle { vars: 2 }), true),
        (product.clone(), ATyp::Poly(PolyTyp::Mle { vars: 2 }), false),
        // Two 2-variable multilinear factors: degree up to 2 in each variable.
        (
            product.clone(),
            ATyp::Poly(PolyTyp::General { vars: 2, degree: 2 }),
            true,
        ),
        (
            product,
            ATyp::Poly(PolyTyp::General { vars: 2, degree: 1 }),
            false,
        ),
    ];
    for (poly, typ, expected) in cases {
        let value = V::poly(poly);
        assert_eq!(value.conforms_to(&typ), expected, "{value} as {typ}");
    }
}

#[test]
fn mle_constructors_index_the_table_lsb_first() {
    use crate::poly::virtual_polynomial::VirtualPolynomial;
    let fr = |xs: &[u64]| xs.iter().map(|&x| Fr::from(x)).collect::<Vec<_>>();
    let at = |p: &VirtualPolynomial<Fr>, point: &[u64]| p.evaluate(&fr(point)).unwrap();
    let dense = VirtualPolynomial::dense_mle(2, fr(&[1, 2, 3, 4]));
    assert_eq!(at(&dense, &[1, 0]), Fr::from(2));
    assert_eq!(at(&dense, &[0, 1]), Fr::from(3));

    // Index 3 is listed twice: its entries add up.
    let sparse = VirtualPolynomial::sparse_mle(
        2,
        vec![(1, Fr::from(2)), (3, Fr::from(4)), (3, Fr::from(5))],
    );
    assert_eq!(at(&sparse, &[1, 0]), Fr::from(2));
    assert_eq!(at(&sparse, &[1, 1]), Fr::from(9));
    assert_eq!(at(&sparse, &[0, 1]), Fr::zero());
}

#[test]
#[should_panic(expected = "index 4 outside the table of 2^2 entries")]
fn sparse_mle_rejects_an_index_outside_the_table() {
    let _ = PolyVariant::sparse_mle(2, vec![(4, Fr::from(1))]);
}

/// The language's `==` on polynomials compares polynomials, not storage: a dense and a sparse
/// table, or a univariate and a one-variable MLE, holding the same polynomial are equal.
#[test]
fn polynomial_equality_ignores_storage() {
    use crate::poly::virtual_polynomial::VirtualPolynomial;
    type V = Value<TestConfig>;
    let fr = |xs: &[u64]| xs.iter().map(|&x| Fr::from(x)).collect::<Vec<_>>();
    let poly = |p: VirtualPolynomial<Fr>| V::poly(p);
    // 2 + 3x as a dense table, a sparse table and coefficients (with a zero high coefficient).
    let dense = poly(VirtualPolynomial::dense_mle(1, fr(&[2, 5])));
    let sparse = poly(VirtualPolynomial::sparse_mle(
        1,
        vec![(0, Fr::from(2)), (1, Fr::from(5))],
    ));
    let uni = poly(VirtualPolynomial::univariate(fr(&[2, 3, 0, 0])));
    let other = poly(VirtualPolynomial::dense_mle(1, fr(&[2, 6])));
    assert!(V::equ(&dense, &sparse));
    assert!(V::equ(&dense, &uni));
    assert!(V::equ(&uni, &sparse));
    assert!(!V::equ(&dense, &other));
    assert!(!V::equ(&uni, &other));
    // An all-zero table over several variables is the zero polynomial.
    let zero = VirtualPolynomial::dense_mle(2, fr(&[0, 0, 0, 0]));
    assert!(PolyVariant::dense_mle(2, fr(&[0, 0, 0, 0])).is_zero());
    assert!(V::equ(
        &poly(zero),
        &poly(VirtualPolynomial::sparse_mle(2, vec![]))
    ));
}

/// Products of MLE factors in several variables do not normalize, yet equality is always
/// decided: the same products are equal, different ones are compared multiplied out (equal
/// when distributivity makes them so, unequal otherwise), and in one variable they normalize
/// to univariate coefficients.
#[test]
fn polynomial_equality_of_mle_products_is_decided() {
    use crate::poly::virtual_polynomial::VirtualPolynomial;
    let fr = |xs: &[u64]| xs.iter().map(|&x| Fr::from(x)).collect::<Vec<_>>();
    for n in [1, 2, 3] {
        let len = 1 << n;
        let f = VirtualPolynomial::dense_mle(n, fr(&(1..=len as u64).collect::<Vec<_>>()));
        let g = VirtualPolynomial::dense_mle(
            n,
            fr(&(1..=len as u64).map(|x| x * x + 3).collect::<Vec<_>>()),
        );
        assert!(f.poly_mul(&g).same_polynomial(&g.poly_mul(&f)), "n = {n}");
        assert!(!f.poly_mul(&g).same_polynomial(&f.poly_mul(&f)), "n = {n}");
        let distributed = f.poly_mul(&g).poly_add(&f.poly_mul(&f));
        assert!(
            distributed.same_polynomial(&f.poly_mul(&g.poly_add(&f))),
            "n = {n}"
        );
        assert!(
            !distributed.same_polynomial(&f.poly_mul(&g.poly_add(&g))),
            "n = {n}"
        );
    }
}

/// A G1 vector declared as MSM bases multiplies scalars as its plain points do, on a
/// group with a preparation (ArkFrRistretto) and one without (BLS12-381), in either
/// operand order; a slice, arithmetic and the encoding see only the points.
#[test]
fn msm_bases_act_as_their_points() {
    fn check<C: Backend>() {
        use crate::value::value_to_bytes;
        let mut rng = test_rng();
        let points: Vec<G1Affine<C>> = (0..40)
            .map(|_| <C as Backend>::G1::rand(&mut rng).normalize())
            .collect();
        let bases = Value::<C>::vec_g1_key(points.clone());
        let plain = Value::<C>::vec_g1_affine(points.clone());
        for _ in 0..3 {
            let scalars: Vec<C::F> = (0..40).map(|_| C::F::rand(&mut rng)).collect();
            let want = Value::g1(<C as Backend>::G1::msm(&points, &scalars));
            let mut dot = Value::vec_scalar(scalars.clone());
            bases.value_dot(&mut dot);
            assert_eq!(dot, want);
            let mut swapped = bases.clone();
            Value::vec_scalar(scalars).value_dot(&mut swapped);
            assert_eq!(swapped, want);
        }
        let range = Value::VecIndex((2..9).collect());
        let scalars: Vec<C::F> = (0..7).map(|_| C::F::rand(&mut rng)).collect();
        let mut sliced = Value::vec_scalar(scalars.clone());
        bases.ram_ref(&range).value_dot(&mut sliced);
        assert_eq!(
            sliced,
            Value::g1(<C as Backend>::G1::msm(&points[2..9], &scalars))
        );
        assert_eq!(value_to_bytes(&bases), value_to_bytes(&plain));
        let mut sum = plain.clone();
        bases.value_add(&mut sum);
        let mut want = plain.clone();
        plain.value_add(&mut want);
        assert_eq!(sum, want);
    }
    check::<crate::ArkFrRistretto>();
    check::<TestConfig>();
}

/// Asserts the language's equality (`==` in a protocol), which compares polynomials as
/// polynomials; Rust's `==` on values compares a polynomial by identity.
#[track_caller]
fn assert_same<C: crate::Backend>(
    a: impl std::borrow::Borrow<crate::Value<C>>,
    b: impl std::borrow::Borrow<crate::Value<C>>,
) {
    let (a, b) = (a.borrow(), b.borrow());
    assert!(crate::Value::equ(a, b), "{a} != {b}");
}
