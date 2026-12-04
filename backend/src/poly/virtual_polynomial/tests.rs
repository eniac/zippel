use super::*;
use crate::poly::variant::DenseMle;
use crate::poly::variant::DenseUni;
use crate::{ArkBls12_381, Value};
use ark_bls12_381::Fr;
use ark_poly::{DenseUVPolynomial, univariate::DensePolynomial};
use ark_std::test_rng;
use lang::ast::BinOp;
use lang::typ::CRange;

/// A random dense univariate polynomial of degree `d`.
fn rand_uni(d: usize, rng: &mut impl ark_std::rand::Rng) -> DenseUni<Fr> {
    DenseUni::new((0..=d).map(|_| Fr::rand(rng)).collect())
}

/// The sumcheck round polynomial of `vp` in variable `var`, by definition: its sum over the
/// other variables' Boolean assignments at `t = 0..=degree`, interpolated.
fn round_by_definition(vp: &VirtualPolynomial<Fr>, var: usize, degree: usize) -> DenseUni<Fr> {
    let points: Vec<Fr> = (0..=degree).map(|t| Fr::from(t as u64)).collect();
    let evals: Vec<Fr> = points
        .iter()
        .map(|&t| {
            (0..1usize << (vp.num_vars() - 1))
                .map(|tail| {
                    let mut point: Vec<Fr> = (0..vp.num_vars() - 1)
                        .map(|j| Fr::from(((tail >> j) & 1) as u64))
                        .collect();
                    point.insert(var, t);
                    vp.evaluate(&point).unwrap()
                })
                .sum()
        })
        .collect();
    DenseUni::interpolate(&points, &evals).unwrap()
}

/// [`round_by_definition`] in variable 0, as its values at `t = 0..=degree`.
fn round_values_by_definition(vp: &VirtualPolynomial<Fr>, degree: usize) -> Vec<Fr> {
    let round = round_by_definition(vp, 0, degree);
    (0..=degree)
        .map(|t| round.evaluate(&Fr::from(t as u64)))
        .collect()
}

/// The multilinear round sum (evaluation form, one pass over the tails) equals the
/// interpolation oracle for every free variable: shared, sparse (duplicate index) and
/// constant factors, non-unit coefficients, below and above the parallel threshold.
#[test]
fn mle_round_sum_matches_interpolation() {
    let mut rng = test_rng();
    for nv in [3, 11] {
        let mut dense = || {
            VirtualPolynomial::from_poly(PolyVariant::DenseMle(DenseMle::new(
                nv,
                (0..1 << nv).map(|_| Fr::rand(&mut rng)).collect(),
            )))
        };
        let (f, g, h, k) = (dense(), dense(), dense(), dense());
        let mut rng = test_rng();
        let s = VirtualPolynomial::from_poly(PolyVariant::sparse_mle(
            nv,
            vec![
                (0, Fr::from(3u64)),
                (5, Fr::rand(&mut rng)),
                (5, Fr::rand(&mut rng)),
                ((1 << nv) - 1, Fr::rand(&mut rng)),
            ],
        ));
        let vp = f
            .poly_mul(&g)
            .poly_mul(&h)
            .poly_add(&f.poly_mul(&k).poly_mul_scalar(Fr::rand(&mut rng)))
            .poly_add(&s.poly_mul(&g).poly_mul_scalar(-Fr::one()))
            .add_constant(Fr::from(5u64));
        for free in 0..nv {
            // Every factor is an MLE, so the round sum takes the MLE kernel.
            let fast = vp.sum_over_hypercube(free..free + 1).to_univariate();
            assert_eq!(
                fast,
                round_by_definition(&vp, free, 3),
                "nv = {nv}, free = {free}"
            );
        }
    }
}

/// A lone factor normalizes to itself: a mostly-zero dense table stays dense, so the
/// transcript bytes of a polynomial do not depend on its density.
#[test]
fn normalizing_a_lone_factor_keeps_its_encoding() {
    let z = Fr::from(0u64);
    let dense = PolyVariant::dense_mle(2, vec![z, z, z, Fr::from(5u64)]);
    let lone = VirtualPolynomial::from_poly(dense.clone());
    assert_eq!(*lone.normalize().unwrap(), dense);
}

/// Normalizing a sum of multilinear terms and a constant sums them into one table,
/// encoded by the sum's density: `c1·f + c2·g + c3·s + 7` (sparse `s`) is one dense table
/// agreeing with the sum, and a sum of sparse tables stays sparse. Multiplying keeps the
/// terms: one product each.
#[test]
fn normalizing_sums_multilinear_terms_into_one_table() {
    let mut rng = test_rng();
    let nv = 4;
    let mut dense = || {
        PolyVariant::DenseMle(DenseMle::new(
            nv,
            (0..1 << nv).map(|_| Fr::rand(&mut rng)).collect(),
        ))
    };
    let (f, g, h) = (dense(), dense(), dense());
    let sparse = |i: usize, v: u64| {
        PolyVariant::sparse_mle(
            nv,
            vec![(i, Fr::from(v)), (i, Fr::from(v)), (15, Fr::from(1u64))],
        )
    };
    let mut rng = test_rng();
    let (c1, c2, c3) = (Fr::rand(&mut rng), Fr::rand(&mut rng), Fr::rand(&mut rng));
    let vp = |p: &PolyVariant<Fr>| VirtualPolynomial::from_poly(p.clone());
    let sum = vp(&f)
        .poly_mul_scalar(c1)
        .poly_add(&vp(&g).poly_mul_scalar(c2))
        .poly_add(&vp(&sparse(3, 2)).poly_mul_scalar(c3))
        .add_constant(Fr::from(7u64));
    let point: Vec<Fr> = (0..nv).map(|_| Fr::rand(&mut rng)).collect();
    assert_eq!(
        sum.poly_mul(&vp(&h)).evaluate(&point).unwrap(),
        sum.evaluate(&point).unwrap() * h.evaluate(&point).unwrap()
    );
    let table = sum.normalize().unwrap();
    assert!(
        matches!(
            &*table,
            PolyVariant::DenseMle(_) | PolyVariant::SparseMle(_)
        ) && table.num_vars() == nv
    );
    assert_eq!(
        table.evaluate(&point).unwrap(),
        sum.evaluate(&point).unwrap()
    );
    let sparse_sum = vp(&sparse(3, 2)).poly_add(&vp(&sparse(5, 4)));
    let table = sparse_sum.normalize().unwrap();
    assert_eq!(
        table.evaluate(&point).unwrap(),
        sparse_sum.evaluate(&point).unwrap()
    );
}

/// The polynomial of degree below `evals.len()` taking `evals[i]` at `i`.
fn round_from_evals(evals: &[Fr]) -> VirtualPolynomial<Fr> {
    let points: Vec<Fr> = (0..evals.len()).map(|i| Fr::from(i as u64)).collect();
    VirtualPolynomial::univariate(DenseUni::interpolate(&points, evals).unwrap().into_coeffs())
}

/// `Value::eval` picks full evaluation over fixing variables when the point has
/// `num_vars` coordinates, so that must hold exactly when `evaluate` succeeds.
#[test]
fn full_point_agrees_with_evaluate() {
    let mut rng = test_rng();
    let mle = |nv: usize, rng: &mut _| {
        VirtualPolynomial::from_poly(PolyVariant::DenseMle(DenseMle::new(
            nv,
            (0..1 << nv).map(|_| Fr::rand(rng)).collect(),
        )))
    };
    let uni = VirtualPolynomial::from_poly(PolyVariant::DenseUni(rand_uni(3, &mut rng)));
    for poly in [mle(3, &mut rng), mle(1, &mut rng), mle(0, &mut rng), uni] {
        for len in 0..=4 {
            let point: Vec<Fr> = (0..len).map(|_| Fr::rand(&mut rng)).collect();
            assert_eq!(
                poly.num_vars() == len,
                poly.evaluate(&point).is_ok(),
                "len = {len}"
            );
        }
    }
}

/// `sum` sums large products in evaluation form and small ones schoolbook;
/// check both against a direct Σ c·Π P expansion with ark-poly's own mul/add.
#[test]
fn sum_matches_direct_expansion() {
    let mut rng = test_rng();
    for trial in 0..10 {
        let deg = |k: usize| 20 + (trial * 7 + k * 13) % 90;
        let polys: Vec<VirtualPolynomial<Fr>> = (0..5)
            .map(|k| {
                VirtualPolynomial::from_poly(PolyVariant::DenseUni(rand_uni(deg(k), &mut rng)))
            })
            .collect();
        let small = VirtualPolynomial::from_poly(PolyVariant::DenseUni(rand_uni(3, &mut rng)));
        // Two virtual polynomials sharing factor 0, as a reduce(+) sees them.
        // Each polynomial as its products, each a coefficient and its factors.
        type Terms<'a> = Vec<(Fr, Vec<&'a VirtualPolynomial<Fr>>)>;
        let terms: Vec<Terms<'_>> = vec![
            vec![
                (Fr::rand(&mut rng), vec![&polys[0], &polys[0]]), // large square
                (Fr::rand(&mut rng), vec![&polys[1]]),            // linear
                (Fr::rand(&mut rng), vec![]),                     // scalar
            ],
            vec![
                (Fr::rand(&mut rng), vec![&polys[0], &polys[2], &polys[3]]),
                (Fr::rand(&mut rng), vec![&small, &small]), // schoolbook path
                (Fr::rand(&mut rng), vec![&polys[4], &small]),
            ],
        ];
        let mut vps = Vec::new();
        let mut expected = DensePolynomial::<Fr>::from_coefficients_vec(vec![]);
        for vp_terms in &terms {
            let mut vp = VirtualPolynomial::constant(Fr::zero(), 1);
            for (c, factors) in vp_terms {
                let product = factors
                    .iter()
                    .fold(VirtualPolynomial::constant(*c, 1), |acc, f| acc.poly_mul(f));
                vp = vp.poly_add(&product);
                let mut t = DensePolynomial::from_coefficients_vec(vec![*c]);
                for f in factors {
                    let coeffs = f.to_univariate();
                    t = t.naive_mul(&DensePolynomial::from_coefficients_slice(coeffs.coeffs()));
                }
                expected = &expected + &t;
            }
            vps.push(vp);
        }
        let got = VirtualPolynomial::sum(&vps.iter().collect::<Vec<_>>()).to_univariate();
        assert_eq!(got.coeffs(), expected.coeffs.as_slice(), "trial {trial}");
    }
}

#[test]
fn sum_accepts_zero_factor() {
    let product = VirtualPolynomial::<Fr>::univariate(vec![])
        .poly_mul(&VirtualPolynomial::univariate(vec![Fr::one(), Fr::one()]));
    let one = VirtualPolynomial::constant(Fr::one(), 1);
    let sum = VirtualPolynomial::sum(&[&product, &one]).to_univariate();
    for x in [Fr::zero(), Fr::one(), Fr::from(7u64)] {
        assert_eq!(sum.evaluate(&x), Fr::one());
    }
}

// ========== Test Helpers ==========
fn create_vp_from_scalar(val: u64) -> VirtualPolynomial<Fr> {
    VirtualPolynomial::constant(Fr::from(val), 1)
}

fn create_vp_from_poly_univariate(coeffs: Vec<u64>) -> VirtualPolynomial<Fr> {
    let coeffs_fr: Vec<Fr> = coeffs.iter().map(|&c| Fr::from(c)).collect();
    let poly = PolyVariant::DenseUni(DenseUni::new(coeffs_fr));
    VirtualPolynomial::from_poly(poly)
}

fn create_vp_from_mle(evals: Vec<u64>, num_vars: usize) -> VirtualPolynomial<Fr> {
    let evals_fr: Vec<Fr> = evals.iter().map(|&e| Fr::from(e)).collect();
    let mle = PolyVariant::DenseMle(DenseMle::new(num_vars, evals_fr));
    VirtualPolynomial::from_poly(mle)
}

fn assert_vp_eq(a: &VirtualPolynomial<Fr>, b: &VirtualPolynomial<Fr>, msg: &str) {
    // Evaluate at several random points to verify equality
    let mut rng = test_rng();
    for _ in 0..10 {
        let point = Fr::rand(&mut rng);
        let eval_a = a.evaluate(&[point]).unwrap();
        let eval_b = b.evaluate(&[point]).unwrap();
        assert_eq!(
            eval_a, eval_b,
            "{}: evaluation mismatch at point {:?}",
            msg, point
        );
    }
}

fn explicit_round_poly(poly: &VirtualPolynomial<Fr>, num_vars: usize) -> VirtualPolynomial<Fr> {
    let mut round_poly = VirtualPolynomial::constant(Fr::zero(), 1);
    for tail_index in 0..(1usize << (num_vars - 1)) {
        let tail: Vec<Fr> = (0..(num_vars - 1))
            .map(|j| Fr::from(((tail_index >> j) & 1) as u64))
            .collect();
        let selected = poly.restrict(0..1, &tail).unwrap();
        round_poly = round_poly.poly_add(&selected);
    }
    round_poly
}

fn explicit_round_evals(
    poly: &VirtualPolynomial<Fr>,
    num_vars: usize,
    max_degree: usize,
) -> Vec<Fr> {
    let round_poly = explicit_round_poly(poly, num_vars);
    (0..=max_degree)
        .map(|t| round_poly.evaluate(&[Fr::from(t as u64)]).unwrap())
        .collect()
}

fn direct_unit_selected_coeffs(
    product: &VirtualPolynomial<Fr>,
    fixed_tail: &[Fr],
    degree: usize,
) -> Vec<Fr> {
    let points: Vec<Fr> = (0..=degree).map(|i| Fr::from(i as u64)).collect();
    let evals: Vec<Fr> = points
        .iter()
        .map(|t| {
            let mut point = Vec::with_capacity(1 + fixed_tail.len());
            point.push(*t);
            point.extend_from_slice(fixed_tail);
            product.evaluate(&point).unwrap()
        })
        .collect();
    DenseUni::interpolate(&points, &evals)
        .unwrap()
        .into_coeffs()
}

#[test]
fn test_selected_unit_eval_matches_direct_evaluation_for_mle_product() {
    let a = create_vp_from_mle(vec![1, 2, 3, 4], 2);
    let b = create_vp_from_mle(vec![5, 7, 11, 13], 2);
    let product = a.poly_mul(&b);
    let fixed_tail = vec![Fr::from(3u64)];

    let selected = product.restrict(0..1, &fixed_tail).unwrap();

    for t in [0u64, 1, 2, 5] {
        let point = vec![Fr::from(t), fixed_tail[0]];
        let direct = product.evaluate(&point).unwrap();
        let selected_eval = selected.evaluate(&[Fr::from(t)]).unwrap();
        assert_eq!(selected_eval, direct, "selected eval mismatch at t={t}");
    }
}

/// Fixing all but one variable of a product of MLEs keeps its encoding (one-variable MLE
/// factors); its univariate coefficients are those of the restricted product.
#[test]
fn test_selected_unit_eval_of_mle_product_keeps_mle_factors() {
    let a = create_vp_from_mle(vec![1, 2, 3, 4, 5, 6, 7, 8], 3);
    let b = create_vp_from_mle(vec![2, 3, 5, 7, 11, 13, 17, 19], 3);
    let product = a.poly_mul(&b);
    let fixed_tail = vec![Fr::from(3u64), Fr::from(5u64)];

    let Value::Poly(selected) = Value::<ArkBls12_381>::Poly(Arc::new(product.clone()))
        .value_eval_selected(
            &CRange::singleton(0),
            &Value::vec_scalar(fixed_tail.clone()),
        )
    else {
        panic!("unit selected eval should return a polynomial");
    };

    // A product of two one-variable MLE factors: a general polynomial of degree 2.
    assert_eq!(
        Value::<ArkBls12_381>::Poly(selected.clone()).typ(),
        crate::ATyp::vpoly(1, 2)
    );
    let coeffs = selected.to_univariate().into_coeffs();
    assert_eq!(
        coeffs,
        direct_unit_selected_coeffs(&product, &fixed_tail, 2)
    );

    for t in [0u64, 1, 2, 7] {
        let point = vec![Fr::from(t), fixed_tail[0], fixed_tail[1]];
        let direct = product.evaluate(&point).unwrap();
        let selected_eval = selected.evaluate(&[Fr::from(t)]).unwrap();
        assert_eq!(selected_eval, direct, "selected eval mismatch at t={t}");
        assert_eq!(
            DenseUni::new(coeffs.clone()).evaluate(&Fr::from(t)),
            direct,
            "selected coefficients mismatch at t={t}"
        );
    }
}

#[test]
fn test_coef_after_unit_selected_eval_of_mle_product_returns_coefficients() {
    let a = create_vp_from_mle(vec![1, 2, 3, 4, 5, 6, 7, 8], 3);
    let b = create_vp_from_mle(vec![2, 3, 5, 7, 11, 13, 17, 19], 3);
    let product = a.poly_mul(&b);
    let fixed_tail = vec![Fr::from(3u64), Fr::from(5u64)];

    let coeff_value = Value::<ArkBls12_381>::Poly(Arc::new(product.clone())).value_eval_selected(
        &CRange::singleton(0),
        &Value::vec_scalar(fixed_tail.clone()),
    );
    // A product of MLEs (`General<1, 2>`) has no `coef`; its coefficients are its univariate
    // form.
    let Value::Poly(selected) = coeff_value else {
        panic!("a selected evaluation of a polynomial is a polynomial");
    };
    let coeffs = selected.to_univariate().into_coeffs();
    assert_eq!(
        coeffs,
        direct_unit_selected_coeffs(&product, &fixed_tail, 2)
    );

    for t in [0u64, 1, 2, 7] {
        let point = vec![Fr::from(t), fixed_tail[0], fixed_tail[1]];
        let direct = product.evaluate(&point).unwrap();
        assert_eq!(
            DenseUni::new(coeffs.clone()).evaluate(&Fr::from(t)),
            direct,
            "coef-selected polynomial mismatch at t={t}"
        );
    }
}

#[test]
fn test_fft_after_unit_selected_eval_of_mle_product_returns_evaluations() {
    let a = create_vp_from_mle(vec![1, 2, 3, 4, 5, 6, 7, 8], 3);
    let b = create_vp_from_mle(vec![2, 3, 5, 7, 11, 13, 17, 19], 3);
    let product = a.poly_mul(&b);
    let fixed_tail = vec![Fr::from(3u64), Fr::from(5u64)];

    let selected_value = Value::<ArkBls12_381>::Poly(Arc::new(product.clone()))
        .value_eval_selected(
            &CRange::singleton(0),
            &Value::vec_scalar(fixed_tail.clone()),
        );

    // `Uni(3)`: an FFT domain of 4, a power of two as typing requires.
    let mut expected_fft = direct_unit_selected_coeffs(&product, &fixed_tail, 2);
    expected_fft.resize(4, Fr::from(0u64));
    Fr::fft(&mut expected_fft);

    let fft_value = selected_value.value_fft(&crate::ATyp::uni(3));
    let Value::VecScalar(actual_fft) = fft_value else {
        panic!("fft after unit selected eval should return VecScalar evaluations");
    };
    assert_eq!(actual_fft.len(), expected_fft.len());
    assert_eq!(actual_fft, expected_fft);
}

#[test]
fn test_reduce_of_boolean_selected_mle_products_collapses_to_dense_univariate() {
    let a = create_vp_from_mle(vec![1, 2, 3, 4, 5, 6, 7, 8], 3);
    let b = create_vp_from_mle(vec![2, 3, 5, 7, 11, 13, 17, 19], 3);
    let product = a.poly_mul(&b);

    let selected_terms = (0..4usize)
        .map(|tail_index| {
            let tail: Vec<Fr> = (0..2)
                .map(|j| Fr::from(((tail_index >> j) & 1) as u64))
                .collect();
            Value::<ArkBls12_381>::Poly(Arc::new(product.restrict(0..1, &tail).unwrap()))
        })
        .collect::<Vec<_>>();

    let reduced = Value::<ArkBls12_381>::Vec(selected_terms.into())
        .value_reduce(BinOp::Add)
        .unwrap();
    let Value::Poly(round_poly) = reduced else {
        panic!("expected reduced polynomial");
    };

    // The sum collapses to univariate coefficients.
    assert_eq!(
        Value::<ArkBls12_381>::Poly(round_poly.clone()).typ(),
        crate::ATyp::uni(2)
    );

    let expected = explicit_round_evals(&product, 3, 2);
    let actual = (0..=2)
        .map(|t| round_poly.evaluate(&[Fr::from(t as u64)]).unwrap())
        .collect::<Vec<_>>();
    assert_eq!(actual, expected);
}

#[test]
fn test_prefix_eval_fixes_mle_product_factorwise() {
    let a = create_vp_from_mle(vec![1, 2, 3, 4, 5, 6, 7, 8], 3);
    let b = create_vp_from_mle(vec![2, 3, 5, 7, 11, 13, 17, 19], 3);
    let product = a.poly_mul(&b);
    let r0 = Fr::from(5u64);
    let residual = product.restrict(1..3, &[r0]).unwrap();

    for (x1, x2) in [(0u64, 0u64), (1, 0), (0, 1), (3, 4)] {
        let direct = product.evaluate(&[r0, Fr::from(x1), Fr::from(x2)]).unwrap();
        let residual_eval = residual.evaluate(&[Fr::from(x1), Fr::from(x2)]).unwrap();
        assert_eq!(
            residual_eval, direct,
            "prefix residual mismatch at ({x1}, {x2})"
        );
    }
}

#[test]
fn test_prefix_eval_leaves_a_one_variable_product() {
    let a = create_vp_from_mle(vec![1, 2, 3, 4, 5, 6, 7, 8], 3);
    let b = create_vp_from_mle(vec![2, 3, 5, 7, 11, 13, 17, 19], 3);
    let product = a.poly_mul(&b);
    let r0 = Fr::from(5u64);
    let r1 = Fr::from(7u64);
    let residual = product.restrict(2..3, &[r0, r1]).unwrap();
    assert_eq!(residual.num_vars(), 1);

    for t in [0u64, 1, 6] {
        let direct = product.evaluate(&[r0, r1, Fr::from(t)]).unwrap();
        let residual_eval = residual.evaluate(&[Fr::from(t)]).unwrap();
        assert_eq!(residual_eval, direct, "univariate residual mismatch at {t}");
    }
}

#[test]
fn test_repeated_prefix_eval_matches_direct_for_deep_mle_product() {
    let base = create_vp_from_mle((1..=256).collect(), 8);
    let mut product = base.clone();
    for _ in 1..6 {
        product = product.poly_mul(&base);
    }

    let prefix: Vec<Fr> = (2u64..=7).map(Fr::from).collect();
    let mut residual = product.clone();
    for r in &prefix {
        residual = residual.restrict(1..residual.num_vars(), &[*r]).unwrap();
    }

    for (x6, x7) in [(0u64, 0u64), (1, 0), (0, 1), (3, 5)] {
        let mut full_point = prefix.clone();
        full_point.push(Fr::from(x6));
        full_point.push(Fr::from(x7));
        let direct = product.evaluate(&full_point).unwrap();
        let residual_eval = residual.evaluate(&[Fr::from(x6), Fr::from(x7)]).unwrap();
        assert_eq!(
            residual_eval, direct,
            "deep repeated prefix residual mismatch at ({x6}, {x7})"
        );
    }
}

#[test]
fn test_deep_explicit_final_round_consistency() {
    let base = create_vp_from_mle((1..=256).collect(), 8);
    let mut product = base.clone();
    for _ in 1..6 {
        product = product.poly_mul(&base);
    }

    let mut rng = test_rng();
    let prefix: Vec<Fr> = (0..6).map(|_| Fr::rand(&mut rng)).collect();
    let mut curr_poly = product.clone();
    for r in &prefix {
        curr_poly = curr_poly.restrict(1..curr_poly.num_vars(), &[*r]).unwrap();
    }

    let round_poly = explicit_round_poly(&curr_poly, 2);
    let final_challenge = Fr::rand(&mut rng);
    let prev_eval = round_poly.evaluate(&[final_challenge]).unwrap();
    let final_poly = curr_poly.restrict(1..2, &[final_challenge]).unwrap();
    let ev0 = final_poly.evaluate(&[Fr::from(0u64)]).unwrap();
    let ev1 = final_poly.evaluate(&[Fr::from(1u64)]).unwrap();
    assert_eq!(prev_eval, ev0 + ev1);
}

#[test]
fn test_explicit_round_eval_matches_definition_for_small_product() {
    let a = create_vp_from_mle(vec![1, 2, 3, 4, 5, 6, 7, 8], 3);
    let b = create_vp_from_mle(vec![2, 3, 5, 7, 11, 13, 17, 19], 3);
    let product = a.poly_mul(&b);
    let max_degree = 2;

    let explicit_round0 = explicit_round_evals(&product, 3, max_degree);
    assert_eq!(
        explicit_round0,
        round_values_by_definition(&product, max_degree)
    );

    let residual = product
        .restrict(1..product.num_vars(), &[Fr::from(5u64)])
        .unwrap();
    let explicit_round1 = explicit_round_evals(&residual, 2, max_degree);
    assert_eq!(
        explicit_round1,
        round_values_by_definition(&residual, max_degree)
    );
}

#[test]
fn test_explicit_round_eval_matches_definition_for_degree10_product() {
    let num_vars = 8;
    let max_degree = 10;
    let mut rng = test_rng();
    let evals: Vec<Fr> = (0..(1usize << num_vars))
        .map(|_| Fr::rand(&mut rng))
        .collect();
    let base = VirtualPolynomial::from_poly(PolyVariant::DenseMle(DenseMle::new(num_vars, evals)));
    let mut product = base.clone();
    for _ in 1..max_degree {
        product = product.poly_mul(&base);
    }

    let explicit_round0 = explicit_round_evals(&product, num_vars, max_degree);
    let reduced_terms = (0..(1usize << (num_vars - 1)))
        .map(|tail_index| {
            let tail: Vec<Fr> = (0..(num_vars - 1))
                .map(|j| Fr::from(((tail_index >> j) & 1) as u64))
                .collect();
            Value::<ArkBls12_381>::Poly(Arc::new(product.restrict(0..1, &tail).unwrap()))
        })
        .collect::<Vec<_>>();
    let reduced_round0 = match Value::<ArkBls12_381>::Vec(reduced_terms.into())
        .value_reduce(BinOp::Add)
        .unwrap()
    {
        Value::Poly(poly) => (0..=max_degree)
            .map(|t| poly.evaluate(&[Fr::from(t as u64)]).unwrap())
            .collect::<Vec<_>>(),
        other => panic!("expected reduced polynomial, got {other}"),
    };
    assert_eq!(explicit_round0, reduced_round0);
    assert_eq!(
        explicit_round0,
        round_values_by_definition(&product, max_degree)
    );

    let residual = product
        .restrict(1..product.num_vars(), &[Fr::from(5u64)])
        .unwrap();
    let explicit_round1 = explicit_round_evals(&residual, num_vars - 1, max_degree);
    assert_eq!(
        explicit_round1,
        round_values_by_definition(&residual, max_degree)
    );
}

#[test]
fn test_explicit_sumcheck_round_chain_consistency_degree6_num_vars8() {
    let num_vars = 8;
    let max_degree = 6;
    let mut rng = test_rng();
    let evals: Vec<Fr> = (0..(1usize << num_vars))
        .map(|_| Fr::rand(&mut rng))
        .collect();
    let base = VirtualPolynomial::from_poly(PolyVariant::DenseMle(DenseMle::new(num_vars, evals)));
    let mut curr_poly = base.clone();
    for _ in 1..max_degree {
        curr_poly = curr_poly.poly_mul(&base);
    }

    let mut prev_eval: Option<Fr> = None;
    let mut current_vars = num_vars;
    for round in 0..num_vars {
        let evs = if current_vars == 1 {
            (0..=max_degree)
                .map(|t| curr_poly.evaluate(&[Fr::from(t as u64)]).unwrap())
                .collect::<Vec<_>>()
        } else {
            explicit_round_evals(&curr_poly, current_vars, max_degree)
        };
        if let Some(prev) = prev_eval {
            assert_eq!(
                prev,
                evs[0] + evs[1],
                "sumcheck consistency failed at round {round}"
            );
        }
        let g = round_from_evals(&evs);
        let challenge = Fr::from((round + 5) as u64);
        prev_eval = Some(g.evaluate(&[challenge]).unwrap());
        if current_vars > 1 {
            curr_poly = curr_poly.restrict(1..current_vars, &[challenge]).unwrap();
            current_vars -= 1;
        }
    }
}

#[test]
fn test_selected_wide_eval_matches_direct_evaluation_for_dense_mle() {
    let p = create_vp_from_mle((1u64..=16).collect(), 4);
    let fixed = vec![Fr::from(5u64), Fr::from(7u64)]; // variables 0 and 3
    let selected = p.restrict(1..3, &fixed).unwrap();

    assert_eq!(selected.num_vars(), 2);
    for (x1, x2) in [(0u64, 0u64), (1, 0), (0, 1), (2, 3)] {
        let direct = p
            .evaluate(&[fixed[0], Fr::from(x1), Fr::from(x2), fixed[1]])
            .unwrap();
        let selected_eval = selected.evaluate(&[Fr::from(x1), Fr::from(x2)]).unwrap();
        assert_eq!(
            selected_eval, direct,
            "wide selected eval mismatch at ({x1}, {x2})"
        );
    }
}

#[test]
fn test_selected_eval_typed_zero_preserves_output_arity() {
    let zero = VirtualPolynomial::<Fr>::constant(Fr::zero(), 3);
    let selected = zero
        .restrict(0..1, &[Fr::from(2u64), Fr::from(3u64)])
        .unwrap();

    assert_eq!(selected.num_vars(), 1);
    assert_eq!(
        selected.evaluate(&[Fr::from(11u64)]).unwrap(),
        Fr::from(0u64)
    );
}

#[test]
fn selected_eval_unit_zero_preserves_declared_degree_slots() {
    let degree = 7usize;
    let zero = VirtualPolynomial::<Fr>::constant(Fr::zero(), 3);
    let selected_value = Value::<ArkBls12_381>::Poly(Arc::new(zero)).value_eval_selected(
        &CRange::singleton(0),
        &Value::vec_scalar(vec![Fr::from(2u64), Fr::from(3u64)]),
    );

    let typ = crate::ATyp::uni(degree);
    let Value::VecScalar(coeffs) = selected_value.value_coef(&typ) else {
        panic!("coef after unit selected zero should return VecScalar");
    };
    assert_eq!(coeffs.len(), degree + 1);
    assert!(coeffs.iter().all(|c| c.is_zero()));

    let Value::VecScalar(evals) = selected_value.value_fft(&typ) else {
        panic!("fft after unit selected zero should return VecScalar");
    };
    assert_eq!(evals.len(), degree + 1);
    assert!(evals.iter().all(|v| v.is_zero()));
}

#[test]
fn selected_eval_unit_constant_preserves_declared_degree_slots() {
    let degree = 7usize;
    let scalar = Fr::from(9u64);
    let constant = VirtualPolynomial::<Fr>::constant(scalar, 3);
    let selected_value = Value::<ArkBls12_381>::Poly(Arc::new(constant)).value_eval_selected(
        &CRange::singleton(0),
        &Value::vec_scalar(vec![Fr::from(2u64), Fr::from(3u64)]),
    );

    let typ = crate::ATyp::uni(degree);
    let Value::VecScalar(coeffs) = selected_value.value_coef(&typ) else {
        panic!("coef after unit selected constant should return VecScalar");
    };
    assert_eq!(coeffs.len(), degree + 1);
    assert_eq!(coeffs[0], scalar);
    assert!(coeffs[1..].iter().all(|c| c.is_zero()));

    let Value::VecScalar(evals) = selected_value.value_fft(&typ) else {
        panic!("fft after unit selected constant should return VecScalar");
    };
    assert_eq!(evals.len(), degree + 1);
    assert!(evals.iter().all(|v| *v == scalar));
}

#[test]
fn test_selected_eval_typed_constant_wide_range_preserves_output_arity() {
    let constant = VirtualPolynomial::<Fr>::constant(Fr::from(9u64), 4);
    let selected = constant
        .restrict(1..3, &[Fr::from(2u64), Fr::from(5u64)])
        .unwrap();

    assert_eq!(selected.num_vars(), 2);
    assert_eq!(
        selected
            .evaluate(&[Fr::from(7u64), Fr::from(11u64)])
            .unwrap(),
        Fr::from(9u64)
    );
}

// ========== Ring Axiom Tests: Addition ==========

#[test]
fn test_addition_associativity() {
    let a = create_vp_from_poly_univariate(vec![1, 2, 3]); // 1 + 2x + 3x^2
    let b = create_vp_from_poly_univariate(vec![4, 5]); // 4 + 5x
    let c = create_vp_from_scalar(7);

    let left = a.poly_add(&b.poly_add(&c));
    let right = a.poly_add(&b).poly_add(&c);

    assert_vp_eq(&left, &right, "Addition associativity: (a+b)+c = a+(b+c)");
}

#[test]
fn test_addition_commutativity() {
    let a = create_vp_from_poly_univariate(vec![1, 2, 3]);
    let b = create_vp_from_poly_univariate(vec![4, 5]);

    let left = a.poly_add(&b);
    let right = b.poly_add(&a);

    assert_vp_eq(&left, &right, "Addition commutativity: a+b = b+a");
}

#[test]
fn test_addition_identity() {
    let a = create_vp_from_poly_univariate(vec![1, 2, 3]);
    let zero = VirtualPolynomial::constant(Fr::zero(), 1); // Zero polynomial

    let result = a.poly_add(&zero);

    assert_vp_eq(&result, &a, "Addition identity: a+0 = a");
}

#[test]
fn test_addition_inverse() {
    let a = create_vp_from_poly_univariate(vec![1, 2, 3]);
    let zero = VirtualPolynomial::constant(Fr::zero(), 1);

    let neg_a = a.poly_mul_scalar(-Fr::one());
    let result = a.poly_add(&neg_a);

    assert_vp_eq(&result, &zero, "Addition inverse: a+(-a) = 0");
}

#[test]
fn test_scalar_addition() {
    let a = create_vp_from_poly_univariate(vec![1, 2, 3]);
    let scalar = Fr::from(5u64);

    let result = a.add_constant(scalar);
    let expected = create_vp_from_poly_univariate(vec![6, 2, 3]); // (1+5) + 2x + 3x^2

    assert_vp_eq(&result, &expected, "Scalar addition");
}

// ========== Ring Axiom Tests: Multiplication ==========

#[test]
fn test_multiplication_associativity() {
    let a = create_vp_from_poly_univariate(vec![1, 2]); // 1 + 2x
    let b = create_vp_from_poly_univariate(vec![3, 4]); // 3 + 4x
    let c = create_vp_from_scalar(5);

    let left = a.poly_mul(&b.poly_mul(&c));
    let right = a.poly_mul(&b).poly_mul(&c);

    assert_vp_eq(
        &left,
        &right,
        "Multiplication associativity: (a*b)*c = a*(b*c)",
    );
}

#[test]
fn test_multiplication_identity() {
    let a = create_vp_from_poly_univariate(vec![1, 2, 3]);
    let one = create_vp_from_scalar(1);

    let result = a.poly_mul(&one);

    assert_vp_eq(&result, &a, "Multiplication identity: a*1 = a");
}

#[test]
fn test_multiplication_zero() {
    let a = create_vp_from_poly_univariate(vec![1, 2, 3]);
    let zero = VirtualPolynomial::constant(Fr::zero(), 1);

    let result = a.poly_mul(&zero);

    assert_vp_eq(&result, &zero, "Multiplication by zero: a*0 = 0");
}

#[test]
fn test_scalar_multiplication() {
    let a = create_vp_from_poly_univariate(vec![1, 2, 3]);
    let scalar = Fr::from(5u64);

    let result = a.poly_mul_scalar(scalar);
    let expected = create_vp_from_poly_univariate(vec![5, 10, 15]);

    assert_vp_eq(&result, &expected, "Scalar multiplication");
}

// ========== Ring Axiom Tests: Distributivity ==========

#[test]
fn test_left_distributivity() {
    let a = create_vp_from_poly_univariate(vec![1, 2]);
    let b = create_vp_from_poly_univariate(vec![3, 4]);
    let c = create_vp_from_scalar(5);

    // a * (b + c)
    let left = a.poly_mul(&b.poly_add(&c));

    // a*b + a*c
    let right = a.poly_mul(&b).poly_add(&a.poly_mul(&c));

    assert_vp_eq(&left, &right, "Left distributivity: a*(b+c) = a*b + a*c");
}

#[test]
fn test_right_distributivity() {
    let a = create_vp_from_poly_univariate(vec![1, 2]);
    let b = create_vp_from_poly_univariate(vec![3, 4]);
    let c = create_vp_from_scalar(5);

    // (a + b) * c
    let left = a.poly_add(&b).poly_mul(&c);

    // a*c + b*c
    let right = a.poly_mul(&c).poly_add(&b.poly_mul(&c));

    assert_vp_eq(&left, &right, "Right distributivity: (a+b)*c = a*c + b*c");
}

// ========== Subtraction Tests ==========

#[test]
fn test_subtraction_as_inverse() {
    let a = create_vp_from_poly_univariate(vec![1, 2, 3]);
    let b = create_vp_from_poly_univariate(vec![4, 5]);

    let sub_result = a.poly_sub(&b);

    let neg_b = b.poly_mul_scalar(-Fr::one());
    let add_neg_result = a.poly_add(&neg_b);

    assert_vp_eq(
        &sub_result,
        &add_neg_result,
        "Subtraction as inverse: a-b = a+(-b)",
    );
}

#[test]
fn test_scalar_subtraction() {
    let a = create_vp_from_poly_univariate(vec![10, 2, 3]);
    let scalar = Fr::from(5u64);

    let result = a.add_constant(-scalar);
    let expected = create_vp_from_poly_univariate(vec![5, 2, 3]); // (10-5) + 2x + 3x^2

    assert_vp_eq(&result, &expected, "Scalar subtraction");
}

// ========== Division Refusal Tests ==========

// ========== Checked Vector Evaluation Tests ==========

// ========== Virtual Polynomial Specific Tests ==========

#[test]
fn test_product_representation() {
    // Create a virtual polynomial as a product: (1 + 2x) * (3 + 4x)
    let poly1 = PolyVariant::DenseUni(DenseUni::new(vec![Fr::from(1u64), Fr::from(2u64)]));
    let poly2 = PolyVariant::DenseUni(DenseUni::new(vec![Fr::from(3u64), Fr::from(4u64)]));

    let vp = VirtualPolynomial::from_poly(poly1).poly_mul(&VirtualPolynomial::from_poly(poly2));

    // Expected: 3 + 10x + 8x^2
    let expected = create_vp_from_poly_univariate(vec![3, 10, 8]);

    assert_vp_eq(&vp, &expected, "Product representation");
}

#[test]
fn test_normalize_simple() {
    let a = create_vp_from_poly_univariate(vec![1, 2, 3]);

    // Normalize should give back the same polynomial
    let normalized = a.normalize().unwrap();
    let expected = PolyVariant::DenseUni(DenseUni::new(vec![
        Fr::from(1u64),
        Fr::from(2u64),
        Fr::from(3u64),
    ]));

    assert_eq!(*normalized, expected, "Normalize simple polynomial");
}

#[test]
fn test_normalize_product() {
    // (1 + 2x) * (3 + 4x) = 3 + 10x + 8x^2
    let poly1 = PolyVariant::DenseUni(DenseUni::new(vec![Fr::from(1u64), Fr::from(2u64)]));
    let poly2 = PolyVariant::DenseUni(DenseUni::new(vec![Fr::from(3u64), Fr::from(4u64)]));

    let vp = VirtualPolynomial::from_poly(poly1).poly_mul(&VirtualPolynomial::from_poly(poly2));

    let normalized = vp.normalize().unwrap();

    // Check the result evaluates correctly
    let point = Fr::from(5u64);
    let eval = normalized.evaluate(&[point]).unwrap();

    // (1 + 2*5) * (3 + 4*5) = 11 * 23 = 253
    assert_eq!(eval, Fr::from(253u64), "Normalize product evaluation");
}

#[test]
fn test_mul_by_poly_and_scalar() {
    let poly1 = PolyVariant::DenseUni(DenseUni::new(vec![Fr::from(1u64), Fr::from(2u64)]));
    let poly2 = PolyVariant::DenseUni(DenseUni::new(vec![Fr::from(3u64), Fr::from(4u64)]));

    let vp = VirtualPolynomial::from_poly(poly1)
        .poly_mul(&VirtualPolynomial::from_poly(poly2))
        .poly_mul_scalar(Fr::from(2u64));

    // Should be 2 * (1 + 2x) * (3 + 4x) = 2 * (3 + 10x + 8x^2) = 6 + 20x + 16x^2
    let expected = create_vp_from_poly_univariate(vec![6, 20, 16]);

    assert_vp_eq(&vp, &expected, "mul_by_poly");
}

// ========== MLE Tests ==========

#[test]
fn test_mle_addition() {
    let a = create_vp_from_mle(vec![1, 2, 3, 4], 2); // 2-var MLE
    let b = create_vp_from_mle(vec![5, 6, 7, 8], 2);

    let result = a.poly_add(&b);
    let expected = create_vp_from_mle(vec![6, 8, 10, 12], 2);

    // Compare by evaluating at random points
    let mut rng = test_rng();
    for _ in 0..10 {
        let point = vec![Fr::rand(&mut rng), Fr::rand(&mut rng)];
        let eval_result = result.evaluate(&point).unwrap();
        let eval_expected = expected.evaluate(&point).unwrap();
        assert_eq!(eval_result, eval_expected, "MLE addition mismatch");
    }
}

#[test]
fn test_zero_polynomial() {
    let zero = VirtualPolynomial::<Fr>::constant(Fr::zero(), 1);

    assert!(zero.is_zero(), "Zero polynomial should report is_zero");

    let point = Fr::from(42u64);
    assert_eq!(
        zero.evaluate(&[point]).unwrap(),
        Fr::zero(),
        "Zero polynomial evaluates to zero"
    );
}

/// A one-variable sum is univariate only when every factor is: a univariate factor beside a
/// one-variable MLE makes a general polynomial (as typing and `conforms_to` read it).
#[test]
fn a_univariate_beside_an_mle_is_general() {
    let uni = VirtualPolynomial::univariate(vec![Fr::from(1u64), Fr::from(2u64)]);
    let mle = create_vp_from_mle(vec![3, 5], 1);
    for p in [uni.poly_add(&mle), mle.poly_add(&uni)] {
        assert_eq!(
            Value::<ArkBls12_381>::Poly(std::sync::Arc::new(p.clone())).typ(),
            crate::ATyp::vpoly(1, 1)
        );
        assert!(!p.conforms_to(&crate::ATyp::uni(1)));
    }
    assert_eq!(
        Value::<ArkBls12_381>::Poly(std::sync::Arc::new(uni.clone())).typ(),
        crate::ATyp::uni(1)
    );
}

/// The round sum of a sum of tables (dense, sparse, scaled, plus a constant) equals the
/// definition in every variable, as a one-variable multilinear extension.
#[test]
fn round_sum_of_tables_matches_definition() {
    let mut rng = test_rng();
    let nv = 4;
    let dense =
        VirtualPolynomial::dense_mle(nv, (0..1 << nv).map(|_| Fr::rand(&mut rng)).collect());
    let sparse =
        VirtualPolynomial::sparse_mle(nv, vec![(3, Fr::rand(&mut rng)), (12, Fr::rand(&mut rng))]);
    let sum = dense
        .poly_mul_scalar(Fr::rand(&mut rng))
        .poly_add(&sparse)
        .add_constant(Fr::from(7u64));
    for var in 0..nv {
        let round = sum.sum_over_hypercube(var..var + 1);
        assert_eq!(
            round.to_univariate(),
            round_by_definition(&sum, var, 1),
            "var {var}"
        );
        assert!(round.conforms_to(&crate::ATyp::mle(1)), "var {var}");
    }
}

/// Summing over the variables outside any range `keep` (none, some, all) equals the
/// definition, the sum over every Boolean assignment `b` of the polynomial at the kept point
/// `x` and `b`: for a constant, a sum of tables, products of tables, and a mix with a
/// multivariate factor.
#[test]
fn sum_over_hypercube_matches_definition_for_every_range() {
    use crate::poly::variant::{Multivariate, Term};
    let mut rng = test_rng();
    let nv = 4;
    let mut table =
        || VirtualPolynomial::dense_mle(nv, (0..1 << nv).map(|_| Fr::rand(&mut rng)).collect());
    let (a, b) = (table(), table());
    let sparse = VirtualPolynomial::sparse_mle(nv, vec![(3, Fr::from(5u64)), (12, Fr::from(9u64))]);
    let monomials =
        VirtualPolynomial::from_poly(PolyVariant::SparseMultivariate(Multivariate::new(
            nv,
            vec![
                (Fr::from(2u64), Term::new(vec![(0, 2), (3, 1)])),
                (Fr::from(1u64), Term::new(vec![])),
            ],
        )));
    let polys = [
        ("constant", VirtualPolynomial::constant(Fr::from(7u64), nv)),
        (
            "sum of tables",
            a.poly_add(&sparse.poly_mul_scalar(Fr::from(3u64)))
                .add_constant(Fr::from(2u64)),
        ),
        (
            "products of tables",
            a.poly_mul(&b).poly_add(&sparse.poly_mul(&a)),
        ),
        ("mixed", monomials.poly_add(&a)),
    ];
    let x: Vec<Fr> = (0..nv).map(|_| Fr::rand(&mut rng)).collect();
    for (name, p) in &polys {
        for start in 0..=nv {
            for end in start..=nv {
                let kept = end - start;
                let sum = p.sum_over_hypercube(start..end);
                assert_eq!(sum.num_vars(), kept, "{name} {start}..{end}");
                let expected: Fr = (0..1usize << (nv - kept))
                    .map(|tail| {
                        let bit = |j: usize| Fr::from(((tail >> j) & 1) as u64);
                        let point: Vec<Fr> = (0..nv)
                            .map(|v| match v {
                                v if v < start => bit(v),
                                v if v < end => x[v - start],
                                v => bit(v - kept),
                            })
                            .collect();
                        p.evaluate(&point).unwrap()
                    })
                    .sum();
                assert_eq!(
                    sum.evaluate(&x[..kept]).unwrap(),
                    expected,
                    "{name} {start}..{end}"
                );
            }
        }
    }
}
