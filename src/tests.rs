use super::*;
use backend::ArkBls12_381;
use lang::{
    ast::ParsedModule,
    id::{Tid, Vid},
};
use runtime::RuntimeError;
use share::Ctx;
use std::collections::HashMap;

/// Inputs by argument name, as the tests pass them.
type TestInputs = HashMap<&'static str, Value<ArkBls12_381>>;

/// A verifier for a protocol whose prover sends a vector of `N = 4`
/// scalars and then a group element, with an honest proof.
fn shapes_protocol() -> (
    CompiledProver<ArkBls12_381>,
    CompiledVerifier<ArkBls12_381>,
    TestInputs,
    Vec<Value<ArkBls12_381>>,
) {
    type F = <ArkBls12_381 as Backend>::F;
    let src = r"
proto shapes<G: Group, F: Scalar<G>, N: Size>(witness v: [F; N], vkey g: G) where 1 == 1 {
    a <- v;
    b <- g * a[0];
    verify(b == g * a[0])
}
";
    let temp_dir = tempfile::tempdir().unwrap();
    let file_path = temp_dir.path().join("shapes.zippel");
    std::fs::write(&file_path, src).unwrap();
    let source = ParsedSource::load(file_path).expect("parse protocol");
    let mut sizes = Ctx::new();
    sizes.insert(&Tid::new("N"), &4);
    let protocol: CompiledProtocol<ArkBls12_381> = source
        .compile(&sizes, CompileOptions::default())
        .expect("compile protocol");
    let mut inputs = HashMap::new();
    inputs.insert("v", Value::vec_scalar((1..=4).map(F::from).collect()));
    inputs.insert("g", Value::g1(<ArkBls12_381 as Backend>::G1::default()));
    let prover = protocol.project_prover();
    let verifier = protocol.project_verifier().expect("project verifier");
    drop(protocol);
    let proof = prover.prove(inputs.clone()).expect("run_prover failed");
    (prover, verifier, inputs, proof)
}

#[test]
fn the_verifier_accepts_an_honest_proof_of_each_shape() {
    let (_, verifier, inputs, proof) = shapes_protocol();
    assert_eq!(proof.len(), 2);
    let passed = verifier.verify(proof, inputs).expect("run_verifier failed");
    assert!(passed);
}

#[test]
fn the_verifier_rejects_a_proof_with_extra_or_missing_elements() {
    let (_, verifier, inputs, proof) = shapes_protocol();
    let mut longer = proof.clone();
    longer.push(proof[1].clone());
    for (tampered, found) in [(longer, 3), (proof[..1].to_vec(), 1), (Vec::new(), 0)] {
        match verifier.verify(tampered, inputs.clone()) {
            Err(RuntimeError::ProofLength {
                expected: 2,
                found: f,
            }) => assert_eq!(f, found),
            other => panic!("a proof of {found} elements gave {other:?}"),
        }
    }
}

#[test]
fn the_verifier_rejects_proof_elements_of_the_wrong_shape() {
    type F = <ArkBls12_381 as Backend>::F;
    let (_, verifier, inputs, proof) = shapes_protocol();
    let short = Value::vec_scalar(vec![F::from(1u64); 3]);
    let scalar = Value::Scalar(F::from(1u64));
    for (index, wrong) in [
        (0, short),
        (0, proof[1].clone()),
        (1, scalar),
        (1, proof[0].clone()),
    ] {
        let mut tampered = proof.clone();
        tampered[index] = wrong;
        match verifier.verify(tampered, inputs.clone()) {
            Err(RuntimeError::MalformedProof { index: i, .. }) => assert_eq!(i, index),
            other => panic!("element {index} replaced gave {other:?}"),
        }
    }
}

#[test]
fn the_prover_rejects_inputs_of_the_wrong_shape() {
    type F = <ArkBls12_381 as Backend>::F;
    let (prover, _, inputs, _) = shapes_protocol();
    // `v: [F; 4]` (witness) one short, and `g: G` (instance) a scalar.
    for (name, wrong) in [
        ("v", Value::vec_scalar(vec![F::from(1u64); 3])),
        ("g", Value::Scalar(F::from(1u64))),
    ] {
        let mut tampered = inputs.clone();
        tampered.insert(name, wrong);
        match prover.prove(tampered) {
            Err(RuntimeError::MalformedInput { name: n, .. }) => assert_eq!(n, name),
            other => panic!("input `{name}` replaced gave {other:?}"),
        }
    }
}

#[test]
fn the_verifier_rejects_instance_inputs_of_the_wrong_shape() {
    type F = <ArkBls12_381 as Backend>::F;
    let (_, verifier, mut inputs, proof) = shapes_protocol();
    inputs.insert("g", Value::Scalar(F::from(1u64)));
    match verifier.verify(proof, inputs) {
        Err(RuntimeError::MalformedInput { name, .. }) => assert_eq!(name, "g"),
        other => panic!("instance `g` replaced gave {other:?}"),
    }
}

/// Runtime test: protocol with two verify statements, both passing.
/// Compile, run prover, run verifier, check that verification passes.
#[test]
fn test_runtime_multiple_verify_positive() {
    let src = r"
proto eq_proof<F: Field>(witness a: F, witness b: F) where a == b {
    let r = random<F>;
    x <- a * r;
    y <- b * r;
    verify(x == x);
    verify(x == y)
}
";
    let temp_dir = tempfile::tempdir().unwrap();
    let file_path = temp_dir.path().join("eq_proof_positive.zippel");
    std::fs::write(&file_path, src).unwrap();
    let source = ParsedSource::load(file_path).expect("parse protocol");
    let protocol: CompiledProtocol<ArkBls12_381> = source
        .compile(&Ctx::new(), CompileOptions::default())
        .expect("compile protocol");
    let prover = protocol.project_prover();
    let verifier = protocol.project_verifier().expect("project verifier");

    let mut inputs = HashMap::<&str, Value<ArkBls12_381>>::new();
    inputs.insert("a", Value::Scalar(<ArkBls12_381 as Backend>::F::from(5u64)));
    inputs.insert("b", Value::Scalar(<ArkBls12_381 as Backend>::F::from(5u64)));

    let proof = prover.prove(inputs.clone()).expect("run_prover failed");
    let passed = verifier.verify(proof, inputs).expect("run_verifier failed");
    assert!(passed, "eq_proof with a == b should pass verification");
}

/// The protocol `src`, compiled at no sizes.
fn compile_src(src: &str) -> CompiledProtocol<ArkBls12_381> {
    let temp_dir = tempfile::tempdir().unwrap();
    let file_path = temp_dir.path().join("protocol.zippel");
    std::fs::write(&file_path, src).unwrap();
    ParsedSource::load(file_path)
        .expect("parse protocol")
        .compile(&Ctx::new(), CompileOptions::default())
        .expect("compile protocol")
}

fn scalar(x: u64) -> Value<ArkBls12_381> {
    Value::Scalar(<ArkBls12_381 as Backend>::F::from(x))
}

#[test]
fn the_verifier_rejects_a_proof_that_makes_it_divide_by_zero() {
    let protocol = compile_src(
        "proto divides<F: Field>(witness a: F, instance b: F) where a == b {
            m <- a;
            verify(b / m == 1)
        }",
    );
    let verifier = protocol.project_verifier().expect("project verifier");
    let inputs = HashMap::from([("a", scalar(5)), ("b", scalar(5))]);
    let proof = protocol.project_prover().prove(inputs.clone()).unwrap();
    assert!(matches!(verifier.verify(proof, inputs.clone()), Ok(true)));
    assert!(matches!(
        verifier.verify([scalar(0)], inputs),
        Err(RuntimeError::DivisionByZero)
    ));
}

#[test]
fn a_prover_that_divides_by_zero_fails() {
    let protocol = compile_src(
        "proto inverts<F: Field>(instance a: F) where a == a {
            m <- 1 / a;
            verify(m == m)
        }",
    );
    let inputs = HashMap::from([("a", scalar(0))]);
    assert!(matches!(
        protocol.project_prover().prove(inputs),
        Err(RuntimeError::DivisionByZero)
    ));
}

/// Samples with exclusions run end to end, the verifier computing a
/// challenge's excluded values from the instance.
#[test]
fn samples_with_exclusions_prove_and_verify() {
    let protocol = compile_src(
        "proto excludes<F: Field>(witness a: F, instance b: F) where a == b {
            let r = random<F - roots_of_unity(4)>;
            m <- a / (r ^ 4 - 1);
            n <- r ^ 4 - 1;
            c <- challenge<F - [b, 1]>;
            verify(m * n / ((c - b) * (c - 1)) == b / ((c - b) * (c - 1)))
        }",
    );
    let inputs = HashMap::from([("a", scalar(5)), ("b", scalar(5))]);
    let proof = protocol.project_prover().prove(inputs.clone()).unwrap();
    let verifier = protocol.project_verifier().expect("project verifier");
    assert!(matches!(verifier.verify(proof, inputs), Ok(true)));
}

/// Regression for issue #157: re-logging earlier transcript values after a
/// challenge must preserve every proof element and verifier alignment.
#[test]
fn test_runtime_issue_157_transcript_relogs_after_challenge() {
    const EXPECTED_PROOF_VALUES: usize = 6;
    let src = r"
proto repro<F: Field>(witness s: F) where s == s {
    c <- challenge<F>;
    a <- c;
    b <- a;
    d <- c;
    e <- c;
    f <- c;
    g <- c;
    verify(a == g)
}
";

    let temp_dir = tempfile::tempdir().unwrap();
    let file_path = temp_dir.path().join("issue_157_relogs.zippel");
    std::fs::write(&file_path, src).unwrap();
    let source = ParsedSource::load(file_path).expect("parse protocol");
    let protocol: CompiledProtocol<ArkBls12_381> = source
        .compile(&Ctx::new(), CompileOptions::default())
        .expect("compile protocol");
    let prover = protocol.project_prover();
    let verifier = protocol.project_verifier().expect("project verifier");

    let mut inputs = HashMap::<&str, Value<ArkBls12_381>>::new();
    inputs.insert("s", Value::Scalar(<ArkBls12_381 as Backend>::F::from(5u64)));

    let proof = prover.prove(inputs.clone()).expect("run_prover failed");
    assert_eq!(
        proof.len(),
        EXPECTED_PROOF_VALUES,
        "issue #157 repro should emit all six non-challenge transcript proof values"
    );

    let passed = verifier.verify(proof, inputs).expect("run_verifier failed");
    assert!(
        passed,
        "issue #157 repro should pass verification after transcript relogs"
    );
}

/// Runtime test: protocol where a verify condition is deliberately false.
/// The verification should FAIL when c ≠ 0.
#[test]
fn test_runtime_multiple_verify_negative_wrong_condition() {
    let src = r"
proto bad_check<F: Field>(witness a: F, witness b: F, instance c: F) where a == b {
    let r = random<F>;
    x <- a * r;
    y <- b * r;
    verify(x == y);
    verify(c == 0)
}
";
    let temp_dir = tempfile::tempdir().unwrap();
    let file_path = temp_dir.path().join("bad_check_negative.zippel");
    std::fs::write(&file_path, src).unwrap();
    let source = ParsedSource::load(file_path).expect("parse protocol");
    let protocol: CompiledProtocol<ArkBls12_381> = source
        .compile(&Ctx::new(), CompileOptions::default())
        .expect("compile protocol");
    let prover = protocol.project_prover();
    let verifier = protocol.project_verifier().expect("project verifier");

    let mut inputs = HashMap::<&str, Value<ArkBls12_381>>::new();
    inputs.insert("a", Value::Scalar(<ArkBls12_381 as Backend>::F::from(5u64)));
    inputs.insert("b", Value::Scalar(<ArkBls12_381 as Backend>::F::from(5u64)));
    inputs.insert(
        "c",
        Value::Scalar(<ArkBls12_381 as Backend>::F::from(42u64)),
    );

    let proof = prover.prove(inputs.clone()).expect("run_prover failed");
    let passed = verifier.verify(proof, inputs).expect("run_verifier failed");
    assert!(
        !passed,
        "bad_check with c = 42 should fail verification since c != 0"
    );
}

const SCHNORR: &str = include_str!("../examples/schnorr/schnorr.zippel");

fn schnorr() -> CompiledProtocol<ArkBls12_381> {
    ParsedSource::parse("schnorr.zippel", SCHNORR)
        .unwrap()
        .compile(&Ctx::new(), CompileOptions::default())
        .unwrap()
}

fn schnorr_inputs() -> Ctx<Vid, Value<ArkBls12_381>> {
    use ark_std::UniformRand;
    let mut rng = rand::rngs::OsRng;
    let x = <ArkBls12_381 as Backend>::F::rand(&mut rng);
    let g = <ArkBls12_381 as Backend>::G1::rand(&mut rng);
    let h = backend::Group::batch_mul(&g, &[x])
        .into_iter()
        .next()
        .unwrap();
    Ctx::from_iter([
        (Vid("x".to_string()), Value::Scalar(x)),
        (Vid("g".to_string()), Value::g1(g)),
        (Vid("h".to_string()), Value::g1_affine(h)),
    ])
}

#[test]
fn transcript_session_defaults_to_source_name_and_can_be_overridden() {
    let original = schnorr();
    assert_eq!(original.domain_separator_session(), "schnorr.zippel");
    let relocated = ParsedSource::parse("relocated.zippel", SCHNORR)
        .unwrap()
        .compile::<ArkBls12_381>(
            &Ctx::new(),
            CompileOptions {
                domain_separator_session: Some("schnorr.zippel".to_owned()),
                ..CompileOptions::default()
            },
        )
        .unwrap();
    let original_prover = original.project_prover();
    let original_verifier = original.project_verifier().unwrap();
    let relocated_prover = relocated.project_prover();
    let relocated_verifier = relocated.project_verifier().unwrap();
    let inputs = schnorr_inputs();
    let proof = original_prover.prove(inputs.clone()).unwrap();
    assert!(relocated_verifier.verify(proof, inputs.clone()).unwrap());
    let proof = relocated_prover.prove(inputs.clone()).unwrap();
    assert!(original_verifier.verify(proof, inputs).unwrap());
}

#[test]
fn parsed_source_compiles_without_a_file() {
    let dir = tempfile::tempdir().unwrap();
    let source = ParsedSource::parse(
        dir.path().join("missing.zippel").display().to_string(),
        SCHNORR,
    )
    .unwrap();
    let protocol = source
        .compile::<ArkBls12_381>(&Ctx::new(), CompileOptions::default())
        .unwrap();
    let prover = protocol.project_prover();
    let verifier = protocol.project_verifier().unwrap();
    drop(protocol);
    drop(source);
    let inputs = schnorr_inputs();
    for _ in 0..2 {
        let proof = prover.prove(inputs.clone()).unwrap();
        assert!(verifier.verify(proof, inputs.clone()).unwrap());
    }
}

#[test]
fn source_errors_return_diagnostics() {
    let parse_error = ParsedSource::parse("invalid.zippel", "proto")
        .err()
        .expect("parse error");
    assert!(!parse_error.diagnostics().is_empty());
    assert!(parse_error.to_string().contains("invalid.zippel"));
    let invalid_types = "proto mismatch<G: Group, F: Scalar<G>>(instance g: G, instance x: F) where 1 == 1 { verify(g == x) }";
    let missing_sizes =
        "proto sized<F: Field, N: Size>(instance v: [F; N]) where 1 == 1 { verify(v[0] == v[0]) }";
    for source in [invalid_types, missing_sizes] {
        let parsed = ParsedSource::parse("invalid.zippel", source).unwrap();
        let error = parsed
            .compile::<ArkBls12_381>(&Ctx::new(), CompileOptions::default())
            .err()
            .expect("compilation error");
        assert!(
            error
                .diagnostics()
                .iter()
                .any(|d| d.severity == lang::diagnostic::Severity::Error)
        );
        assert!(error.to_string().contains("invalid.zippel"));
    }
}

#[test]
fn a_missing_protocol_is_reported_without_a_source_location() {
    let error = ParsedSource::parse("schnorr.zippel", SCHNORR)
        .unwrap()
        .compile::<ArkBls12_381>(
            &Ctx::new(),
            CompileOptions {
                protocol: Some("missing".to_owned()),
                ..CompileOptions::default()
            },
        )
        .err()
        .expect("no protocol named `missing`");
    assert!(
        matches!(&error, CompileError::ProtocolNotFound { name } if name == "missing"),
        "{error:?}"
    );
    assert!(error.diagnostics().is_empty());
    assert_eq!(error.to_string(), "protocol `missing` not found");
}

/// Joint compilation succeeds before projection checks the verifier's visibility.
#[test]
fn verifier_projection_returns_source_diagnostics_for_private_dependencies() {
    for (source, private_name) in [
        (
            "proto leak<F: Field>(witness s: F) where s == s { verify(s == s) }",
            "s",
        ),
        (
            "proto leak<F: Field>() where 1 == 1 { let r = random<F>; verify(r == r) }",
            "r",
        ),
    ] {
        let parsed = ParsedSource::parse("private.zippel", source).unwrap();
        let protocol = parsed
            .compile::<ArkBls12_381>(&Ctx::new(), CompileOptions::default())
            .unwrap();
        let error = protocol
            .project_verifier()
            .err()
            .expect("private dependency");
        let diagnostic = &error.diagnostics()[0];
        assert_eq!(&source[diagnostic.span.clone()], private_name);
        assert!(error.to_string().contains("private.zippel"));
    }
}

#[test]
fn the_verifier_may_read_vkey_but_not_pkey_arguments() {
    let pkey = "proto leak<F: Field>(pkey s: F) where s == s { verify(s == s) }";
    let protocol = ParsedSource::parse("pkey.zippel", pkey)
        .unwrap()
        .compile::<ArkBls12_381>(&Ctx::new(), CompileOptions::default())
        .unwrap();
    let error = protocol
        .project_verifier()
        .err()
        .expect("private dependency");
    assert_eq!(&pkey[error.diagnostics()[0].span.clone()], "s");

    let vkey = "proto read<F: Field>(vkey s: F) where s == s { verify(s == s) }";
    let protocol = ParsedSource::parse("vkey.zippel", vkey)
        .unwrap()
        .compile::<ArkBls12_381>(&Ctx::new(), CompileOptions::default())
        .unwrap();
    assert!(protocol.project_verifier().is_ok());
}

/// Schnorr with a `vkey` the checks never read: only the transcript sees `_k`.
const VKEY_BOUND: &str = "
proto bind<G: Group, F: Scalar<G>>(witness x: F, vkey _k: G, vkey g: G, instance h: G) where h == g * x {
    let r = random<F>;
    u <- g * r;
    c <- challenge<F>;
    z <- r + x * c;
    verify(g * z == u + h * c)
}";

/// Fiat–Shamir absorbs every `vkey` value, so a proof made under one key does not
/// verify under another, even when no check reads the key.
#[test]
fn the_transcript_absorbs_vkey_arguments() {
    use ark_std::UniformRand;
    let protocol = compile_src(VKEY_BOUND);
    let prover = protocol.project_prover();
    let verifier = protocol.project_verifier().unwrap();
    let mut rng = rand::rngs::OsRng;
    let key = |k| (Vid("_k".to_string()), Value::g1(k));
    let k1 = <ArkBls12_381 as Backend>::G1::rand(&mut rng);
    let k2 = <ArkBls12_381 as Backend>::G1::rand(&mut rng);
    let mut inputs = schnorr_inputs();
    inputs.insert(&key(k1).0, &key(k1).1);
    let proof = prover.prove(inputs.clone()).unwrap();
    assert!(verifier.verify(proof.clone(), inputs.clone()).unwrap());
    inputs.insert(&key(k2).0, &key(k2).1);
    assert!(!verifier.verify(proof, inputs).unwrap());
}

/// Execution compilation preserves the graphs and transcript of full relation lowering.
#[test]
fn execution_matches_full_relation_lowering() {
    let exec = schnorr();
    let mut full = schnorr();
    let (module, diagnostics) = ParsedModule::parse(SCHNORR);
    assert!(diagnostics.is_empty());
    let concrete = module.unwrap().concretize(&Ctx::new()).unwrap();
    let typed = concrete.typecheck().unwrap();
    let graphs = graph::UDags::<ArkBls12_381>::lower(&typed, graph::Relations::Lower).unwrap();
    let graph = graphs.protocol(&"schnorr".to_owned()).unwrap();
    full.graph = graph.clone();
    let full_prover = full.project_prover();
    let full_verifier = full.project_verifier().unwrap();
    let exec_prover = exec.project_prover();
    let exec_verifier = exec.project_verifier().unwrap();
    assert_eq!(
        full_prover.graph().node_count(),
        exec_prover.graph().node_count()
    );
    assert_eq!(
        full_verifier.graph().node_count(),
        exec_verifier.graph().node_count()
    );
    let inputs = schnorr_inputs();
    let proof = exec_prover.prove(inputs.clone()).unwrap();
    assert!(full_verifier.verify(proof, inputs.clone()).unwrap());
    let proof = full_prover.prove(inputs.clone()).unwrap();
    assert!(exec_verifier.verify(proof, inputs).unwrap());
}

/// Prepared analysis owns the full relation graph independently of execution.
#[test]
fn analysis_preparation_keeps_the_relation() {
    let protocol = schnorr();
    let prepared = protocol.prepare_analysis().unwrap();
    drop(protocol);
    assert!(
        prepared
            .run(Analysis::Completeness, analyses::GbBackendKind::ArkGb)
            .is_ok()
    );
}

/// A protocol over `a: Mle<F, 2>`, `b: Mle<F, 3>`, `q: Poly<F, 2, 2>`,
/// `p: Poly<F, 3, 2>`, `u: Uni<F, 2>` and a point `x: [F; 3]` that sends `sent`
/// and checks it equals `expected`; `helpers` are function declarations `sent`
/// may call.
fn polynomial_mix_source(helpers: &str, sent: &str, expected: &str) -> String {
    format!(
        "{helpers}
        proto mix<F: Field>(
            instance a: Mle<F, 2>, instance b: Mle<F, 3>, instance u: Uni<F, 2>,
            instance x: [F; 3],
        ) where x[0] == x[0] {{
            let q = a * a;
            let p = b * b;
            y <- {sent};
            verify(y == {expected})
        }}"
    )
}

/// Polynomials over different numbers of variables never combine, join or fit:
/// no layer agrees on lifting one to more variables (the runtime cannot
/// evaluate the mix, and the analysis would zero-pad an MLE table).
#[test]
fn polynomials_over_different_numbers_of_variables_are_rejected() {
    let combine = "polynomials over different numbers of variables never combine";
    let join = combine;
    let first = "fn first<F: Field>(instance a: Mle<F, 2>, instance b: Mle<F, 3>) -> Mle<F, 3> {
        let v = [a, b];
        v[0]
    }";
    let widen = "fn widen<F: Field>(instance p: Poly<F, 3, 2>) -> Poly<F, 3, 2> { p }";
    for (helpers, sent, reason) in [
        ("", "eval(a + b, x)", combine),
        ("", "eval(a - b, x)", combine),
        ("", "eval(a * b, x)", combine),
        ("", "eval(a + p, x)", combine),
        ("", "eval(a * p, x)", combine),
        ("", "eval(q + p, x)", combine),
        ("", "eval(u + b, x)", combine),
        ("", "eval(u * p, x)", combine),
        ("", "eval(reduce(+, [a, b]), x)", join),
        (first, "eval(first(a, b), x)", join),
        (
            widen,
            "eval(widen(q), x)",
            "No definition of `widen` accepts arguments of type Poly<F, 2, 2>",
        ),
    ] {
        let source = polynomial_mix_source(helpers, sent, "y");
        let compiled = ParsedSource::parse("mix.zippel", source)
            .and_then(|m| m.compile::<ArkBls12_381>(&Ctx::new(), CompileOptions::default()));
        let Err(CompileError::Diagnostics { diagnostics, .. }) = compiled else {
            panic!("`{sent}` should not typecheck");
        };
        // The diagnostics' own text, not the source they quote.
        let text: Vec<String> = diagnostics
            .iter()
            .flat_map(|d| {
                [d.summary.clone(), d.primary_label.clone()]
                    .into_iter()
                    .chain(d.notes.iter().map(|n| n.message.clone()))
            })
            .collect();
        assert!(
            text.iter().any(|t| t.contains(reason)),
            "`{sent}` should fail with `{reason}`: {text:?}"
        );
    }
}

/// Over the same variables, polynomials of different encodings and degrees
/// combine, and the analysis and the runtime agree on the result.
#[test]
fn polynomials_over_the_same_variables_combine_in_analysis_and_runtime() {
    use ark_ff::UniformRand;
    type F = <ArkBls12_381 as Backend>::F;
    let mut rng = ark_std::test_rng();
    let mut rand = |n: usize| (0..n).map(|_| F::rand(&mut rng)).collect::<Vec<_>>();
    let a = backend::VirtualPolynomial::dense_mle(2, rand(4));
    let b = backend::VirtualPolynomial::dense_mle(3, rand(8));
    let inputs: TestInputs = HashMap::from([
        ("a", Value::poly(a)),
        ("b", Value::poly(b)),
        (
            "u",
            Value::poly(backend::VirtualPolynomial::univariate(rand(3))),
        ),
        ("x", Value::vec_scalar(rand(3))),
    ]);
    let at_uni = "fn at_uni<F: Field>(instance p: Uni<F, 4>, instance t: F) -> F { p(t) }";
    let x01 = "[x[0], x[1]]";
    for (helpers, sent, expected) in [
        (
            "",
            "eval(b + p, x)".to_string(),
            "eval(b, x) + eval(p, x)".to_string(),
        ),
        (
            "",
            "eval(b * p, x)".to_string(),
            "eval(b, x) * eval(p, x)".to_string(),
        ),
        (
            "",
            format!("eval(a + q, {x01})"),
            format!("eval(a, {x01}) + eval(q, {x01})"),
        ),
        (at_uni, "at_uni(u, x[0])".to_string(), "u(x[0])".to_string()),
    ] {
        let protocol = compile_src(&polynomial_mix_source(helpers, &sent, &expected));
        let analysis = protocol.prepare_analysis().expect("prepare analysis");
        let completeness = analysis.run(Analysis::Completeness, analyses::GbBackendKind::ArkGb);
        assert!(
            completeness.is_ok(),
            "completeness of `{sent}`: {completeness:?}"
        );
        let proof = protocol
            .project_prover()
            .prove(inputs.clone())
            .expect("prove");
        let verifier = protocol.project_verifier().expect("project verifier");
        assert!(
            matches!(verifier.verify(proof, inputs.clone()), Ok(true)),
            "`{sent}` should verify"
        );
    }
}

/// `==` on polynomials means the same polynomial in both the completeness
/// analysis and the runtime, whatever the storage: equal polynomials stored as
/// a univariate, a dense table or a sparse table compare equal, and a join of
/// two encodings keeps each value. A scalar or integer compares as the constant polynomial.
#[test]
fn polynomial_equality_agrees_in_analysis_and_runtime() {
    use ark_ff::UniformRand;
    type F = <ArkBls12_381 as Backend>::F;
    let mut rng = ark_std::test_rng();
    let (a, b, x) = (F::rand(&mut rng), F::rand(&mut rng), F::rand(&mut rng));
    let zero = F::from(0u64);
    // `u`, `m` and `ms` are all a + b·x; `m2` differs.
    let inputs: TestInputs = HashMap::from([
        (
            "u",
            Value::poly(backend::VirtualPolynomial::univariate(vec![
                a, b, zero, zero,
            ])),
        ),
        (
            "m",
            Value::poly(backend::VirtualPolynomial::dense_mle(1, vec![a, a + b])),
        ),
        (
            "ms",
            Value::poly(backend::VirtualPolynomial::sparse_mle(
                1,
                vec![(0, a), (1, a + b)],
            )),
        ),
        (
            "m2",
            Value::poly(backend::VirtualPolynomial::dense_mle(
                1,
                vec![a, a + b + F::from(1u64)],
            )),
        ),
        ("x", Value::Scalar(x)),
        (
            "k",
            Value::poly(backend::VirtualPolynomial::dense_mle(1, vec![a, a])),
        ),
        ("s", Value::Scalar(a)),
    ]);
    // (relation, body, whether the honest run verifies)
    for (relation, body, verifies) in [
        ("u == m", "verify(u == m)", true),
        ("m == ms", "verify(m == ms)", true),
        ("x == x", "verify(u == m2)", false),
        (
            "x == x",
            "let v = [u, m];\n let w = v[1];\n y <- w(x);\n verify(y == m(x))",
            true,
        ),
        (
            "x == x",
            "let v = [u, m];\n let w = v[0];\n y <- w(x);\n verify(y == u(x))",
            true,
        ),
        ("k == s", "verify(k == s)", true),
        ("k == s", "verify(s == k)", true),
        ("k == s", "verify(k - s == 0)", true),
        ("x == x", "verify(m == x)", false),
    ] {
        let protocol = compile_src(&format!(
            "proto eq<F: Field>(
                instance u: Uni<F, 3>, instance m: Mle<F, 1>, instance ms: Mle<F, 1>,
                instance m2: Mle<F, 1>, instance x: F, instance k: Mle<F, 1>,
                instance s: F,
            ) where {relation} {{
                {body}
            }}"
        ));
        let analysis = protocol.prepare_analysis().expect("prepare analysis");
        let completeness = analysis.run(Analysis::Completeness, analyses::GbBackendKind::ArkGb);
        assert_eq!(
            completeness.is_ok(),
            verifies,
            "completeness of `{body}`: {completeness:?}"
        );
        let proof = protocol
            .project_prover()
            .prove(inputs.clone())
            .expect("prove");
        let verifier = protocol.project_verifier().expect("project verifier");
        assert_eq!(
            verifier.verify(proof, inputs.clone()).ok(),
            Some(verifies),
            "runtime of `{body}`"
        );
    }
}

/// The diagnostic `source` raises when compiled for `C`.
fn compile_error<C: backend::Backend>(source: &str, sizes: &[(&str, usize)]) -> String {
    let module = ParsedSource::parse("test.zippel", source).expect("parses");
    let sizes: Ctx<Tid, usize> = sizes.iter().map(|(k, v)| (Tid::new(k), *v)).collect();
    let Err(e) = module.compile::<C>(&sizes, CompileOptions::default()) else {
        panic!("compiles for {}", std::any::type_name::<C>());
    };
    e.diagnostics()
        .iter()
        .map(|d| d.summary.clone())
        .collect::<Vec<_>>()
        .join("\n")
}

/// A backend without what a protocol needs rejects it when the protocol is
/// compiled, with a diagnostic at the operation, rather than panicking at run
/// time: a pairing on Curve25519, which has none, and an 8-point FFT over its
/// scalar field, whose largest FFT domain has 4 points.
#[test]
fn compile_rejects_what_the_backend_lacks() {
    let kzg = std::fs::read_to_string("examples/kzg/kzg.zippel").unwrap();
    let error = compile_error::<backend::ArkCurve25519>(&kzg, &[("N", 4)]);
    assert!(error.contains("needs a pairing"), "{error}");
    assert!(
        ParsedSource::parse("kzg.zippel", kzg)
            .unwrap()
            .compile::<ArkBls12_381>(
                &Ctx::from_iter([(Tid::new("N"), 4)]),
                CompileOptions::default()
            )
            .is_ok()
    );

    let fft = "proto f<G: Group, F: Scalar<G>>(instance v: [F; 8]) where v == v {
    let p = interpolate(v);
    verify(coef(p) == v)
}
";
    let error = compile_error::<backend::ArkCurve25519>(fft, &[]);
    assert!(error.contains("an FFT over 8 points"), "{error}");
}

/// Schnorr proves and verifies on the `ff`/`group` backends and on arkworks scalars over
/// dalek's Ristretto, and a tampered proof fails, as on arkworks.
#[test]
fn schnorr_runs_on_ff_group_backends() {
    fn run<C: backend::Backend>() {
        use backend::{Field, Group};
        let protocol = ParsedSource::parse("schnorr.zippel", SCHNORR)
            .unwrap()
            .compile::<C>(&Ctx::new(), CompileOptions::default())
            .unwrap();
        let mut rng = rand::rngs::OsRng;
        let x = C::F::rand(&mut rng);
        let g = C::G1::rand(&mut rng);
        let inputs = Ctx::from_iter([
            (Vid("x".to_string()), Value::<C>::Scalar(x)),
            (Vid("g".to_string()), Value::g1(g)),
            (Vid("h".to_string()), Value::g1(g * x)),
        ]);
        let prover = protocol.project_prover();
        let verifier = protocol.project_verifier().unwrap();
        let proof = prover.prove(inputs.clone()).unwrap();
        assert!(verifier.verify(proof.clone(), inputs.clone()).unwrap());
        let mut tampered = proof;
        tampered[0] = Value::g1(g);
        assert!(!verifier.verify(tampered, inputs).unwrap());
    }
    run::<backend::DalekRistretto>();
    run::<backend::ArkFrRistretto>();
    run::<backend::PastaPallas>();
}

mod challenger {
    use super::*;
    use backend::{Backend, Group};
    use runtime::Challenger;

    type C = ArkBls12_381;
    type F = <C as Backend>::F;

    /// A transcript that hands out fixed challenges and keeps what it absorbs.
    #[derive(Default)]
    struct Scripted {
        challenges: Vec<F>,
        absorbed: Vec<Value<C>>,
    }

    impl Scripted {
        fn new(challenges: &[u64]) -> Self {
            Self {
                challenges: challenges.iter().rev().map(|&c| F::from(c)).collect(),
                absorbed: Vec::new(),
            }
        }
    }

    impl Challenger<C> for Scripted {
        fn instance(&mut self, value: &Value<C>, _: &backend::ATyp) {
            self.absorbed.push(value.clone());
        }

        fn message(&mut self, value: &Value<C>, _: &backend::ATyp) {
            self.absorbed.push(value.clone());
        }

        fn challenge(&mut self) -> Value<C> {
            Value::Scalar(self.challenges.pop().expect("a scripted challenge"))
        }
    }

    /// Schnorr under another transcript: Zippel absorbs the instance and the
    /// commitment before the challenge, the proof satisfies the verifier's
    /// equation for that challenge, and it verifies under that transcript only.
    #[test]
    fn a_challenger_drives_schnorr() {
        let protocol = schnorr();
        let x = F::from(5u64);
        let g = <<C as Backend>::G1 as backend::Group>::generator();
        let h = g * x;
        let inputs = || {
            Ctx::from_iter([
                (Vid::from("x"), Value::Scalar(x)),
                (Vid::from("g"), Value::g1(g)),
                (Vid::from("h"), Value::g1(h)),
            ])
        };
        let mut transcript = Scripted::new(&[11]);
        let proof = protocol
            .project_prover()
            .prove_with(inputs(), &mut transcript)
            .unwrap();
        assert_eq!(transcript.absorbed.len(), 3, "g, h, then u");
        assert!(Value::equ(&transcript.absorbed[2], &proof[0]));
        let Value::Scalar(z) = proof[1] else {
            panic!("z is a scalar")
        };
        let rhs = proof[0].clone() + Value::g1(h * F::from(11u64));
        assert!(Value::equ(&Value::g1(g * z), &rhs), "g·z = u + h·c");
        let verifier = protocol.project_verifier().unwrap();
        assert!(
            verifier
                .verify_with(proof.clone(), inputs(), &mut Scripted::new(&[11]))
                .unwrap()
        );
        assert!(!verifier.verify(proof, inputs()).unwrap());
    }

    /// An excluded challenge is replaced by the transcript's next one.
    #[test]
    fn an_excluded_challenge_is_drawn_again() {
        let src = "proto p<G: Group, F: Scalar<G>>(instance g: G) where g == g {
    c <- challenge<F - [0]>;
    echo <- c;
    verify(g == g)
}
";
        let protocol = ParsedSource::parse("t.zippel", src)
            .unwrap()
            .compile::<C>(&Ctx::new(), CompileOptions::default())
            .unwrap();
        let inputs = Ctx::from_iter([(Vid::from("g"), Value::g1(<C as Backend>::G1::generator()))]);
        let proof = protocol
            .project_prover()
            .prove_with(inputs, &mut Scripted::new(&[0, 5]))
            .unwrap();
        assert_eq!(proof, [Value::Scalar(F::from(5u64))]);
    }
}

/// A polynomial protocol, run on `w = x = 4`: honest proofs verify.
fn proves_and_verifies(src: &str) {
    let protocol = compile_src(src);
    let inputs = HashMap::from([("w", scalar(4)), ("x", scalar(4))]);
    let proof = protocol.project_prover().prove(inputs.clone()).unwrap();
    let verifier = protocol.project_verifier().expect("project verifier");
    assert!(matches!(verifier.verify(proof, inputs), Ok(true)));
}

/// A one-free-variable selected evaluation of an MLE is an MLE (`Mle<F, 1>`): its `coef`
/// is its two evaluations.
#[test]
fn a_selected_evaluation_keeps_the_polynomial_encoding() {
    proves_and_verifies(
        "proto coef1<G: Group, F: Scalar<G>>(witness w: F, instance x: F) where x == w {
            let m = mle([1, 2, 3, x]);
            a <- coef(eval<0..1>(m, [0]));
            verify(a[0] == 1 && a[1] == 2)
        }",
    );
}

/// A fun of no variables is a polynomial in none, so it adds to a zero-variable MLE.
#[test]
fn a_constant_fun_has_no_variables() {
    proves_and_verifies(
        "proto zero<G: Group, F: Scalar<G>>(witness w: F, instance x: F) where x == w {
            a <- coef((fun() => 5) + mle([x]));
            verify(a[0] == x + 5)
        }",
    );
}

/// A multilinear extension times zero is the zero `Mle<F, 2>`: its `coef` is its four
/// evaluations.
#[test]
fn coef_of_a_constant_mle_is_its_whole_table() {
    proves_and_verifies(
        "proto zero_mle<G: Group, F: Scalar<G>>(witness w: F, instance x: F) where x == w {
            a <- coef(mle([1, 2, 3, x]) * 0);
            verify(a[3] == 0)
        }",
    );
}

/// A polynomial times zero keeps its declared type: `coef` gives the whole shape (the IR used
/// to fold it to a constant typed by its value).
#[test]
fn coef_of_a_polynomial_times_zero_has_its_declared_shape() {
    proves_and_verifies(
        "proto uni_zero<G: Group, F: Scalar<G>>(witness w: F, instance x: F) where x == w {
            a <- coef(poly([1, 2, 3, x]) * 0);
            verify(a[3] == 0)
        }",
    );
    proves_and_verifies(
        "proto mle_zero<G: Group, F: Scalar<G>>(witness w: F, instance x: F) where x == w {
            a <- coef(mle([1, x]) * 0);
            verify(a[1] == 0)
        }",
    );
}

/// `ifft(a) + ifft(b)` of different lengths adds the polynomials, not the vectors.
#[test]
fn a_sum_of_interpolations_of_different_lengths_verifies() {
    proves_and_verifies(
        "proto mixed<G: Group, F: Scalar<G>>(witness w: F, instance x: F) where x == w {
            let a = [1, 2, 3, x];
            let b = [x, 1, 1, 1, 2, 2, 2, 2];
            let q = interpolate(a);
            let r = interpolate(b);
            let ys = [eval(interpolate(a) + interpolate(b), x + i) for i in 0..2];
            y <- ys[1];
            verify(y == q(x + 1) + r(x + 1))
        }",
    );
}

/// A sum over the hypercube keeping two variables (`eval<0..2>` summed over the last one), of
/// a table and of a product of tables, equals the definition at a challenge point.
#[test]
fn a_sum_over_the_hypercube_keeping_two_variables_verifies() {
    proves_and_verifies(
        "proto keep2<G: Group, F: Scalar<G>>(witness w: F, instance x: F) where x == w {
            let m = mle([1, 2, 3, x, 5, 6, 7, 8]);
            let p = m * m;
            let s = reduce(+, [eval<0..2>(m, tail) for tail in [[i % 2] for i in 0..2]]);
            let t = reduce(+, [eval<0..2>(p, tail) for tail in [[i % 2] for i in 0..2]]);
            r <- challenge<F>;
            verify(eval(s, [r, x]) == eval(m, [r, x, 0]) + eval(m, [r, x, 1])
                && eval(t, [r, x]) == eval(p, [r, x, 0]) + eval(p, [r, x, 1]))
        }",
    );
}

/// Element-wise `%` and `^` keep operand order, and the operations typing admits on
/// polynomials and nested vectors run: `[6, 6] % 7`, `3 ^ [1, 2]`, `x ^ [1, 2]`, a nested
/// vector squared, a univariate squared, a vector to a vector of powers, and univariate `/`
/// with `%` (#235 items 3.1 and 3.4).
#[test]
fn element_wise_operations_keep_operand_order() {
    proves_and_verifies(
        "proto ops<G: Group, F: Scalar<G>>(witness w: F, instance x: F) where x == w {
            let r = [6, 6] % 7;
            let e = 3 ^ [1, 2];
            let s = x ^ [1, 2];
            let m = [[x, x], [x, 2 * x]] ^ 2;
            let m1 = m[1];
            let p = poly([x, x, 1]);
            let q = poly([x, 1]);
            let d = p / q;
            let rem = p % q;
            let sq = q ^ 2;
            let vv = [x, 2] ^ [2, 3];
            verify(r[1] == 6 && e[1] == 9 && s[1] == x * x && m1[1] == 4 * x * x
                && p(5) == d(5) * q(5) + rem(5) && sq(2) == q(2) * q(2)
                && vv[0] == x * x && vv[1] == 8)
        }",
    );
}

/// Pairing a vector of `G1` points with one `G2` point pairs each point (#235 item 3.4).
#[test]
fn pairing_a_vector_with_one_point_pairs_each_point() {
    use backend::{Backend, Group};
    type C = ArkBls12_381;
    let protocol = compile_src(
        "proto pairs<G1: Group, G2: Group, GT: Pairing<G1, G2>, F: Scalar<G1, G2>>(
            instance g: G1, instance h: G2,
        ) where g == g {
            let both = pair([g, g + g], h);
            verify(both[1] == pair(g + g, h) && both[0] == pair(g, h))
        }",
    );
    let inputs = HashMap::from([
        ("g", Value::g1(<C as Backend>::G1::generator())),
        ("h", Value::g2(<C as Backend>::G2::generator())),
    ]);
    let proof = protocol.project_prover().prove(inputs.clone()).unwrap();
    let verifier = protocol.project_verifier().expect("project verifier");
    assert!(matches!(verifier.verify(proof, inputs), Ok(true)));
}

/// #246: messages are absorbed by their declared type, so re-encoding them (an index for a
/// scalar, a boxed vector mixing both) changes the absorbed bytes. The issue's forgery kept
/// the bytes, and so the challenge, while changing `w` from `5·2^192` to `5`; it is rejected.
#[test]
fn re_encoding_messages_changes_the_challenge() {
    use backend::{Backend, Field};
    type F = <ArkBls12_381 as Backend>::F;
    let protocol = compile_src(
        "proto bind<F: Field>(witness v: [F; 4], witness w: F) where 1 == 1 {
            a <- v;
            b <- w;
            c <- challenge<F>;
            e <- b * c;
            verify(e == b * c)
        }",
    );
    let two_192 = F::from(2u64).pow(192);
    let inputs = HashMap::from([
        (
            "v",
            Value::<ArkBls12_381>::VecIndex(vec![7, 0, 0, 0].into()),
        ),
        ("w", Value::Scalar(F::from(5u64) * two_192)),
    ]);
    let honest = protocol.project_prover().prove(inputs).unwrap();
    let verifier = protocol.project_verifier().expect("project verifier");
    assert!(matches!(
        verifier.verify(honest.clone(), HashMap::<&str, _>::new()),
        Ok(true)
    ));
    let forged = vec![
        Value::Vec(
            vec![
                Value::Scalar(F::from(7u64)),
                Value::Index(0),
                Value::Index(0),
                Value::Index(0),
            ]
            .into(),
        ),
        Value::Index(5),
        Value::Scalar(honest[2].clone().into_scalar() * two_192.inverse().unwrap()),
    ];
    assert!(matches!(
        verifier.verify(forged, HashMap::<&str, _>::new()),
        Ok(false)
    ));
}

/// `*` and `/` between a vector and a non-vector run with the vector on either side, for
/// nested vectors and polynomials, and a scalar vector times a point read from a key
/// (an affine point) runs as with a projective one. A dot product with a nested vector sums
/// the element products, and an index concatenates with field elements as an index vector does.
#[test]
fn vector_operations_run_for_every_operand_order_and_point_form() {
    let point = <<ArkBls12_381 as Backend>::G1 as backend::Group>::generator();
    let affine = backend::Group::to_affine(&point);
    let keys = Value::vec_g1_key(vec![affine, affine]);
    let cases = [
        "let m = [[a, a], [a, a]]; verify(m * a == [[a * a, a * a], [a * a, a * a]])",
        "let m = [[a, a], [a, a]]; verify(a * m == [[a * a, a * a], [a * a, a * a]])",
        "let m = [[a, a], [a, a]]; verify(m / a == [[1, 1], [1, 1]])",
        "let m = [[a, a], [a, a]]; verify(a / m == [[1, 1], [1, 1]])",
        "let q = poly([a, a]); verify(q * [a, a] == [q * a, q * a])",
        "let q = poly([a, a]); verify([a, a] * q == [q * a, q * a])",
        "let q = poly([a, a]); verify(q / [a, a] == [q / a, q / a])",
        "verify([a, a] * keys[0] == [keys[0] * a, keys[0] * a])",
        "verify([i ++ [a] for i in 0..2] == [[0, a], [1, a]])",
        "let m = [[a, 2 * a], [3 * a, 4 * a]]; verify(dot(m, m) == [10 * a * a, 20 * a * a])",
        "let m = [[a, 2 * a], [3 * a, 4 * a]]; verify(dot([a, a], m) == [4 * a * a, 6 * a * a])",
        "let m = [[a, 2 * a], [3 * a, 4 * a]]; verify(dot(m, [a, a]) == [4 * a * a, 6 * a * a])",
    ];
    for body in cases {
        let protocol = compile_src(&format!(
            "proto p<G: Group, F: Scalar<G>>(instance a: F, vkey keys: [G; 2]) where a == a {{ {body} }}"
        ));
        let inputs = HashMap::from([("a", scalar(3)), ("keys", keys.clone())]);
        let proof = protocol.project_prover().prove(inputs.clone()).expect(body);
        let verifier = protocol.project_verifier().expect("project verifier");
        assert!(matches!(verifier.verify(proof, inputs), Ok(true)), "{body}");
    }
}
