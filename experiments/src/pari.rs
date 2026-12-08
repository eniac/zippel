//! PARI comparison: zippel-compiled PARI vs. the native PARI port of
//! alireza-shirzad/garuda-pari (`pari_native`). Both sides prove the
//! same Square R1CS statement on BLS12-381:
//!
//! ```text
//! (A · z) ∘ (A · z) = B · z   on the constraint domain K
//! ```
//!
//! Statement-building: we construct a random K-constraint SR1CS
//! instance with the upstream "instance outliner" matrix layout —
//! the last n constraints are the e_i rows that make the native
//! verifier's O(n) Lagrange-shortcut valid. Both sides see the same
//! matrices and the same witness.
//!
//! Parity decisions:
//!   - Native side runs the SR1CS-direct entry points (`Pari::
//!     keygen_from_sr1cs` / `Pari::prove_from_sr1cs`) so both sides see
//!     the EXACT same matrices, witness, and instance_len. No
//!     `ConstraintSynthesizer`, no R1CS→SR1CS adapter (which would
//!     expand the constraint count and add aux variables), no extra
//!     instance vars beyond the n_pub the zippel side declares.
//!   - The protocol takes `z_a_evals`, `z_b_evals`, `w_a_evals`,
//!     `w_b_evals` as inputs (no sparse MVM inside it); the zippel
//!     harness computes those 4 sparse MVMs inside each timed, heap-counted
//!     run, as the native side does inside `prove_from_sr1cs`.
//!   - Native verifier uses the upstream O(n) Lagrange shortcut; the
//!     zippel verifier interpolates `x_a_evals` over K (O(K log K)).
//!     This is the real zippel-side limitation, not a measurement
//!     artifact. With instance_len = n_pub (= 1 by default) the native
//!     shortcut is O(1) and dominated by the 4-element MSM + 3-pair
//!     final check.

use crate::Timing;

/// Default `log_2` of the SR1CS constraint-domain size, i.e. `K = 2^DEFAULT_M_LOG`.
pub const DEFAULT_M_LOG: usize = 4; // K = 2^M_LOG = 16
/// Default number of instance (public input) variables, counting the implicit
/// constant-1 slot at position 0.
pub const DEFAULT_N_PUB: usize = 1;
/// Default total variable count of the assignment vector `z`, i.e. `num_vars`
/// in the instance-outliner layout `num_vars = 2 * n_pub + m_witness`.
pub const DEFAULT_K_VARS: usize = 8;

// ---------------------------------------------------------------------------
// Shared instance generation
// ---------------------------------------------------------------------------

/// SR1CS instance shared by both sides.
pub struct Instance<F> {
    /// Number of SR1CS constraints; always a power of two so the `K`-domain
    /// admits an FFT.
    pub k: usize, // num_constraints = 2^M_LOG
    /// Length `n` of the instance prefix of `z`, including the constant-1 at
    /// position 0.
    pub instance_len: usize, // n (includes the constant-1 at position 0)
    /// Total length of `z`, i.e. instance + witness + instance-outliner aux
    /// variables.
    pub num_vars: usize, // k_vars = n + witness + n_aux
    /// Variable assignment `z = (x ∥ w ∥ aux)`, length `num_vars`.
    pub z: Vec<F>,
    /// Sparse rows of the left matrix `A`, each entry a `(coefficient, column)`
    /// pair; `a_mat[i]` is constraint `i`.
    pub a_mat: Vec<Vec<(F, usize)>>,
    /// Sparse rows of the right matrix `B`, in the same layout as `a_mat`; the
    /// SR1CS relation is `(A·z) ∘ (A·z) = B·z`.
    pub b_mat: Vec<Vec<(F, usize)>>,
    /// Precomputed evaluation vectors A·z, B·z, A·(x∥0), B·(x∥0) on K.
    pub z_a_evals: Vec<F>,
    /// Evaluations of `B·z` on the `K`-domain.
    pub z_b_evals: Vec<F>,
    /// Evaluations of `A·(x ∥ 0)` on the `K`-domain — the instance-only part
    /// the verifier can recompute.
    pub x_a_evals: Vec<F>,
    /// Evaluations of `B·(x ∥ 0)` on the `K`-domain.
    pub x_b_evals: Vec<F>,
}

/// Random satisfying SR1CS instance generation shared by both benchmark sides.
pub mod inst_gen {
    use super::Instance;
    use ark_ff::Field;
    use rand::Rng;

    /// Build a satisfying SR1CS instance in the upstream "instance
    /// outliner" layout, so the native verifier's Lagrange shortcut is
    /// valid:
    ///
    /// - `z = [1, x[1..n], w[0..m], aux[0..n]]` where `aux[i] = z[i]^2`.
    ///   Total `num_vars = 2n + m` for `m` "real" witness variables.
    /// - A has zero columns at the instance positions on constraints
    ///   `[0, K-n)` (so x̂_A vanishes on those domain points), and
    ///   `A[K-n+i] = e_i` on constraints `[K-n, K)`.
    /// - B has zero columns at the instance positions everywhere, and
    ///   `B[K-n+i][n+m+i] = 1` so that `(Bz)[K-n+i] = aux[i] = z[i]^2`.
    /// - Original constraints (j ∈ 0..K-n): random A row over witness
    ///   columns; B row places `(Az)[j]^2 / z[c]` in a chosen witness
    ///   column c, so `(Bz)[j] = (Az)[j]^2`.
    ///
    /// # Panics
    /// Panics if `n_pub` is zero or if `2^m_log <= n_pub`, i.e. if there is no
    /// room left for the original (non-outlining) constraints. Also panics if a
    /// sampled witness value fails to invert, which cannot happen because
    /// witness entries are drawn nonzero.
    pub fn build_random<F: Field, R: Rng>(
        m_log: usize,
        n_pub: usize,
        m_witness: usize,
        rng: &mut R,
    ) -> Instance<F> {
        assert!(n_pub >= 1, "need n_pub ≥ 1 (the constant-1 row)");
        let k = 1usize << m_log;
        assert!(
            k > n_pub,
            "need K ≥ n_pub + 1 (room for K-n original constraints)"
        );

        let num_vars = 2 * n_pub + m_witness;
        let original_k = k - n_pub;

        // --- Build z: 1, instance, real witness, aux (= squares of x) ---
        let mut z = vec![F::zero(); num_vars];
        z[0] = F::one();
        for i in 1..n_pub {
            z[i] = nonzero(rng);
        }
        for j in n_pub..n_pub + m_witness {
            z[j] = nonzero(rng);
        }
        for i in 0..n_pub {
            z[n_pub + m_witness + i] = z[i] * z[i];
        }

        // --- Build matrices ---
        let mut a_mat: Vec<Vec<(F, usize)>> = vec![Vec::new(); k];
        let mut b_mat: Vec<Vec<(F, usize)>> = vec![Vec::new(); k];

        // Original constraints: random A over witness columns, B derived.
        let witness_cols: Vec<usize> = (n_pub..num_vars).collect();
        for j in 0..original_k {
            // Pick a few random witness columns to populate A's row.
            let row_density = 3.min(witness_cols.len());
            let mut a_row_acc = F::zero();
            for c in &witness_cols[..row_density] {
                let coeff = F::rand(rng);
                a_mat[j].push((coeff, *c));
                a_row_acc += coeff * z[*c];
            }
            let target = a_row_acc * a_row_acc;
            // Place `target / z[c]` in column c so (Bz)[j] = target.
            let c = witness_cols[j % witness_cols.len()];
            b_mat[j].push((target * z[c].inverse().unwrap(), c));
        }

        // Instance-outlining constraints: A[K-n+i] = e_i, B[K-n+i] = e_{n+m+i}.
        for i in 0..n_pub {
            a_mat[original_k + i].push((F::one(), i));
            b_mat[original_k + i].push((F::one(), n_pub + m_witness + i));
        }

        // Sanity: (Az)^2 = Bz at every constraint.
        let mut z_a_evals = vec![F::zero(); k];
        let mut z_b_evals = vec![F::zero(); k];
        for j in 0..k {
            z_a_evals[j] = eval_row(&a_mat[j], &z);
            z_b_evals[j] = eval_row(&b_mat[j], &z);
            debug_assert_eq!(z_a_evals[j] * z_a_evals[j], z_b_evals[j]);
        }

        // x_padded = (x ∥ 0)
        let mut x_padded = vec![F::zero(); num_vars];
        x_padded[..n_pub].copy_from_slice(&z[..n_pub]);
        let mut x_a_evals = vec![F::zero(); k];
        let mut x_b_evals = vec![F::zero(); k];
        for j in 0..k {
            x_a_evals[j] = eval_row(&a_mat[j], &x_padded);
            x_b_evals[j] = eval_row(&b_mat[j], &x_padded);
        }

        Instance {
            k,
            instance_len: n_pub,
            num_vars,
            z,
            a_mat,
            b_mat,
            z_a_evals,
            z_b_evals,
            x_a_evals,
            x_b_evals,
        }
    }

    fn nonzero<F: Field, R: Rng>(rng: &mut R) -> F {
        loop {
            let v = F::rand(rng);
            if !v.is_zero() {
                return v;
            }
        }
    }

    pub(crate) fn eval_row<F: Field>(row: &[(F, usize)], z: &[F]) -> F {
        let mut acc = F::zero();
        for &(c, j) in row {
            acc += c * z[j];
        }
        acc
    }
}

// ---------------------------------------------------------------------------
// Zippel side: refactor of examples/pari/main.rs into the bench harness.
// ---------------------------------------------------------------------------

/// Zippel side of the comparison: compiles `examples/pari/pari.zippel`, builds
/// the matching SRS, and times the projected prover and verifier.
pub mod zippel_side {
    use super::*;
    use ark_ec::CurveGroup;
    use ark_ff::{Field, One, UniformRand, Zero};
    use ark_poly::{
        DenseUVPolynomial, EvaluationDomain, GeneralEvaluationDomain, Polynomial,
        univariate::DensePolynomial,
    };
    use ark_serialize::{CanonicalDeserialize, CanonicalSerialize};
    use backend::{ArkBls12_381, Backend, Value};
    use lang::id::{Tid, Vid};
    use share::Ctx;
    use std::path::PathBuf;
    use zippel::{
        CompileOptions, CompiledProtocol, CompiledProver, CompiledVerifier, ParsedSource,
    };

    type C = ArkBls12_381;
    type F = <C as Backend>::F;
    type G1 = <C as Backend>::G1;
    type G2 = <C as Backend>::G2;

    // Cached SRS artifact. Deterministic given `(test_rng seed, inst,
    // m_log, n_pub, num_vars)`. The bench reuses the same Instance
    // across the full thread sweep, so caching by `m_log` alone is safe
    // as long as inst_gen stays seeded with `ark_std::test_rng()` and
    // (n_pub, k_vars) stay fixed.
    #[derive(CanonicalSerialize, CanonicalDeserialize)]
    struct PariSrs {
        sigma_w: Vec<G1>,
        sigma_q: Vec<G1>,
        sigma_a: Vec<G1>,
        sigma_b: Vec<G1>,
        sigma_q_prime: Vec<G1>,
        alpha_g: G1,
        beta_g: G1,
        g_g1: G1,
        delta2_h: G2,
        tau_h: G2,
        h_g2: G2,
        omegas: Vec<F>,
        k_inv: F,
    }

    impl PariSrs {
        fn build(m_log: usize, n_pub: usize, num_vars: usize, inst: &super::Instance<F>) -> Self {
            let k = 1usize << m_log;
            let mut rng = ark_std::test_rng();
            let alpha = F::rand(&mut rng);
            let beta = F::rand(&mut rng);
            let delta2 = F::rand(&mut rng);
            let tau = F::rand(&mut rng);
            let g_g1: G1 = G1::rand(&mut rng);
            let h_g2: G2 = G2::rand(&mut rng);

            let domain = GeneralEvaluationDomain::<F>::new(k).expect("K-domain");

            let mut a_polys: Vec<DensePolynomial<F>> = Vec::with_capacity(num_vars);
            let mut b_polys: Vec<DensePolynomial<F>> = Vec::with_capacity(num_vars);
            for j in 0..num_vars {
                let mut a_col = vec![F::zero(); k];
                let mut b_col = vec![F::zero(); k];
                for i in 0..k {
                    for &(c, idx) in &inst.a_mat[i] {
                        if idx == j {
                            a_col[i] += c;
                        }
                    }
                    for &(c, idx) in &inst.b_mat[i] {
                        if idx == j {
                            b_col[i] += c;
                        }
                    }
                }
                a_polys.push(DensePolynomial::from_coefficients_vec(domain.ifft(&a_col)));
                b_polys.push(DensePolynomial::from_coefficients_vec(domain.ifft(&b_col)));
            }

            let delta2_inv = delta2.inverse().expect("delta2 != 0");
            let sigma_w: Vec<G1> = (n_pub..num_vars)
                .map(|i| {
                    let scalar = (alpha * a_polys[i].evaluate(&tau)
                        + beta * b_polys[i].evaluate(&tau))
                        * delta2_inv;
                    g_g1 * scalar
                })
                .collect();

            let tau_powers: Vec<F> = {
                let mut acc = F::one();
                (0..k)
                    .map(|_| {
                        let v = acc;
                        acc *= tau;
                        v
                    })
                    .collect()
            };
            let sigma_q: Vec<G1> = tau_powers
                .iter()
                .map(|t| g_g1 * (*t * delta2_inv))
                .collect();
            let sigma_a: Vec<G1> = tau_powers.iter().map(|t| g_g1 * (alpha * *t)).collect();
            let sigma_b: Vec<G1> = tau_powers.iter().map(|t| g_g1 * (beta * *t)).collect();
            let sigma_q_prime: Vec<G1> = tau_powers.iter().map(|t| g_g1 * *t).collect();

            let alpha_g: G1 = g_g1 * alpha;
            let beta_g: G1 = g_g1 * beta;
            let delta2_h: G2 = h_g2 * delta2;
            let tau_h: G2 = h_g2 * tau;

            let omega = domain.group_gen();
            let omegas: Vec<F> = (0..n_pub)
                .map(|i| omega.pow([(k - n_pub + i) as u64]))
                .collect();
            let k_inv = F::from(k as u64).inverse().unwrap();

            PariSrs {
                sigma_w,
                sigma_q,
                sigma_a,
                sigma_b,
                sigma_q_prime,
                alpha_g,
                beta_g,
                g_g1,
                delta2_h,
                tau_h,
                h_g2,
                omegas,
                k_inv,
            }
        }
    }

    /// Compiled PARI protocol plus its cached SRS, reused across the whole
    /// thread/size sweep.
    pub struct Setup {
        prover: CompiledProver<C>,
        verifier: CompiledVerifier<C>,
        m_log: usize,
        k: usize,
        n_pub: usize,
        _kmn: usize, // = num_vars - n_pub
        num_vars: usize,
        srs: PariSrs,
        compile_time: Vec<std::time::Duration>,
    }

    impl Setup {
        /// Compiles the PARI protocol at the given shape and loads (or builds
        /// and caches) the matching SRS for `inst`.
        ///
        /// # Panics
        /// Panics if the `K`-domain does not exist for `2^m_log`, if the SRS
        /// trapdoor `delta2` is zero, or if compilation of
        /// `examples/pari/pari.zippel` fails.
        pub fn new(m_log: usize, n_pub: usize, inst: &super::Instance<F>) -> Self {
            let k = 1usize << m_log;
            let num_vars = inst.num_vars;
            let kmn = num_vars - n_pub;
            let ((prover, verifier), compile_time) = crate::sample_compile(|| {
                let source = ParsedSource::load(
                    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
                        .join("..")
                        .join("examples/pari/pari.zippel"),
                )
                .expect("parse protocol");
                let mut sizes = Ctx::new();
                sizes.insert(&Tid::new("M"), &m_log);
                sizes.insert(&Tid::new("N"), &n_pub);
                sizes.insert(&Tid::new("KMN"), &kmn);
                let protocol: CompiledProtocol<C> = source
                    .compile(&sizes, CompileOptions::default())
                    .expect("compile protocol");
                (
                    protocol.project_prover(),
                    protocol.project_verifier().expect("project verifier"),
                )
            });

            let srs = crate::cache::load_or_build_canonical("pari_zippel_srs", m_log, || {
                PariSrs::build(m_log, n_pub, num_vars, inst)
            });

            Setup {
                prover,
                verifier,
                m_log,
                k,
                n_pub,
                _kmn: kmn,
                num_vars,
                srs,
                compile_time,
            }
        }

        /// Wall-clock time the `.zippel` source took to compile in [`Setup::new`].
        pub fn compile_time(&self) -> Vec<std::time::Duration> {
            self.compile_time.clone()
        }

        /// (prover graph node count, verifier graph node count).
        pub fn graph_sizes(&self) -> (usize, usize) {
            (
                self.prover.graph().node_count(),
                self.verifier.graph().node_count(),
            )
        }

        /// Runs the compiled prover and verifier [`crate::SAMPLES`] times each
        /// and returns every sample.
        ///
        /// # Panics
        /// Panics if `inst` does not match the shape this `Setup` was compiled
        /// for, if either graph fails to execute, or if verification fails.
        pub fn time_protocol(&mut self, inst: &super::Instance<F>) -> Timing {
            assert_eq!(inst.k, self.k);
            assert_eq!(inst.instance_len, self.n_pub);
            assert_eq!(inst.num_vars, self.num_vars);

            // Cheap per-call data derived from inst (element-wise
            // subtractions + slice clones). The expensive SRS bits live
            // in `self.srs`, built once in `Setup::new`.
            let x_vec: Vec<F> = inst.z[..self.n_pub].to_vec();
            let w_vec: Vec<F> = inst.z[self.n_pub..].to_vec();

            // The SRS goes in affine, as the native PARI keeps it: MSMs and
            // slices then work on 96-byte points, with no conversion first.
            let inputs = crate::harness_inputs([
                (Vid("w".to_string()), Value::vec_scalar(w_vec)),
                (Vid("x".to_string()), Value::vec_scalar(x_vec.clone())),
                (
                    Vid("omegas".to_string()),
                    Value::vec_scalar(self.srs.omegas.clone()),
                ),
                (
                    Vid("sigma_w".to_string()),
                    Value::vec_g1_affine(G1::normalize_batch(&self.srs.sigma_w)),
                ),
                (
                    Vid("sigma_q".to_string()),
                    Value::vec_g1_affine(G1::normalize_batch(&self.srs.sigma_q)),
                ),
                (
                    Vid("sigma_a".to_string()),
                    Value::vec_g1_affine(G1::normalize_batch(&self.srs.sigma_a)),
                ),
                (
                    Vid("sigma_b".to_string()),
                    Value::vec_g1_affine(G1::normalize_batch(&self.srs.sigma_b)),
                ),
                (
                    Vid("sigma_q_prime".to_string()),
                    Value::vec_g1_affine(G1::normalize_batch(&self.srs.sigma_q_prime)),
                ),
                (Vid("alpha_g".to_string()), Value::g1(self.srs.alpha_g)),
                (Vid("beta_g".to_string()), Value::g1(self.srs.beta_g)),
                (Vid("g_g1".to_string()), Value::g1(self.srs.g_g1)),
                (Vid("delta2_h".to_string()), Value::g2(self.srs.delta2_h)),
                (Vid("tau_h".to_string()), Value::g2(self.srs.tau_h)),
                (Vid("h_g2".to_string()), Value::g2(self.srs.h_g2)),
                (Vid("k_inv".to_string()), Value::Scalar(self.srs.k_inv)),
            ]);

            // The four sparse matrix-vector products (Az, Bz and their
            // instance parts) are computed inside each run, as the native
            // `prove_from_sr1cs` computes them inside its prover.
            let n_pub = self.n_pub;
            let (prove, prove_peak, proof) = crate::sample(|| {
                let mvm = |mat: &[Vec<(F, usize)>], v: &[F]| -> Vec<F> {
                    mat.iter()
                        .map(|row| super::inst_gen::eval_row(row, v))
                        .collect()
                };
                let mut x_padded = vec![F::zero(); inst.num_vars];
                x_padded[..n_pub].copy_from_slice(&inst.z[..n_pub]);
                let z_a = mvm(&inst.a_mat, &inst.z);
                let z_b = mvm(&inst.b_mat, &inst.z);
                let x_a = mvm(&inst.a_mat, &x_padded);
                let x_b = mvm(&inst.b_mat, &x_padded);
                let minus =
                    |z: &[F], x: &[F]| -> Vec<F> { z.iter().zip(x).map(|(z, x)| *z - x).collect() };
                let (w_a, w_b) = (minus(&z_a, &x_a), minus(&z_b, &x_b));
                let computed = [
                    ("z_a_evals", z_a),
                    ("z_b_evals", z_b),
                    ("w_a_evals", w_a),
                    ("w_b_evals", w_b),
                ]
                .map(|(name, v)| (Vid::from(name), Value::vec_scalar(v)));
                self.prover
                    .prove(crate::lend(&inputs).chain(computed))
                    .expect("run_prover failed")
            });
            let (verify, verify_peak, passed) =
                crate::sample_zippel_verifier(&self.verifier, &proof, &inputs);
            assert!(passed, "zippel PARI verification FAILED");
            Timing {
                prove,
                verify,
                prove_peak,
                verify_peak,
            }
        }

        /// `log_2` of the constraint count this setup was compiled for.
        pub fn m_log(&self) -> usize {
            self.m_log
        }
        /// Constraint-domain size `K = 2^m_log`.
        pub fn k(&self) -> usize {
            self.k
        }
    }
}

// ---------------------------------------------------------------------------
// Native side: wraps `pari_native` keygen/prove/verify.
// ---------------------------------------------------------------------------

pub mod native_side {
    //! Native PARI baseline: the upstream `pari` crate, vendored in-tree
    //! at `experiments/src/upstream/pari/`. Driven via the SR1CS-direct
    //! entry points (`Pari::keygen_from_sr1cs` / `Pari::prove_from_sr1cs`)
    //! so both sides prove the EXACT same SR1CS statement built by
    //! `super::inst_gen::build_random` — same K, same matrices, same z,
    //! same instance_len. No `ConstraintSynthesizer`, no `Sr1csAdapter`
    //! R1CS→SR1CS expansion, and (since instance_len = n_pub instead of
    //! K+1) the verifier's O(n) Lagrange shortcut runs over the small
    //! instance dimension just like the zippel verifier does.
    use super::{Instance, Timing};
    use crate::upstream::pari::{
        Pari,
        data_structures::{ProvingKey, VerifyingKey},
    };
    use ark_bls12_381::Bls12_381;
    use ark_ec::pairing::Pairing;
    use ark_serialize::CanonicalSerialize;
    use ark_std::rand::{SeedableRng, rngs::StdRng};

    type E = Bls12_381;
    type F = <E as Pairing>::ScalarField;

    /// Upstream PARI proving/verifying keys plus the SR1CS data they were
    /// generated from.
    pub struct Setup {
        instance_assignment: Vec<F>,
        witness_assignment: Vec<F>,
        instance_inputs: Vec<F>,
        a_mat: Vec<Vec<(F, usize)>>,
        b_mat: Vec<Vec<(F, usize)>>,
        pk: ProvingKey<E>,
        vk: VerifyingKey<E>,
    }

    impl Setup {
        /// Splits `inst.z` into instance/witness assignments and loads (or
        /// builds and caches) the upstream `(pk, vk)` pair for its matrices.
        ///
        /// # Panics
        /// Panics if `inst.instance_len` is zero, since the verifier input is
        /// the instance assignment with the constant-1 slot dropped.
        pub fn new(inst: &Instance<F>) -> Self {
            let instance_assignment = inst.z[..inst.instance_len].to_vec();
            let witness_assignment = inst.z[inst.instance_len..].to_vec();
            // Verifier's instance input is `instance_assignment[1..]` (the
            // constant-1 at position 0 is implicit) — matches upstream.
            let instance_inputs = instance_assignment[1..].to_vec();
            // Cache (pk, vk) — these depend only on the matrices and the
            // seeded rng. log_size = log_2(k).
            let log_size = inst.k.trailing_zeros() as usize;
            let (pk, vk) = crate::cache::load_or_build_canonical::<(
                crate::upstream::pari::data_structures::ProvingKey<E>,
                crate::upstream::pari::data_structures::VerifyingKey<E>,
            )>("pari_keys", log_size, || {
                let mut rng = StdRng::seed_from_u64(0xBEEF_u64);
                Pari::<E>::keygen_from_sr1cs(
                    &inst.a_mat,
                    &inst.b_mat,
                    inst.instance_len,
                    inst.num_vars,
                    &mut rng,
                )
            });
            Setup {
                instance_assignment,
                witness_assignment,
                instance_inputs,
                a_mat: inst.a_mat.clone(),
                b_mat: inst.b_mat.clone(),
                pk,
                vk,
            }
        }

        /// Times upstream prove/verify [`crate::SAMPLES`] times each; the
        /// prove timer includes the four sparse matrix-vector products.
        ///
        /// # Panics
        /// Panics if the upstream prover errors or if the resulting proof fails
        /// upstream verification.
        pub fn time_protocol(&self, _inst: &Instance<F>) -> Timing {
            let (prove, prove_peak, proof) = crate::sample(|| {
                Pari::<E>::prove_from_sr1cs(
                    &self.a_mat,
                    &self.b_mat,
                    &self.instance_assignment,
                    &self.witness_assignment,
                    &self.pk,
                )
                .expect("Pari::prove_from_sr1cs failed")
            });
            let (verify, verify_peak, passed) =
                crate::sample(|| Pari::<E>::verify(&proof, &self.vk, &self.instance_inputs));
            assert!(passed, "upstream PARI verification FAILED");

            Timing {
                prove,
                verify,
                prove_peak,
                verify_peak,
            }
        }

        /// Compressed serialized size, in bytes, of one upstream PARI proof.
        ///
        /// # Panics
        /// Panics if the upstream prover errors.
        pub fn proof_size(&self, _inst: &Instance<F>) -> usize {
            let proof = Pari::<E>::prove_from_sr1cs(
                &self.a_mat,
                &self.b_mat,
                &self.instance_assignment,
                &self.witness_assignment,
                &self.pk,
            )
            .expect("Pari::prove_from_sr1cs failed");
            proof.compressed_size()
        }
    }
}

// ---------------------------------------------------------------------------
// Cross-verification: on the native keys and at the same challenge, each
// verifier accepts the other's proof. (The native verifier panics on a bad
// proof, so only Zippel's is checked against a wrong one.)
// ---------------------------------------------------------------------------
#[cfg(test)]
mod cross_tests {
    use crate::cross::{Challenges, Direction};
    use crate::upstream::pari::{Pari, data_structures::Proof};
    use ark_bls12_381::{Bls12_381, Fr, G1Affine};
    use ark_ec::{AffineRepr, CurveGroup};
    use ark_ff::{Field, One};
    use ark_poly::EvaluationDomain;
    use ark_std::rand::{SeedableRng, rngs::StdRng};
    use backend::{ArkBls12_381, Value};

    /// The fixed challenges as PARI draws them: its transcript squeezes 24 bytes per
    /// challenge.
    fn challenges() -> Challenges<24> {
        Challenges::default().squeezing()
    }

    type V = Value<ArkBls12_381>;

    fn g1(v: &V) -> G1Affine {
        match v {
            Value::G1(g) => g.into_affine(),
            Value::G1Affine(g) => **g,
            _ => panic!("expected G1, got {v}"),
        }
    }
    fn scalar(v: &V) -> Fr {
        match v {
            Value::Scalar(f) => *f,
            _ => panic!("expected a scalar, got {v}"),
        }
    }

    #[test]
    fn native_prove_then_zippel_verify() {
        cross_verify(Direction::NativeToZippel);
    }

    #[test]
    fn zippel_prove_then_native_verify() {
        cross_verify(Direction::ZippelToNative);
    }

    fn cross_verify(direction: Direction) {
        let mut rng = StdRng::seed_from_u64(7);
        for (m_log, n_pub, m_witness) in [(3usize, 1usize, 4usize), (4, 2, 6), (5, 3, 10)] {
            let inst = super::inst_gen::build_random::<Fr, _>(m_log, n_pub, m_witness, &mut rng);
            let (k, n) = (inst.k, inst.instance_len);
            let (pk, vk) = Pari::<Bls12_381>::keygen_from_sr1cs(
                &inst.a_mat,
                &inst.b_mat,
                n,
                inst.num_vars,
                &mut rng,
            );
            let (x, w) = inst.z.split_at(n);
            let omega = vk.domain.group_gen();
            // Zippel's quotient basis has K entries; the native's K - 1 are all it uses.
            let sigma_q = [pk.sigma_q_comm.clone(), vec![G1Affine::zero()]].concat();
            let minus = |z: &[Fr], x: &[Fr]| z.iter().zip(x).map(|(z, x)| *z - x).collect();
            let (prover, verifier) = crate::cross::compile::<ArkBls12_381>(
                "pari",
                &[("M", m_log), ("N", n), ("KMN", inst.num_vars - n)],
            );
            let inputs = crate::harness_inputs([
                ("z_a_evals", Value::vec_scalar(inst.z_a_evals.clone())),
                ("z_b_evals", Value::vec_scalar(inst.z_b_evals.clone())),
                (
                    "w_a_evals",
                    Value::vec_scalar(minus(&inst.z_a_evals, &inst.x_a_evals)),
                ),
                (
                    "w_b_evals",
                    Value::vec_scalar(minus(&inst.z_b_evals, &inst.x_b_evals)),
                ),
                ("w", Value::vec_scalar(w.to_vec())),
                ("x", Value::vec_scalar(x.to_vec())),
                (
                    "omegas",
                    Value::vec_scalar((0..n).map(|i| omega.pow([(k - n + i) as u64])).collect()),
                ),
                ("sigma_w", Value::vec_g1_affine(pk.sigma.clone())),
                ("sigma_q", Value::vec_g1_affine(sigma_q)),
                ("sigma_a", Value::vec_g1_affine(pk.sigma_a.clone())),
                ("sigma_b", Value::vec_g1_affine(pk.sigma_b.clone())),
                (
                    "sigma_q_prime",
                    Value::vec_g1_affine(pk.sigma_q_opening.clone()),
                ),
                ("alpha_g", Value::g1_affine(vk.alpha_g)),
                ("beta_g", Value::g1_affine(vk.beta_g)),
                ("g_g1", Value::g1_affine(vk.g)),
                ("delta2_h", Value::g2_affine(vk.delta_two_h)),
                ("tau_h", Value::g2_affine(vk.tau_h)),
                ("h_g2", Value::g2_affine(vk.h)),
                (
                    "k_inv",
                    Value::Scalar(Fr::from(k as u64).inverse().unwrap()),
                ),
            ]);

            match direction {
                Direction::NativeToZippel => {
                    let native =
                        Pari::<Bls12_381>::prove_from_sr1cs(&inst.a_mat, &inst.b_mat, x, w, &pk)
                            .unwrap();
                    let native = vec![
                        Value::g1_affine(native.t_g),
                        Value::Scalar(native.v_a),
                        Value::Scalar(native.v_b),
                        Value::g1_affine(native.u_g),
                    ];
                    assert!(
                        verifier
                            .verify_with(
                                native.clone(),
                                crate::lend(&inputs),
                                &mut challenges()
                            )
                            .unwrap(),
                        "K = {k}: Zippel rejects the native proof"
                    );
                    let mut wrong = native;
                    wrong[1] = Value::Scalar(scalar(&wrong[1]) + Fr::one());
                    assert!(
                        !verifier
                            .verify_with(wrong, crate::lend(&inputs), &mut challenges())
                            .unwrap(),
                        "K = {k}: Zippel accepts a wrong v_a"
                    );
                }
                Direction::ZippelToNative => {
                    let ours = prover
                        .prove_with(crate::lend(&inputs), &mut challenges())
                        .unwrap();
                    assert_eq!(ours.len(), 4, "K = {k}: Zippel's message count");
                    let proof = Proof {
                        t_g: g1(&ours[0]),
                        u_g: g1(&ours[3]),
                        v_a: scalar(&ours[1]),
                        v_b: scalar(&ours[2]),
                    };
                    assert!(
                        Pari::<Bls12_381>::verify(&proof, &vk, &x[1..]),
                        "K = {k}: the native verifier rejects Zippel's proof"
                    );
                }
            }
        }
    }
}
