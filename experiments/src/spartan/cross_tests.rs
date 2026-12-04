use backend::{Backend, Field, Value};

fn corrupt_response<C: Backend>(proof: &mut [Value<C>]) {
    let Some(Value::Scalar(response)) = proof.last_mut() else {
        panic!("expected a final scalar response");
    };
    *response += C::F::one();
}

/// The conversion and cross-verification code both upstream Spartans share. Their proofs
/// have the same fields with types from different crates, so it is written once and expanded
/// in each module, where `native`, the `Native*` and proof types, `HAS_PCS_BATCHING`, `V`, the
/// `Target` backends, the `group`/`scalar` conversions and `setup` are defined.
macro_rules! shared_cross_tests {
    () => {
        use crate::cross::{Challenges, Direction};
        use lang::id::Vid;
        use zippel::runtime::Challenger;

        // ark-spartan's older PCS omits libspartan's random-base challenge. Its
        // proof is the rho=1 specialization; do not consume a native draw for it.
        struct SpartanChallenges {
            sequence: Challenges,
            draws: usize,
            pcs_batching_index: usize,
        }
        impl SpartanChallenges {
            fn new(m: usize) -> Self {
                Self {
                    sequence: Challenges::default(),
                    draws: 0,
                    pcs_batching_index: 9 * m + 6,
                }
            }
        }
        impl<C: Target> Challenger<C> for SpartanChallenges {
            fn instance(&mut self, _: &V<C>, _: &backend::ATyp) {}
            fn message(&mut self, _: &V<C>, _: &backend::ATyp) {}
            fn challenge(&mut self) -> V<C> {
                let index = self.draws;
                self.draws += 1;
                if !HAS_PCS_BATCHING && index == self.pcs_batching_index {
                    Value::Scalar(<C::F as backend::Field>::one())
                } else {
                    <Challenges as Challenger<C>>::challenge(&mut self.sequence)
                }
            }
        }

        fn group_values<C: Target>(values: Vec<V<C>>) -> V<C> {
            Value::vec_g1(
                values
                    .into_iter()
                    .map(|v| match v {
                        Value::G1(g) => *g,
                        _ => unreachable!("group conversion produces G1 values"),
                    })
                    .collect(),
            )
        }

        fn scalar_vec<C: Target>(fs: &[NativeScalar]) -> V<C> {
            Value::vec_scalar(
                fs.iter()
                    .map(|f| match scalar::<C>(f) {
                        Value::Scalar(f) => f,
                        _ => unreachable!(),
                    })
                    .collect(),
            )
        }
        fn group_vec<C: Target>(gs: &[NativeGroup]) -> V<C> {
            group_values(gs.iter().map(group).collect())
        }

        fn append_sumcheck<C: Target>(out: &mut Vec<V<C>>, sc: &SumcheckProof) {
            for i in 0..sc.proofs.len() {
                let p = &sc.proofs[i];
                out.extend([
                    group(&sc.comm_polys[i]),
                    group(&sc.comm_evals[i]),
                    group(&p.delta),
                    group(&p.beta),
                    scalar_vec(&p.z),
                    scalar(&p.z_delta),
                    scalar(&p.z_beta),
                ]);
            }
        }

        fn as_zippel<C: Target>(p: &NativeNizk) -> Vec<V<C>> {
            let p = &p.r1cs_sat_proof;
            let mut out = vec![group_vec(&p.comm_vars.C)];
            append_sumcheck(&mut out, &p.sc_proof_phase1);
            let (a, b, c, prod) = &p.claims_phase2;
            let (know, product) = &p.pok_claims_phase2;
            out.extend([
                group(c),
                group(&know.alpha),
                scalar(&know.z1),
                scalar(&know.z2),
                group(a),
                group(b),
                group(prod),
                group(&product.alpha),
                group(&product.beta),
                group(&product.delta),
            ]);
            out.extend(product.z.iter().map(scalar));
            out.extend([
                group(&p.proof_eq_sc_phase1.alpha),
                scalar(&p.proof_eq_sc_phase1.z),
            ]);
            append_sumcheck(&mut out, &p.sc_proof_phase2);
            out.push(group(&p.comm_vars_at_ry));
            let eval = &p.proof_eval_vars_at_ry.proof;
            let bullet = &eval.bullet_reduction_proof;
            for (l, r) in bullet.L_vec.iter().zip(&bullet.R_vec) {
                out.extend([group(l), group(r)]);
            }
            out.extend([
                group(&eval.delta),
                group(&eval.beta),
                scalar(&eval.z1),
                scalar(&eval.z2),
                group(&p.proof_eq_sc_phase2.alpha),
                scalar(&p.proof_eq_sc_phase2.z),
            ]);
            out
        }

        struct Messages<'a, C: Backend>(std::slice::Iter<'a, V<C>>);
        impl<C: Target> Messages<'_, C> {
            fn group(&mut self) -> NativeGroup {
                native_group(self.0.next().expect("group message"))
            }
            fn scalar(&mut self) -> NativeScalar {
                native_scalar(self.0.next().expect("scalar message"))
            }
            fn scalars(&mut self) -> Vec<NativeScalar> {
                match self.0.next().expect("scalar vector") {
                    Value::VecScalar(fs) => fs
                        .iter()
                        .map(|f| native_scalar::<C>(&Value::Scalar(*f)))
                        .collect(),
                    v => panic!("expected scalar vector, got {v}"),
                }
            }
            fn groups(&mut self) -> Vec<NativeGroup> {
                match self.0.next().expect("group vector") {
                    Value::Vec(vs) => vs.iter().map(native_group).collect(),
                    Value::VecG1(gs) => gs
                        .iter()
                        .map(|g| native_group::<C>(&Value::g1(*g)))
                        .collect(),
                    Value::VecG1Affine(gs) => gs
                        .iter()
                        .map(|g| native_group::<C>(&Value::g1_affine(*g)))
                        .collect(),
                    v => panic!("expected group vector, got {v}"),
                }
            }
            fn sumcheck(&mut self, m: usize) -> SumcheckProof {
                let (mut comm_polys, mut comm_evals, mut proofs) =
                    (Vec::new(), Vec::new(), Vec::new());
                for _ in 0..m {
                    comm_polys.push(self.group());
                    comm_evals.push(self.group());
                    proofs.push(DotProductProof {
                        delta: self.group(),
                        beta: self.group(),
                        z: self.scalars(),
                        z_delta: self.scalar(),
                        z_beta: self.scalar(),
                    });
                }
                SumcheckProof {
                    comm_polys,
                    comm_evals,
                    proofs,
                }
            }
        }

        fn points<C: Target>(m: usize) -> (Vec<NativeScalar>, Vec<NativeScalar>) {
            let mut seq = Challenges::default();
            let mut next =
                || native_scalar::<C>(&<Challenges as Challenger<C>>::challenge(&mut seq));
            for _ in 0..m {
                next();
            }
            let rx = (0..m)
                .map(|_| {
                    let r = next();
                    for _ in 0..3 {
                        next();
                    }
                    r
                })
                .collect();
            // Knowledge, product and equality proofs, then the A/B/C coefficients.
            for _ in 0..6 {
                next();
            }
            let ry = (0..m)
                .map(|_| {
                    let r = next();
                    for _ in 0..3 {
                        next();
                    }
                    r
                })
                .collect();
            (rx, ry)
        }

        fn as_native<C: Target>(messages: &[V<C>], m: usize) -> NativeNizk {
            let mut r = Messages(messages.iter());
            let comm_vars = PolyCommitment { C: r.groups() };
            let sc_proof_phase1 = r.sumcheck(m);
            let c = r.group();
            let know = KnowledgeProof {
                alpha: r.group(),
                z1: r.scalar(),
                z2: r.scalar(),
            };
            let (a, b, prod) = (r.group(), r.group(), r.group());
            let product = ProductProof {
                alpha: r.group(),
                beta: r.group(),
                delta: r.group(),
                z: std::array::from_fn(|_| r.scalar()),
            };
            let proof_eq_sc_phase1 = EqualityProof {
                alpha: r.group(),
                z: r.scalar(),
            };
            let sc_proof_phase2 = r.sumcheck(m);
            let comm_vars_at_ry = r.group();
            let (mut ls, mut rs) = (Vec::new(), Vec::new());
            for _ in 0..m - 1 - (m - 1) / 2 {
                ls.push(r.group());
                rs.push(r.group());
            }
            let proof_eval_vars_at_ry = PolyEvalProof {
                proof: DotProductProofLog {
                    bullet_reduction_proof: BulletReductionProof {
                        L_vec: ls,
                        R_vec: rs,
                    },
                    delta: r.group(),
                    beta: r.group(),
                    z1: r.scalar(),
                    z2: r.scalar(),
                },
            };
            let proof_eq_sc_phase2 = EqualityProof {
                alpha: r.group(),
                z: r.scalar(),
            };
            assert!(r.0.next().is_none(), "unconsumed Zippel proof messages");
            NativeNizk {
                r1cs_sat_proof: R1csProof {
                    comm_vars,
                    sc_proof_phase1,
                    claims_phase2: (a, b, c, prod),
                    pok_claims_phase2: (know, product),
                    proof_eq_sc_phase1,
                    sc_proof_phase2,
                    comm_vars_at_ry,
                    proof_eval_vars_at_ry,
                    proof_eq_sc_phase2,
                },
                r: points::<C>(m),
            }
        }

        fn cross_verify<C: Target>(direction: Direction) {
            for m in [3usize, 4, 5] {
                let (mut inputs, products) = super::super::make_inputs::<C>(m);
                let (inst, gens, vars, io) = setup(m, &mut inputs, &products);
                let (prover, verifier) = crate::cross::compile::<C>("spartan", &[("M", m)]);
                let [az, bz, cz] = products.products();
                for (name, v) in [("az", az), ("bz", bz), ("cz", cz)] {
                    inputs.insert(Vid::from(name), Value::vec_scalar(v));
                }
                match direction {
                    Direction::NativeToZippel => {
                        let native =
                            NativeNizk::prove(&inst, vars, &io, &gens, &mut Challenges::default());
                        assert!(
                            native
                                .verify(&inst, &io, &mut Challenges::default(), &gens)
                                .is_ok()
                        );
                        let proof = as_zippel::<C>(&native);
                        assert!(
                            verifier
                                .verify_with(
                                    proof.clone(),
                                    crate::lend(&inputs),
                                    &mut SpartanChallenges::new(m)
                                )
                                .unwrap(),
                            "M={m}: Zippel rejects native proof"
                        );
                        let mut wrong = proof;
                        super::corrupt_response::<C>(&mut wrong);
                        assert!(
                            !verifier
                                .verify_with(
                                    wrong,
                                    crate::lend(&inputs),
                                    &mut SpartanChallenges::new(m)
                                )
                                .unwrap(),
                            "M={m}: Zippel accepts corrupted native proof"
                        );
                    }
                    Direction::ZippelToNative => {
                        let proof = prover
                            .prove_with(crate::lend(&inputs), &mut SpartanChallenges::new(m))
                            .unwrap();
                        let native = as_native(&proof, m);
                        assert!(
                            native
                                .verify(&inst, &io, &mut Challenges::default(), &gens)
                                .is_ok(),
                            "M={m}: native rejects Zippel proof"
                        );
                        let mut wrong = proof;
                        super::corrupt_response(&mut wrong);
                        assert!(
                            as_native(&wrong, m)
                                .verify(&inst, &io, &mut Challenges::default(), &gens)
                                .is_err(),
                            "M={m}: native accepts corrupted Zippel proof"
                        );
                    }
                }
            }
        }
    };
}

mod ark {
    const HAS_PCS_BATCHING: bool = false;
    use crate::upstream::ark_spartan as native;
    use backend::{ArkCurve25519, Backend, Value};
    type G = <ArkCurve25519 as Backend>::G1;
    type F = <ArkCurve25519 as Backend>::F;
    type V<C> = Value<C>;

    /// The backend ark-spartan's proofs live on: its group and field are this crate's.
    trait Target: Backend<G1 = G, F = F> {}
    impl Target for ArkCurve25519 {}

    type NativeNizk = native::NIZK<G>;
    type NativeInstance = native::Instance<F>;
    type NativeGens = native::NIZKGens<G>;
    type NativeVars = native::VarsAssignment<F>;
    type NativeInputs = native::InputsAssignment<F>;
    type NativeGroup = G;
    type NativeScalar = F;
    type R1csProof = native::r1csproof::R1CSProof<G>;
    type SumcheckProof = native::sumcheck::ZKSumcheckInstanceProof<G>;
    type PolyCommitment = native::dense_mlpoly::PolyCommitment<G>;
    type PolyEvalProof = native::dense_mlpoly::PolyEvalProof<G>;
    type KnowledgeProof = native::nizk::KnowledgeProof<G>;
    type ProductProof = native::nizk::ProductProof<G>;
    type EqualityProof = native::nizk::EqualityProof<G>;
    type DotProductProof = native::nizk::DotProductProof<G>;
    type DotProductProofLog = native::nizk::DotProductProofLog<G>;
    type BulletReductionProof = native::nizk::bullet::BulletReductionProof<G>;

    fn group<C: Target>(g: &G) -> V<C> {
        Value::g1(*g)
    }
    fn native_group<C: Target>(v: &V<C>) -> G {
        match v {
            Value::G1(g) => **g,
            Value::G1Affine(g) => (**g).into(),
            _ => panic!("expected group element, got {v}"),
        }
    }
    fn scalar<C: Target>(f: &F) -> V<C> {
        Value::Scalar(*f)
    }
    fn native_scalar<C: Target>(v: &V<C>) -> F {
        match v {
            Value::Scalar(f) => *f,
            _ => panic!("expected scalar, got {v}"),
        }
    }

    fn setup<C: Target>(
        m: usize,
        inputs: &mut std::collections::HashMap<lang::id::Vid, V<C>>,
        products: &super::super::MatVec<F>,
    ) -> (NativeInstance, NativeGens, NativeVars, NativeInputs) {
        let n = 1 << m;
        let nw = n / 2;
        let inst = NativeInstance::new(
            n,
            nw,
            nw - 1,
            &products.mats[0],
            &products.mats[1],
            &products.mats[2],
        )
        .unwrap();
        let vars = NativeVars::new(&products.z[..nw]).unwrap();
        let io = NativeInputs::new(&products.z[nw + 1..]).unwrap();
        assert!(inst.is_sat(&vars, &io).unwrap());
        let gens = NativeGens::new(n, nw, nw - 1);
        let pc = &gens.gens_r1cs_sat.gens_pc.gens;
        let sc = &gens.gens_r1cs_sat.gens_sc;
        inputs.extend(
            [
                (
                    "g_vec_w",
                    group_values(pc.gens_n.G.iter().map(group).collect()),
                ),
                ("g_1", group(&pc.gens_1.G[0])),
                ("h_1", group(&pc.gens_1.h)),
                ("g_3", group_values(sc.gens_3.G.iter().map(group).collect())),
                ("h_3", group(&sc.gens_3.h)),
                ("g_4", group_values(sc.gens_4.G.iter().map(group).collect())),
                ("h_4", group(&sc.gens_4.h)),
            ]
            .map(|(name, value)| (Vid::from(name), value)),
        );
        (inst, gens, vars, io)
    }

    shared_cross_tests!();

    #[test]
    fn native_prove_then_zippel_verify() {
        cross_verify::<ArkCurve25519>(Direction::NativeToZippel);
    }
    #[test]
    fn zippel_prove_then_native_verify() {
        cross_verify::<ArkCurve25519>(Direction::ZippelToNative);
    }
}

mod libspartan {
    const HAS_PCS_BATCHING: bool = true;
    use crate::upstream::libspartan as native;
    use backend::{ArkFrRistretto, Backend, DalekRistretto, Field, Group, Value};
    use curve25519_dalek::ristretto::CompressedRistretto;
    type V<C> = Value<C>;

    /// A backend on curve25519-dalek 5's Ristretto group; libspartan's dalek 4 points
    /// enter it by their compressed bytes.
    trait Target: Backend {
        fn point(p: curve25519_dalek_5::RistrettoPoint) -> Self::G1;
    }
    impl Target for DalekRistretto {
        fn point(p: curve25519_dalek_5::RistrettoPoint) -> Self::G1 {
            backend::backends::ff_group::FfPoint::new(p)
        }
    }
    impl Target for ArkFrRistretto {
        fn point(p: curve25519_dalek_5::RistrettoPoint) -> Self::G1 {
            backend::backends::hybrid::ArkFrRistrettoPoint::new(p)
        }
    }
    type NativeNizk = native::NIZK;
    type NativeInstance = native::Instance;
    type NativeGens = native::NIZKGens;
    type NativeVars = native::VarsAssignment;
    type NativeInputs = native::InputsAssignment;
    type NativeGroup = CompressedRistretto;
    type NativeScalar = native::scalar::Scalar;
    use native::dense_mlpoly::{PolyCommitment, PolyEvalProof};
    use native::nizk::bullet::BulletReductionProof;
    use native::nizk::{
        DotProductProof, DotProductProofLog, EqualityProof, KnowledgeProof, ProductProof,
    };
    use native::r1csproof::R1CSProof as R1csProof;
    use native::sumcheck::ZKSumcheckInstanceProof as SumcheckProof;

    fn group<C: Target>(g: &NativeGroup) -> V<C> {
        let p = curve25519_dalek_5::ristretto::CompressedRistretto(g.to_bytes())
            .decompress()
            .unwrap();
        Value::g1(C::point(p))
    }
    fn native_group<C: Target>(v: &V<C>) -> NativeGroup {
        let mut bytes = Vec::new();
        match v {
            Value::G1(g) => g.write_bytes(&mut bytes),
            Value::G1Affine(g) => C::G1::write_affine_bytes(g, &mut bytes),
            _ => panic!("expected group element, got {v}"),
        }
        CompressedRistretto(bytes.try_into().unwrap())
    }
    fn scalar<C: Target>(f: &NativeScalar) -> V<C> {
        Value::Scalar(C::F::from_le_bytes_mod_order(&f.to_bytes()))
    }
    fn native_scalar<C: Target>(v: &V<C>) -> NativeScalar {
        let mut bytes = Vec::new();
        match v {
            Value::Scalar(f) => f.write_bytes(&mut bytes),
            _ => panic!("expected scalar, got {v}"),
        }
        NativeScalar::from_bytes(&bytes.try_into().unwrap()).unwrap()
    }
    fn bytes<F: Field>(f: &F) -> [u8; 32] {
        let mut bytes = Vec::new();
        f.write_bytes(&mut bytes);
        bytes.try_into().unwrap()
    }

    fn setup<C: Target>(
        m: usize,
        inputs: &mut std::collections::HashMap<lang::id::Vid, V<C>>,
        products: &super::super::MatVec<C::F>,
    ) -> (NativeInstance, NativeGens, NativeVars, NativeInputs) {
        let n = 1 << m;
        let nw = n / 2;
        let mats = products.mats.each_ref().map(|mat| {
            mat.iter()
                .map(|&(r, c, f)| (r, c, bytes(&f)))
                .collect::<Vec<_>>()
        });
        let inst = NativeInstance::new(n, nw, nw - 1, &mats[0], &mats[1], &mats[2]).unwrap();
        let vars =
            NativeVars::new(&products.z[..nw].iter().map(bytes).collect::<Vec<_>>()).unwrap();
        let io =
            NativeInputs::new(&products.z[nw + 1..].iter().map(bytes).collect::<Vec<_>>()).unwrap();
        assert!(inst.is_sat(&vars, &io).unwrap());
        let gens = NativeGens::new(n, nw, nw - 1);
        let pc = &gens.gens_r1cs_sat.gens_pc.gens;
        let sc = &gens.gens_r1cs_sat.gens_sc;
        inputs.extend(
            [
                (
                    "g_vec_w",
                    group_values(pc.gens_n.G.iter().map(|g| group(&g.compress())).collect()),
                ),
                ("g_1", group(&pc.gens_1.G[0].compress())),
                ("h_1", group(&pc.gens_1.h.compress())),
                (
                    "g_3",
                    group_values(sc.gens_3.G.iter().map(|g| group(&g.compress())).collect()),
                ),
                ("h_3", group(&sc.gens_3.h.compress())),
                (
                    "g_4",
                    group_values(sc.gens_4.G.iter().map(|g| group(&g.compress())).collect()),
                ),
                ("h_4", group(&sc.gens_4.h.compress())),
            ]
            .map(|(name, value)| (Vid::from(name), value)),
        );
        (inst, gens, vars, io)
    }

    shared_cross_tests!();

    #[test]
    fn native_prove_then_zippel_verify() {
        cross_verify::<DalekRistretto>(Direction::NativeToZippel);
        cross_verify::<ArkFrRistretto>(Direction::NativeToZippel);
    }
    #[test]
    fn zippel_prove_then_native_verify() {
        cross_verify::<DalekRistretto>(Direction::ZippelToNative);
        cross_verify::<ArkFrRistretto>(Direction::ZippelToNative);
    }
}
