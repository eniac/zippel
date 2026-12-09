//! Tests of `eval_op`: single operations, and graphs lowered from Zippel source or built by
//! hand, executed node by node and checked against the operators' semantics.

mod algebraic_properties;
mod cross_type_properties;
mod helpers;
mod op_tests;
mod polynomial_laws;
mod reduce_map_tests;

use super::*;
use backend::ArkBn254;
use backend::ir::op::mk;
use rand::rngs::ThreadRng;

type Fr = <ArkBn254 as Backend>::F;
type TestValue = Value<ArkBn254>;

#[test]
fn test_eval_value() {
    let op = mk::<ArkBn254>(Op::Value(TestValue::Scalar(Fr::from(42))));
    let env = HashMap::new();
    let mut rng = ThreadRng::default();
    let mut check_sink = Vec::new();
    let result = eval_op(&op, &env, &mut rng, &mut check_sink).unwrap();
    assert_eq!(result, TestValue::Scalar(Fr::from(42)));
}

/// `==` on vectors evaluates to one `Bool` over all elements, nested or not, and `!=` to
/// its negation.
#[test]
fn test_eval_vector_equality_is_single_bool() {
    let scalars = |xs: &[u64]| TestValue::vec_scalar(xs.iter().map(|&x| Fr::from(x)).collect());
    let compare = |bin: BinOp, a: TestValue, b: TestValue| {
        let op = mk::<ArkBn254>(Op::Bin(
            bin,
            mk::<ArkBn254>(Op::Value(a)),
            mk::<ArkBn254>(Op::Value(b)),
            ATyp::bool(),
        ));
        let mut check_sink = Vec::new();
        let env = HashMap::new();
        eval_op(&op, &env, &mut ThreadRng::default(), &mut check_sink).unwrap()
    };
    let equ = |a, b| compare(BinOp::Equ, a, b);

    assert_eq!(
        equ(scalars(&[1, 2, 3]), scalars(&[1, 2, 3])),
        TestValue::Bool(true)
    );
    assert_eq!(
        equ(scalars(&[1, 2, 3]), scalars(&[1, 2, 4])),
        TestValue::Bool(false)
    );

    let nested = |last: u64| TestValue::Vec(vec![scalars(&[1, 2]), scalars(&[3, last])].into());
    assert_eq!(equ(nested(4), nested(4)), TestValue::Bool(true));
    assert_eq!(equ(nested(4), nested(5)), TestValue::Bool(false));

    let neq = |a, b| compare(BinOp::Neq, a, b);
    assert_eq!(neq(nested(4), nested(4)), TestValue::Bool(false));
    assert_eq!(neq(nested(4), nested(5)), TestValue::Bool(true));
}

/// An rng whose first `zeros` words are zero and whose later words are one,
/// so that its first scalar is zero.
struct ZeroFirst {
    zeros: usize,
}

impl RngCore for ZeroFirst {
    fn next_u32(&mut self) -> u32 {
        u32::try_from(self.next_u64()).unwrap()
    }

    fn next_u64(&mut self) -> u64 {
        if self.zeros == 0 {
            1
        } else {
            self.zeros -= 1;
            0
        }
    }

    fn fill_bytes(&mut self, dest: &mut [u8]) {
        for chunk in dest.chunks_mut(8) {
            chunk.copy_from_slice(&self.next_u64().to_le_bytes()[..chunk.len()]);
        }
    }

    fn try_fill_bytes(&mut self, dest: &mut [u8]) -> Result<(), rand::Error> {
        self.fill_bytes(dest);
        Ok(())
    }
}

/// A sample that excludes zero, as `*` or as a value, is resampled until
/// it is nonzero; a plain one may be zero.
#[test]
fn test_eval_nonzero_sample_resamples_zero() {
    let sample = |op: GOp<ArkBn254>| {
        let mut rng = ZeroFirst { zeros: 4 };
        eval_op(
            &mk::<ArkBn254>(op),
            &HashMap::new(),
            &mut rng,
            &mut Vec::new(),
        )
        .unwrap()
    };
    let zero = mk::<ArkBn254>(Op::Value(Value::VecScalar(
        vec![<ArkBn254 as Backend>::F::zero()].into(),
    )));
    for exclusion in [None, Some(Exclusion::Values(zero))] {
        for op in [
            Op::Random(ATyp::scalar(), exclusion.clone()),
            Op::Challenge(ATyp::scalar(), exclusion.clone()),
        ] {
            assert_eq!(sample(op).is_zero(), exclusion.is_none());
        }
    }
}
