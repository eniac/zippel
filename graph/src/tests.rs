//! Tests of the crate root (graph equality up to isomorphism) and helpers that build graphs
//! by hand for the tests of every module; `runtime` executes lowered graphs in its own tests.

use crate::dep::Dep;
use crate::node::ArgKind;
use crate::{GOp, Node, Ref, UDag, mk};
use backend::{ABase, ATyp, ArkBls12_381, Backend, Field, Value};
use lang::ast::BinOp;
use lang::id::Vid;
use lang::typ::{Nothing, Qualifier};
use petgraph::graph::NodeIndex;

/// Type alias for test configuration (BLS12-381 curve)
pub type TestConfig = ArkBls12_381;

/// Helper to create a simple DAG for testing operations
pub struct GraphBuilder<C: Backend> {
    dag: UDag<C>,
    input_node: NodeIndex,
}

impl<C: Backend> GraphBuilder<C> {
    /// Create a new graph builder with an input node
    pub fn new() -> Self {
        let mut dag = UDag::new();
        let input_node = dag.add_node(Node::Inp(Vid::from("inputs")), 0..0);
        GraphBuilder { dag, input_node }
    }

    /// Add a variable input as an `Arg` node connected to the input marker.
    pub fn add_input(&mut self, name: &str, typ: ATyp) -> Ref {
        let vid = Vid::from(name);
        let arg = self.dag.add_node(
            Node::Arg(vid, typ, Qualifier::Witness, ArgKind::Input),
            0..0,
        );
        self.dag.add_edge(self.input_node, arg, Dep::data());
        Ref(arg)
    }

    /// Add an operation node to the graph
    pub fn add_op(&mut self, op: GOp<C>) -> Ref {
        use crate::DepType;
        let hop = mk::<C>(op.clone());
        let node = self.dag.add_node(Node::Op(hop, Nothing), 0..0);
        // Add edges from dependencies to this node
        self.dag.add_edges(DepType::Data, node, op);
        Ref(node)
    }

    /// Build and return the DAG
    pub fn build(self) -> UDag<C> {
        self.dag
    }
}

/// Create a scalar field value for testing
pub fn scalar<C: Backend>(n: u64) -> Value<C> {
    Value::Scalar(C::F::from_usize(n as usize))
}

/// Create a zero scalar
pub fn zero_scalar<C: Backend>() -> Value<C> {
    Value::Scalar(C::F::zero())
}

/// Create a one scalar
pub fn one_scalar<C: Backend>() -> Value<C> {
    Value::Scalar(C::F::one())
}

/// Compare two values for equality (within epsilon for floating point)
pub fn values_equal<C: Backend>(a: &Value<C>, b: &Value<C>) -> bool {
    match (a, b) {
        (Value::Scalar(a), Value::Scalar(b)) => a == b,
        (Value::G1(a), Value::G1(b)) => a == b,
        (Value::G2(a), Value::G2(b)) => a == b,
        (Value::GT(a), Value::GT(b)) => a == b,
        (Value::VecScalar(a), Value::VecScalar(b)) => {
            a.len() == b.len() && a.iter().zip(b.iter()).all(|(x, y)| x == y)
        }
        (Value::VecG1(a), Value::VecG1(b)) => {
            a.len() == b.len() && a.iter().zip(b.iter()).all(|(x, y)| x == y)
        }
        (Value::VecG2(a), Value::VecG2(b)) => {
            a.len() == b.len() && a.iter().zip(b.iter()).all(|(x, y)| x == y)
        }
        (Value::VecGT(a), Value::VecGT(b)) => {
            a.len() == b.len() && a.iter().zip(b.iter()).all(|(x, y)| x == y)
        }
        (Value::Vec(a), Value::Vec(b)) => {
            a.len() == b.len() && a.iter().zip(b.iter()).all(|(x, y)| values_equal(x, y))
        }
        _ => false,
    }
}

#[test]
fn test_graph_builder_basic() {
    let mut builder = GraphBuilder::<TestConfig>::new();
    let _a_ref = builder.add_input("a", ATyp::scalar());
    let _b_ref = builder.add_input("b", ATyp::scalar());

    let dag = builder.build();
    // 1 Inp node + 2 Arg nodes (one per input)
    assert_eq!(dag.node_count(), 3);
}

#[test]
fn test_scalar_creation() {
    let s: Value<TestConfig> = scalar(42);
    let zero: Value<TestConfig> = zero_scalar();
    let one: Value<TestConfig> = one_scalar();

    assert!(!values_equal(&s, &zero));
    assert!(!values_equal(&s, &one));
}

/// Build a simple graph: input(x, y) → add(x, y)
fn make_add_graph() -> UDag<TestConfig> {
    let mut builder: GraphBuilder<TestConfig> = GraphBuilder::new();
    let x = builder.add_input("x", ATyp::scalar());
    let y = builder.add_input("y", ATyp::scalar());
    let _sum = builder.add_op(GOp::bin(
        BinOp::Add,
        GOp::Ref(x, ATyp::scalar()),
        GOp::Ref(y, ATyp::scalar()),
        ATyp::scalar(),
    ));
    builder.build()
}

/// Build a simple graph: input(x, y) → mul(x, y)
fn make_mul_graph() -> UDag<TestConfig> {
    let mut builder: GraphBuilder<TestConfig> = GraphBuilder::new();
    let x = builder.add_input("x", ATyp::scalar());
    let y = builder.add_input("y", ATyp::scalar());
    let _prod = builder.add_op(GOp::bin(
        BinOp::Mul,
        GOp::Ref(x, ATyp::scalar()),
        GOp::Ref(y, ATyp::scalar()),
        ATyp::scalar(),
    ));
    builder.build()
}

/// Build a chain: input(x) → add(x, x) → mul(result, result)
fn make_chain_graph() -> UDag<TestConfig> {
    let mut builder: GraphBuilder<TestConfig> = GraphBuilder::new();
    let x = builder.add_input("x", ATyp::scalar());
    let sum = builder.add_op(GOp::bin(
        BinOp::Add,
        GOp::Ref(x, ATyp::scalar()),
        GOp::Ref(x, ATyp::scalar()),
        ATyp::scalar(),
    ));
    let _prod = builder.add_op(GOp::bin(
        BinOp::Mul,
        GOp::Ref(sum, ATyp::scalar()),
        GOp::Ref(sum, ATyp::scalar()),
        ATyp::scalar(),
    ));
    builder.build()
}

#[test]
fn test_empty_graphs_are_equal() {
    let g1: UDag<TestConfig> = UDag::new();
    let g2: UDag<TestConfig> = UDag::new();
    assert!(g1 == g2);
}

#[test]
fn test_graph_equals_itself() {
    let g = make_add_graph();
    assert!(g == g);
}

#[test]
fn test_clone_is_equal() {
    let g1 = make_add_graph();
    let g2 = g1.clone();
    assert!(g1 == g2);
}

#[test]
fn test_identical_builds_are_equal() {
    let g1 = make_add_graph();
    let g2 = make_add_graph();
    assert!(g1 == g2);
}

#[test]
fn test_different_operations_not_equal() {
    let g_add = make_add_graph();
    let g_mul = make_mul_graph();
    assert!(g_add != g_mul);
}

#[test]
fn test_different_topology_not_equal() {
    let g_simple = make_add_graph();
    let g_chain = make_chain_graph();
    assert!(g_simple != g_chain);
}

#[test]
fn test_different_variable_names_not_equal() {
    let g1 = make_add_graph(); // uses x, y

    // Build same structure with different variable names
    let mut builder: GraphBuilder<TestConfig> = GraphBuilder::new();
    let a = builder.add_input("a", ATyp::scalar());
    let b = builder.add_input("b", ATyp::scalar());
    let _sum = builder.add_op(GOp::bin(
        BinOp::Add,
        GOp::Ref(a, ATyp::scalar()),
        GOp::Ref(b, ATyp::scalar()),
        ATyp::scalar(),
    ));
    let g2 = builder.build();

    assert!(g1 != g2);
}

#[test]
fn test_chain_equals_itself() {
    let g1 = make_chain_graph();
    let g2 = make_chain_graph();
    assert!(g1 == g2);
}

#[test]
fn test_empty_vs_nonempty_not_equal() {
    let empty: UDag<TestConfig> = UDag::new();
    let nonempty = make_add_graph();
    assert!(empty != nonempty);
}

#[test]
fn test_different_types_not_equal() {
    let g1 = make_add_graph();

    let group_typ = ATyp::Base(ABase::G1);
    let mut builder: GraphBuilder<TestConfig> = GraphBuilder::new();
    let x = builder.add_input("x", group_typ.clone());
    let y = builder.add_input("y", group_typ.clone());
    let _sum = builder.add_op(GOp::bin(
        BinOp::Add,
        GOp::Ref(x, group_typ.clone()),
        GOp::Ref(y, group_typ.clone()),
        group_typ,
    ));
    let g2 = builder.build();

    assert!(g1 != g2);
}
