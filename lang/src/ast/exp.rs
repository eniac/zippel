use crate::ast::phase::{Concrete, Parsed, Phase};
use share::Ctx;
use std::fmt;
use std::ops::Index;

use crate::ast::Block;
use crate::ast::arena::{ExpId, ExpRef, Expr, Exprs};
use crate::ast::exclusion::Exclusion;
use crate::ast::spanned::Spanned;
use crate::ast::walk::{InScope, Visit};
use crate::id::{Tid, TidSubst, Vid};

/// Represents binary operations in the Zippel language.
/// Each variant corresponds to a different kind of binary operation that can be performed on arithmetic expressions.
#[derive(Debug, PartialEq, Eq, PartialOrd, Ord, Clone, Copy, Hash)]
pub enum BinOp {
    ///     **Zippel Code:**
    ///     ```zippel
    ///     let sum = 2 + 3;
    ///     ```
    Add,

    ///     **Zippel Code:**
    ///     ```zippel
    ///     let difference = 5 - 3;
    ///     ```
    Sub,

    ///     **Zippel Code:**
    ///     ```zippel
    ///     let product = 2 * 3;
    ///     ```
    Mul,

    ///     **Zippel Code:**
    ///     ```zippel
    ///     let quotient = 6 / 2;
    ///     ```
    Div,

    ///     **Zippel Code:**
    ///     ```zippel
    ///     let result = 2 ^ 3;
    ///     ```
    Pow,

    ///     **Zippel Code:**
    ///     ```zippel
    ///     let inner: F = dot([1,2,3], [2,4,6]);
    ///     ```
    Dot,

    ///     **Zippel Code:**
    ///     ```zippel
    ///     let inner: F = [1,2] ++ [2,4];
    ///     ```
    Concat,

    ///     **Zippel Code:**
    ///     ```zippel
    ///     let inner: F = 5 % 2;
    ///     ```
    Rem,

    ///     Equality comparison: returns a single `Bool` for every operand shape;
    ///     two vectors are equal when all their elements are.
    ///     **Zippel Code:**
    ///     ```zippel
    ///     let b = x == y;
    ///     ```
    Equ,

    ///     Inequality comparison: the negation of [`BinOp::Equ`].
    ///     **Zippel Code:**
    ///     ```zippel
    ///     let b = x != y;
    ///     ```
    Neq,

    ///     Logical AND: both operands must be `Bool`, result is `Bool`.
    ///     In the GB encoding, `&&` is multiplication (`a * b`), since `Bool`
    ///     values are 0/1 field elements.
    ///     **Zippel Code:**
    ///     ```zippel
    ///     let b = x == y && z == w;
    ///     ```
    And,
}

/// Represents arithmetic expressions in the Zippel language: one node of an [`Exprs`] arena,
/// whose children are [`ExpId`]s in the same arena.
/// Literals, sizes, ranges and selectors are in the representation of phase `P`.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum Exp<P: Phase> {
    ///     Numeric literal
    ///     **Zippel Code:**
    ///     ```zippel
    ///     let a = 5;
    ///     ```
    Lit(P::Literal),

    ///     Unit value (the empty value of type Unit)
    Unit,

    ///     Variable reference
    ///     **Zippel Code:**
    ///     ```zippel
    ///     let b = a;
    ///     ```
    Var(Spanned<Vid>),

    ///     Function application
    ///     **Zippel Code:**
    ///     ```zippel
    ///     let result1 = f(x + 2, x)
    ///     ```
    App(Spanned<Vid>, Exps),

    /// Interpolate to a univariate polynomial: unary `interpolate(v)` uses the FFT
    /// evaluation grid (inverse FFT); binary `interpolate(xs, ys)` uses explicit points.
    ///
    /// **Zippel:**
    /// ```zippel
    /// let p_grid = interpolate(evals_on_fft_domain);
    /// let q = interpolate([0, 1, 2], [a, b, c]);
    /// ```
    Interpolate(Option<ExpId>, ExpId),

    ///     Polynomial from coefficients
    ///     **Zippel Code:**
    ///     ```zippel
    ///     let p = poly(1,2,3);
    ///     ```
    Poly(ExpId),

    /// Evaluate a polynomial. Unary `eval(p)` evaluates on the FFT grid (FFT);
    /// binary `eval(p, points)` evaluates at explicit points (scalar or vector);
    /// selected `eval<range>(p, fixed)` keeps a contiguous range of variables
    /// free and fixes every variable outside that range.
    ///
    /// **Zippel:**
    /// ```zippel
    /// let evs = eval(p);                    // FFT-grid evaluation
    /// let v   = eval(p, point);             // single-point eval
    /// let vs  = eval(p, [x0, x1, x2]);      // batch eval
    /// let g   = eval<0>(p, tail);           // unit-range sugar for eval<0..1>
    /// let h   = eval<1..3>(p, fixed);       // keep variables 1 and 2 free
    /// ```
    Evaluate(ExpId, Option<P::Range>, Option<ExpId>),

    ///     Get vector of coefficients of polynomial
    ///     **Zippel Code:**
    ///     ```zippel
    ///     let v = coef(poly(1,2,3));
    ///     ```
    Coef(ExpId),

    ///     Multilinear extension of a matrix, polynomial, etc.
    ///     **Zippel Code:**
    ///     ```zippel
    ///     let g = mle(x);
    ///     ```
    Mle(ExpId),

    ///     A vector of elements
    ///     **Zippel Code:**
    ///     ```zippel
    ///     let v = [1, 2*x, x+y];
    ///     ```
    Vec(Exps),

    ///     Binary operation
    ///     **Zippel Code:**
    ///     ```zippel
    ///     let sum = 2 + 3;
    ///     ```
    Bin(BinOp, ExpId, ExpId),

    ///     Unary negation
    ///     **Zippel Code:**
    ///     ```zippel
    ///     let neg = -x;
    ///     ```
    Neg(ExpId),

    ///     **Zippel Code:**
    ///     ```zippel
    ///     let r = 0..5;
    ///     ```
    Range(P::Range),

    ///     Map comprehension
    ///     **Zippel Code:**
    ///     ```zippel
    ///     let squares = [x^2 for x in 0,2..10];
    ///     ```
    Map(ExpId, Spanned<Vid>, ExpId),

    ///     Reduce a vector with a binary operation
    ///     **Zippel Code:**
    ///     ```zippel
    ///     let sum = reduce(+, [1,2,3]);
    ///     ```
    Reduce(BinOp, ExpId),

    ///     Random access or slice a vector
    ///     **Zippel Code:**
    ///     ```zippel
    ///     let first = v[0]
    ///     ```
    Ram(ExpId, ExpId),

    ///     Bilinear pairing
    ///     **Zippel Code:**
    ///     ```zippel
    ///     let g = pair(g1, g2);
    ///     ```
    Pair(ExpId, ExpId),

    ///     Random sample, resampled while excluded
    ///     **Zippel Code:**
    ///     ```zippel
    ///     let r = random<F - [0]>;
    ///     ```
    Random(Spanned<Tid>, Option<Spanned<ExpExclusion<P>>>),

    ///     Random oracle challenge, resampled while excluded
    ///     **Zippel Code:**
    ///     ```zippel
    ///     r <- challenge<F - [1]>;
    ///     ```
    Challenge(Spanned<Tid>, Option<Spanned<ExpExclusion<P>>>),

    ///     A block: typed statements in order, then the expression it evaluates to; a block without one
    ///     evaluates to `()`. A statement's binding is in scope in the rest of its block.
    ///     **Zippel Code:**
    ///     ```zippel
    ///     let x = 5 + 3;
    ///     p <- interpolate(v, [0,1,2]);
    ///     verify(x == 8)
    ///     ```
    Block(Block),

    ///     Verifier check: verifies that the expression is true.
    ///     The expression must be `Bool`.
    ///     **Zippel Code:**
    ///     ```zippel
    ///     verify(a == a)
    ///     ```
    Verify(ExpId),

    ///     Polynomial function definition
    ///     **Zippel Code:**
    ///     ```zippel
    ///     let p = fun(x, y) => x^2 + 2*x*y + 3*y^2;
    ///     ```
    Fun(Vec<Spanned<Vid>>, ExpId),

    ///     Record construction
    ///     **Zippel Code:**
    ///     ```zippel
    ///     let a = {| name: "Sydnie", balance: 100 |};
    ///     ```
    Record(Ctx<Spanned<String>, ExpId>),

    ///     Field projection
    ///     **Zippel Code:**
    ///     ```zippel
    ///     a.name
    ///     ```
    Proj(ExpId, Spanned<String>),

    ///     Record update: create a new record identical to the given record
    ///     except with the specified field set to the given value.
    ///     **Zippel Code:**
    ///     ```zippel
    ///     let new_record = old_record.set(name, 3);
    ///     ```
    SetRecord(ExpId, Spanned<String>, ExpId),
}

/// A sequence of expressions: a vector literal's elements or a call's actual arguments.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Exps(pub Vec<ExpId>);

/// The values a sample in an [`Exp`] excludes.
pub type ExpExclusion<P> = Exclusion<ExpId, <P as Phase>::Size>;

/// Symbolic sized AST node, as parsed from input
pub type UExp = Exp<Parsed>;
/// Sequence of symbolically sized expressions.
pub type UExps = Exps;
/// A symbolically sized expression tree.
pub type UExpr = Expr<Parsed>;
/// A node of a symbolically sized expression tree, for reading it.
pub type URef<'a> = ExpRef<'a, Parsed>;

/// Concrete AST node: full-magnitude literals, machine-sized ranges
pub type CExp = Exp<Concrete>;
/// Sequence of concrete expressions.
pub type CExps = Exps;
/// A concrete expression tree.
pub type CExpr = Expr<Concrete>;
/// A node of a concrete expression tree, for reading it.
pub type CRef<'a> = ExpRef<'a, Concrete>;

impl<P: Phase> Exp<P> {
    /// The same node in phase `Q`: literals mapped by `literal`, range and
    /// selector bounds and root orders by `size`; children keep their ids.
    fn map_leaves<Q: Phase, E>(
        self,
        literal: &mut dyn FnMut(P::Literal) -> Result<Q::Literal, E>,
        size: &mut dyn FnMut(P::Size) -> Result<Q::Size, E>,
        range: &mut dyn FnMut(P::Range) -> Result<Q::Range, E>,
    ) -> Result<Exp<Q>, E> {
        let exclusion = |x: Option<Spanned<ExpExclusion<P>>>,
                         size: &mut dyn FnMut(P::Size) -> Result<Q::Size, E>|
         -> Result<Option<Spanned<ExpExclusion<Q>>>, E> {
            x.map(|x| {
                let Spanned { node, span } = x;
                let node = match node {
                    Exclusion::Values(v) => Exclusion::Values(v),
                    Exclusion::RootsOfUnity(n) => Exclusion::RootsOfUnity(size(n)?),
                };
                Ok(Spanned::new(node, span))
            })
            .transpose()
        };
        Ok(match self {
            Exp::Lit(x) => Exp::Lit(literal(x)?),
            Exp::Unit => Exp::Unit,
            Exp::Var(v) => Exp::Var(v),
            Exp::Range(r) => Exp::Range(range(r)?),
            Exp::Evaluate(p, selector, ox) => {
                Exp::Evaluate(p, selector.map(&mut *range).transpose()?, ox)
            }
            Exp::Challenge(t, x) => Exp::Challenge(t, exclusion(x, size)?),
            Exp::Random(t, x) => Exp::Random(t, exclusion(x, size)?),
            Exp::App(g, args) => Exp::App(g, args),
            Exp::Vec(args) => Exp::Vec(args),
            Exp::Interpolate(p, e) => Exp::Interpolate(p, e),
            Exp::Poly(p) => Exp::Poly(p),
            Exp::Coef(p) => Exp::Coef(p),
            Exp::Mle(p) => Exp::Mle(p),
            Exp::Pair(a, b) => Exp::Pair(a, b),
            Exp::Bin(op, a, b) => Exp::Bin(op, a, b),
            Exp::Neg(a) => Exp::Neg(a),
            Exp::Map(a, x, b) => Exp::Map(a, x, b),
            Exp::Reduce(op, a) => Exp::Reduce(op, a),
            Exp::Ram(a, b) => Exp::Ram(a, b),
            Exp::Block(block) => Exp::Block(block),
            Exp::Verify(a) => Exp::Verify(a),
            Exp::Fun(vars, a) => Exp::Fun(vars, a),
            Exp::Record(fields) => Exp::Record(fields),
            Exp::Proj(a, field) => Exp::Proj(a, field),
            Exp::SetRecord(a, field, b) => Exp::SetRecord(a, field, b),
        })
    }
}

/// Maps an expression from one phase to another: literals with `literal`, written sizes
/// (`roots_of_unity(n)`) with `size`, and ranges and `eval` selectors with `range`.
pub trait ExpTraversal<P: Phase>: Sized {
    /// The same shape in phase `Q`.
    type Output<Q: Phase>;
    /// Rebuilds `self` over `Q`, short-circuiting on the first error.
    ///
    /// # Errors
    /// Returns the first `E` produced by `literal`, `size` or `range`.
    fn traverse_exp<Q: Phase, E>(
        self,
        literal: &mut dyn FnMut(P::Literal) -> Result<Q::Literal, E>,
        size: &mut dyn FnMut(P::Size) -> Result<Q::Size, E>,
        range: &mut dyn FnMut(P::Range) -> Result<Q::Range, E>,
    ) -> Result<Self::Output<Q>, E>;
}

/// Node by node, in arena order; every id stays the same.
impl<P: Phase> ExpTraversal<P> for Expr<P> {
    type Output<Q: Phase> = Expr<Q>;
    fn traverse_exp<Q: Phase, E>(
        self,
        literal: &mut dyn FnMut(P::Literal) -> Result<Q::Literal, E>,
        size: &mut dyn FnMut(P::Size) -> Result<Q::Size, E>,
        range: &mut dyn FnMut(P::Range) -> Result<Q::Range, E>,
    ) -> Result<Expr<Q>, E> {
        let Exprs { nodes, spans } = self.exprs;
        let nodes = nodes
            .into_iter()
            .map(|node| node.map_leaves(literal, size, range))
            .collect::<Result<_, _>>()?;
        Ok(Expr {
            exprs: Exprs { nodes, spans },
            root: self.root,
        })
    }
}

impl<T: ExpTraversal<P>, P: Phase> ExpTraversal<P> for Option<T> {
    type Output<Q: Phase> = Option<T::Output<Q>>;
    fn traverse_exp<Q: Phase, E>(
        self,
        literal: &mut dyn FnMut(P::Literal) -> Result<Q::Literal, E>,
        size: &mut dyn FnMut(P::Size) -> Result<Q::Size, E>,
        range: &mut dyn FnMut(P::Range) -> Result<Q::Range, E>,
    ) -> Result<Self::Output<Q>, E> {
        self.map(|x| x.traverse_exp(literal, size, range))
            .transpose()
    }
}

impl CExpr {
    /// Checks every range and `eval` selector, node by node in arena order.
    ///
    /// # Errors
    /// The first malformed range.
    pub fn check_ranges(&self) -> Result<(), crate::ast::RangeError> {
        self.exprs.nodes.iter().try_for_each(|node| match node {
            Exp::Range(r) | Exp::Evaluate(_, Some(r), _) => r.check(),
            _ => Ok(()),
        })
    }
}

/// Rewrites the `Tid`s in a `CExpr`: the types `random`/`challenge` sample, node by node.
impl TidSubst for CExpr {
    fn map_tids(&mut self, f: &dyn Fn(&Tid) -> Option<Tid>) {
        for node in &mut self.exprs.nodes {
            if let Exp::Challenge(t, _) | Exp::Random(t, _) = node
                && let Some(n) = f(&t.node)
            {
                t.node = n;
            }
        }
    }
}

impl<P: Phase> ExpRef<'_, P> {
    /// Whether the tree reads `name` where the tree itself does not bind it.
    pub fn reads_free(self, name: &Vid) -> bool {
        let mut in_scope = InScope::new();
        for visit in self.walk() {
            match visit {
                Visit::Bind(x, _) => in_scope.bind(x, ()),
                Visit::Unbind(x) => in_scope.unbind(x),
                Visit::Enter(e) => {
                    if let Exp::Var(x) = e.node()
                        && x.node == *name
                        && in_scope.get(name).is_none()
                    {
                        return true;
                    }
                }
                Visit::EnterStmt(_) | Visit::LeaveStmt(_) | Visit::Leave(_) => {}
            }
        }
        false
    }
}

impl Exps {
    /// The expressions, in source order.
    pub fn iter(&self) -> std::iter::Copied<std::slice::Iter<'_, ExpId>> {
        self.0.iter().copied()
    }
    /// Whether the sequence holds no expressions.
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
    /// Number of expressions in the sequence.
    pub fn len(&self) -> usize {
        self.0.len()
    }
}

impl IntoIterator for Exps {
    type Item = ExpId;
    type IntoIter = std::vec::IntoIter<ExpId>;
    fn into_iter(self) -> Self::IntoIter {
        self.0.into_iter()
    }
}

impl FromIterator<ExpId> for Exps {
    fn from_iter<I: IntoIterator<Item = ExpId>>(iter: I) -> Self {
        Exps(iter.into_iter().collect())
    }
}

impl Index<usize> for Exps {
    type Output = ExpId;

    fn index(&self, index: usize) -> &ExpId {
        &self.0[index]
    }
}

/// How tightly each operator of the expression grammar binds, loosest first: the parser's Pratt
/// table reads it, and printers use it to parenthesize text so it parses back unchanged. Each
/// level's result is the next looser level's operand: sizes form a range, vectors and ranges
/// concatenate, and the results compare.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Precedence {
    /// `&&`
    And,
    /// `==`
    Equ,
    /// `++`
    Concat,
    /// `..`, which does not chain
    Range,
    /// `+ -`
    Additive,
    /// `* / %`
    Multiplicative,
    /// prefix `-`: `-a * b` is `(-a) * b`, and `-a ^ 2` is `-(a ^ 2)`
    Neg,
    /// `^`, right-associative
    Pow,
    /// `.field`, `.set(field, value)`
    Postfix,
}

impl Precedence {
    /// The binding power a Pratt parser takes: higher binds tighter.
    pub const fn power(self) -> u16 {
        self as u16
    }
}

impl BinOp {
    /// The row of [`Precedence`] this operator binds at.
    pub const fn precedence(&self) -> Precedence {
        match self {
            BinOp::And => Precedence::And,
            BinOp::Equ | BinOp::Neq => Precedence::Equ,
            BinOp::Concat => Precedence::Concat,
            BinOp::Add | BinOp::Sub => Precedence::Additive,
            BinOp::Mul | BinOp::Div | BinOp::Rem => Precedence::Multiplicative,
            BinOp::Pow => Precedence::Pow,
            BinOp::Dot => Precedence::Postfix, // not infix in grammar; programmatic-only
        }
    }

    /// Right-associative? (Only Pow; all other infix binops are left-assoc.)
    pub const fn is_right_assoc(&self) -> bool {
        matches!(self, BinOp::Pow)
    }

    /// Whether `lhs` needs parentheses as the left operand of `self` to parse back unchanged.
    pub fn lhs_needs_paren<P: Phase>(&self, lhs: &Exp<P>) -> bool {
        match lhs {
            // `-x op y` parses as `(-x) op y` only when `op` binds looser than prefix minus.
            Exp::Neg(_) => self.precedence() >= Precedence::Neg,
            // `..` does not chain, and binds looser than arithmetic.
            Exp::Range(_) => self.precedence() >= Precedence::Range,
            Exp::Bin(child, _, _) => {
                child.precedence() < self.precedence()
                    || (child.precedence() == self.precedence() && self.is_right_assoc())
            }
            _ => false,
        }
    }

    /// Whether `rhs` needs parentheses as the right operand of `self` to parse back unchanged.
    pub fn rhs_needs_paren<P: Phase>(&self, rhs: &Exp<P>) -> bool {
        match rhs {
            // Prefix minus is allowed in any operand position.
            Exp::Neg(_) => false,
            Exp::Range(_) => self.precedence() >= Precedence::Range,
            Exp::Bin(child, _, _) => {
                child.precedence() < self.precedence()
                    || (child.precedence() == self.precedence() && !self.is_right_assoc())
            }
            _ => false,
        }
    }
}

impl<P: Phase> Exp<P> {
    /// Whether `self` must be parenthesized as the operand of prefix `-`: a binary operator
    /// that binds looser than `-`, or a range, would otherwise take `-` into its left operand.
    pub fn needs_paren_under_neg(&self) -> bool {
        matches!(self, Exp::Bin(op, _, _) if op.precedence() < Precedence::Neg)
            || matches!(self, Exp::Range(_))
    }
}

/// The operator as written in source, e.g. `+`.
impl fmt::Display for BinOp {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            BinOp::Add => "+",
            BinOp::Sub => "-",
            BinOp::Mul => "*",
            BinOp::Div => "/",
            BinOp::Pow => "^",
            BinOp::Dot => "dot",
            BinOp::Concat => "++",
            BinOp::Rem => "%",
            BinOp::Equ => "==",
            BinOp::Neq => "!=",
            BinOp::And => "&&",
        })
    }
}
