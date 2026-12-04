//! Chumsky parser for Zippel — produces the AST from the logos token stream.
//!
//! - Every token has a span (from the logos lexer) — no silent tokens.
//! - The precedence table is in `chumsky::pratt`, queryable — no duplication.
//! - Error recovery is built-in via chumsky.

pub mod error;
mod label;
mod lexer;

pub use label::{Context, Terminal};
pub use lexer::{Token, lex_iter};

use crate::ast::phase::Parsed;
use std::borrow::Cow;
use std::collections::HashMap;

use chumsky::error::Rich;
use chumsky::input::{MapExtra, Stream, ValueInput};
use chumsky::pratt::{self, Associativity};
use chumsky::prelude::*;
use chumsky::span::SimpleSpan;

use num::{BigUint, ToPrimitive};

use crate::ast::Size;
use crate::ast::arg::Args;
use crate::ast::decl::{Decl, UDecl};
use crate::ast::exp::Precedence;
use crate::ast::item::{Item, TypeAlias};
use crate::ast::spanned::Spanned;
use crate::ast::{Arg, BinOp, Block, Exclusion, ExpId, Exprs, Exps, Stmt, UExp};
use crate::diagnostic::Diagnostic;
use crate::id::{Tid, Vid};
use crate::typ::{Kind, PolyTyp, Qualifier, Range, TypeVar, TypeVars, UTyp};

use error::rich_to_diagnostic;

/// Native chumsky error type alias — no wrapper.
type RichError<'src> = Rich<'src, Token<'src>, SimpleSpan>;

/// What every parser here carries: rich errors, and the [`State`] of the parse.
type Extra<'src> = extra::Full<RichError<'src>, extra::SimpleState<State>, ()>;

/// What a parse accumulates besides its output.
struct State {
    /// The arena the expressions go into.
    exprs: Exprs<Parsed>,
}

/// Pushes `node` into the parse's arena, spanning the input `e` was parsed from. Abandoned
/// alternatives leave their nodes behind; each declaration extracts only its own trees.
fn push<'src, I>(e: &mut MapExtra<'src, '_, I, Extra<'src>>, node: UExp) -> ExpId
where
    I: ValueInput<'src, Token = Token<'src>, Span = SimpleSpan>,
{
    let span: SimpleSpan = e.span();
    e.state().exprs.push(node, span.into_range())
}

// ── Token matching helpers ─────────────────────────────────────────────

/// Match an identifier, returning its name as a `Spanned<Vid>`.
fn id_tok<'src, I: ValueInput<'src, Token = Token<'src>, Span = SimpleSpan>>()
-> impl Parser<'src, I, Spanned<Vid>, Extra<'src>> + Clone {
    select! { Token::Id(s) => s }
        .labelled(Terminal::Identifier)
        .map_with(|s, e| {
            let sp: SimpleSpan = e.span();
            Spanned::new(Vid(s.into_owned()), sp.into_range())
        })
}

/// Match an identifier, returning its name as a `Spanned<Tid>`.
fn tid_tok<'src, I: ValueInput<'src, Token = Token<'src>, Span = SimpleSpan>>()
-> impl Parser<'src, I, Spanned<Tid>, Extra<'src>> + Clone {
    select! { Token::Id(s) => s }
        .labelled(Terminal::Identifier)
        .map_with(|s, e| {
            let sp: SimpleSpan = e.span();
            Spanned::new(Tid::from(s.into_owned()), sp.into_range())
        })
}

/// Match a decimal literal, returning its exact value.
fn positive_tok<'src, I: ValueInput<'src, Token = Token<'src>, Span = SimpleSpan>>()
-> impl Parser<'src, I, BigUint, Extra<'src>> + Clone {
    select! { Token::Positive(s) => s }
        .labelled(Terminal::PositiveInteger)
        .map(|s| {
            BigUint::parse_bytes(s.as_bytes(), 10)
                .expect("the lexer only produces nonempty ASCII digit tokens")
        })
}

/// Match a decimal literal in a size position: it must fit in the target `usize`.
///
/// An oversized literal is reported at its token as a non-fatal error (so a surrounding
/// label cannot replace the message) and kept whole, so evaluating it as a size fails too.
fn positive_size_tok<'src, I: ValueInput<'src, Token = Token<'src>, Span = SimpleSpan>>()
-> impl Parser<'src, I, Spanned<Size>, Extra<'src>> + Clone {
    positive_tok().validate(|n, e, emitter| {
        let span: SimpleSpan = e.span();
        if n.to_usize().is_none() {
            emitter.emit(Rich::custom(
                span,
                "size literal exceeds target usize range",
            ));
        }
        Spanned::new(Size::Lit(n), span.into_range())
    })
}

// ── Size parser (pratt) ────────────────────────────────────────────────

/// Parse a size-type expression using pratt parsing.
/// Mirrors `size_ty` in the pest grammar:
///   size_ty = { size_ty_term ~ (size_bin_op ~ size_ty_term)* }
///   size_ty_term = _{ "(" ~ size_ty ~ ")" | positive | size_var }
fn size_ty_parser<'src, I>() -> impl Parser<'src, I, Spanned<Size>, Extra<'src>> + Clone
where
    I: ValueInput<'src, Token = Token<'src>, Span = SimpleSpan>,
{
    recursive(|size_rec| {
        let atom = choice((
            just(Token::LParen)
                .ignored()
                .ignore_then(size_rec)
                .then_ignore(just(Token::RParen).ignored()),
            positive_size_tok(),
            tid_tok().map_with(|t, e| {
                let sp: SimpleSpan = e.span();
                Spanned::new(Size::Var(t.node), sp.into_range())
            }),
        ));

        atom.pratt((
            pratt::infix(
                Associativity::Left(Precedence::Additive.power()),
                just(Token::Plus).ignored().labelled(Terminal::Operator),
                |a, _, b, sp| {
                    let sp: SimpleSpan = sp.span();
                    Spanned::new(Size::Add(Box::new(a), Box::new(b)), sp.into_range())
                },
            ),
            pratt::infix(
                Associativity::Left(Precedence::Additive.power()),
                just(Token::Minus).ignored().labelled(Terminal::Operator),
                |a, _, b, sp| {
                    let sp: SimpleSpan = sp.span();
                    Spanned::new(Size::Sub(Box::new(a), Box::new(b)), sp.into_range())
                },
            ),
            pratt::infix(
                Associativity::Left(Precedence::Multiplicative.power()),
                just(Token::Star).ignored().labelled(Terminal::Operator),
                |a, _, b, sp| {
                    let sp: SimpleSpan = sp.span();
                    Spanned::new(Size::Mul(Box::new(a), Box::new(b)), sp.into_range())
                },
            ),
            pratt::infix(
                Associativity::Left(Precedence::Multiplicative.power()),
                just(Token::Slash).ignored().labelled(Terminal::Operator),
                |a, _, b, sp| {
                    let sp: SimpleSpan = sp.span();
                    Spanned::new(Size::Div(Box::new(a), Box::new(b)), sp.into_range())
                },
            ),
            pratt::infix(
                Associativity::Right(Precedence::Pow.power()),
                just(Token::Caret).ignored().labelled(Terminal::Operator),
                |a, _, b, sp| {
                    let sp: SimpleSpan = sp.span();
                    Spanned::new(Size::Pow(Box::new(a), Box::new(b)), sp.into_range())
                },
            ),
        ))
    })
}

// ── Range parser ───────────────────────────────────────────────────────

/// Parse a range expression.
/// Mirrors `range` in the pest grammar:
///   range = { step_r | unit_r }
///   step_r = { size_ty ~ "," ~ size_ty ~ ".." ~ size_ty }
///   unit_r = { size_ty ~ ".." ~ size_ty }
fn range_parser<'src, I>() -> impl Parser<'src, I, Range<Size>, Extra<'src>> + Clone
where
    I: ValueInput<'src, Token = Token<'src>, Span = SimpleSpan>,
{
    choice((
        // step_r: start, step, "..", end
        size_ty_parser()
            .then_ignore(just(Token::Comma).ignored())
            .then(size_ty_parser())
            .then_ignore(just(Token::DotDot).ignored())
            .then(size_ty_parser().labelled(Context::RangeBound).as_context())
            .map(|((start, step), end)| Range {
                start: Some(start),
                step: Some(step),
                end: Some(end),
            }),
        // unit_r: start, "..", end (step = 1)
        size_ty_parser()
            .then_ignore(just(Token::DotDot).ignored())
            .then(size_ty_parser().labelled(Context::RangeBound).as_context())
            .map(|(start, end)| Range {
                start: Some(start.clone()),
                step: None,
                end: Some(end),
            }),
    ))
}

/// `exp`, or a stepped range `start, step..end`. Only an index and a comprehension's domain
/// take one: anywhere else the `,` separates list items.
fn stepped<'src, I>(exp: ExpParser<'src, I>) -> impl Parser<'src, I, ExpId, Extra<'src>> + Clone
where
    I: ValueInput<'src, Token = Token<'src>, Span = SimpleSpan>,
{
    exp.clone()
        .then(just(Token::Comma).ignored().ignore_then(exp).or_not())
        .try_map_with(|(start, rest), e| {
            let Some(rest) = rest else { return Ok(start) };
            let exprs = &e.state().exprs;
            let UExp::Range(Range {
                start: Some(step),
                step: None,
                end,
            }) = &exprs[rest]
            else {
                let span = exprs.span(rest).clone();
                return Err(Rich::custom(
                    span.into(),
                    "expected a range `step..end` after `,`",
                ));
            };
            let range = Range {
                start: Some(size_of(exprs, start)?),
                step: Some(step.clone()),
                end: end.clone(),
            };
            Ok(push(e, UExp::Range(range)))
        })
}

/// The size an expression spells: names, literals, `+ - * / ^` and parentheses, which leave
/// no node. Built children first, without recursion.
fn size_of<'src>(exprs: &Exprs<Parsed>, root: ExpId) -> Result<Spanned<Size>, RichError<'src>> {
    let mut built: HashMap<ExpId, Spanned<Size>> = HashMap::new();
    let nodes: Vec<_> = exprs.at(root).subexps().collect();
    // Reversed pre-order puts every node after its descendants.
    for e in nodes.into_iter().rev() {
        let mut child = |id: &ExpId| built.remove(id).map(Box::new).expect("built first");
        let size = match e.node() {
            UExp::Lit(n) => n.clone(),
            UExp::Var(x) => Size::Var(Tid::from(x.node.0.as_str())),
            UExp::Bin(op, a, b) => {
                let (a, b) = (child(a), child(b));
                match op {
                    BinOp::Add => Size::Add(a, b),
                    BinOp::Sub => Size::Sub(a, b),
                    BinOp::Mul => Size::Mul(a, b),
                    BinOp::Div => Size::Div(a, b),
                    BinOp::Pow => Size::Pow(a, b),
                    _ => return Err(not_a_size(exprs, e.id())),
                }
            }
            _ => return Err(not_a_size(exprs, e.id())),
        };
        built.insert(e.id(), Spanned::new(size, e.span().clone()));
    }
    Ok(built.remove(&root).expect("the root is built"))
}

/// The infix operator `op`, written `token`, at its row of [`Precedence`].
fn bin_op<'src, I>(
    op: BinOp,
    token: Token<'src>,
) -> impl pratt::Operator<'src, I, ExpId, Extra<'src>> + Clone
where
    I: ValueInput<'src, Token = Token<'src>, Span = SimpleSpan>,
{
    let power = op.precedence().power();
    let associativity = if op.is_right_assoc() {
        Associativity::Right(power)
    } else {
        Associativity::Left(power)
    };
    pratt::infix(
        associativity,
        just(token).ignored().labelled(Terminal::Operator),
        move |a, _, b, sp| push(sp, UExp::Bin(op, a, b)),
    )
}

/// Folds `start..end`. Arithmetic binds tighter than `..`, so a bound such as `x + 1` is parsed
/// as an expression and then read as a size (`size_of`). On an error, it is reported and `start`
/// kept so parsing goes on.
fn range<'src, I>(start: ExpId, end: ExpId, e: &mut MapExtra<'src, '_, I, Extra<'src>>) -> ExpId
where
    I: ValueInput<'src, Token = Token<'src>, Span = SimpleSpan>,
{
    let span: SimpleSpan = e.span();
    let exprs = &e.state().exprs;
    let error = if matches!(exprs[start], UExp::Range(_)) {
        Rich::custom(span, "`..` does not chain")
    } else {
        match (size_of(exprs, start), size_of(exprs, end)) {
            (Ok(start), Ok(end)) => {
                let range = Range {
                    start: Some(start),
                    step: None,
                    end: Some(end),
                };
                return push(e, UExp::Range(range));
            }
            (Err(err), _) | (_, Err(err)) => err,
        }
    };
    e.emit(error);
    start
}

/// A range bound at `id` that is not a size.
fn not_a_size<'src>(exprs: &Exprs<Parsed>, id: ExpId) -> RichError<'src> {
    Rich::custom(
        exprs.span(id).clone().into(),
        "a range bound is a size: names, literals, `+ - * / ^` and parentheses",
    )
}

// ── Kind parser ────────────────────────────────────────────────────────

/// Parse a kind (type variable kind annotation).
/// Mirrors `kind_ty` in the pest grammar:
///   kind_ty = { field_ty | group_ty | range_ty | pairing_ty | scalar_ty | size_var_ty | size_ref_ty }
/// A bare positive literal is a `size_ref_ty`, checked against `usize` like every size literal.
fn kind_parser<'src, I>() -> impl Parser<'src, I, Kind<Size>, Extra<'src>> + Clone
where
    I: ValueInput<'src, Token = Token<'src>, Span = SimpleSpan>,
{
    choice((
        kw_field(),
        kw_group(),
        kw_size(),
        pairing_kind(),
        scalar_kind(),
        range_parser().map(Kind::Range),
        // size_ref_ty: a bare size_ty → singleton range
        size_ty_parser().map_with(|s, e| {
            let sp: SimpleSpan = e.span();
            Kind::Range(Range {
                start: Some(Spanned::new(s.node, sp.into_range())),
                step: None,
                end: None,
            })
        }),
    ))
    .labelled(Context::Kind)
    .as_context()
}

fn kw_field<'src, I>() -> impl Parser<'src, I, Kind<Size>, Extra<'src>> + Clone
where
    I: ValueInput<'src, Token = Token<'src>, Span = SimpleSpan>,
{
    just(Token::KwField).ignored().to(Kind::Field)
}
fn kw_group<'src, I>() -> impl Parser<'src, I, Kind<Size>, Extra<'src>> + Clone
where
    I: ValueInput<'src, Token = Token<'src>, Span = SimpleSpan>,
{
    just(Token::KwGroup).ignored().to(Kind::Group)
}
fn kw_size<'src, I>() -> impl Parser<'src, I, Kind<Size>, Extra<'src>> + Clone
where
    I: ValueInput<'src, Token = Token<'src>, Span = SimpleSpan>,
{
    just(Token::KwSize).ignored().to(Kind::SizeVar)
}

fn pairing_kind<'src, I>() -> impl Parser<'src, I, Kind<Size>, Extra<'src>> + Clone
where
    I: ValueInput<'src, Token = Token<'src>, Span = SimpleSpan>,
{
    just(Token::KwPairing)
        .ignored()
        .ignore_then(just(Token::LAngle).ignored())
        .ignore_then(tid_tok())
        .then_ignore(just(Token::Comma).ignored())
        .then(tid_tok())
        .then_ignore(just(Token::Comma).ignored().or_not())
        .then_ignore(just(Token::RAngle).ignored())
        .map(|(a, b)| Kind::Pairing(a, b))
}

/// Scalar<ids> — takes a comma-separated list of group type variables.
fn scalar_kind<'src, I>() -> impl Parser<'src, I, Kind<Size>, Extra<'src>> + Clone
where
    I: ValueInput<'src, Token = Token<'src>, Span = SimpleSpan>,
{
    just(Token::KwScalar)
        .ignored()
        .ignore_then(just(Token::LAngle).ignored())
        .ignore_then(
            tid_tok()
                .separated_by(just(Token::Comma).ignored())
                .allow_trailing()
                .collect::<Vec<_>>(),
        )
        .then_ignore(just(Token::RAngle).ignored())
        .map(|ids: Vec<Spanned<Tid>>| Kind::Scalar(ids.into_iter().collect()))
}

// ── Type parser ────────────────────────────────────────────────────────

/// Parse a type.
/// Mirrors `typ` in the pest grammar:
///   typ = _{ poly_ty | uni_ty | mle_ty | vec_ty | fin_ty | unit_ty | bool_ty | base_ty | record_ty }
fn typ_parser<'src, I>() -> impl Parser<'src, I, Spanned<UTyp>, Extra<'src>> + Clone
where
    I: ValueInput<'src, Token = Token<'src>, Span = SimpleSpan>,
{
    recursive(|typ_rec| {
        choice((
            // Poly<F, M, N>
            just(Token::KwPolyTy)
                .ignored()
                .ignore_then(just(Token::LAngle).ignored())
                .ignore_then(tid_tok())
                .then_ignore(just(Token::Comma).ignored())
                .then(size_ty_parser())
                .then_ignore(just(Token::Comma).ignored())
                .then(size_ty_parser())
                .then_ignore(just(Token::Comma).ignored().or_not())
                .then_ignore(just(Token::RAngle).ignored())
                .map_with(|((b, m), n), e| {
                    let sp: SimpleSpan = e.span();
                    let shape = PolyTyp::General { vars: m, degree: n };
                    Spanned::new(UTyp::Poly(b.node, shape), sp.into_range())
                }),
            // Uni<F, N>
            just(Token::KwUni)
                .ignored()
                .ignore_then(just(Token::LAngle).ignored())
                .ignore_then(tid_tok())
                .then_ignore(just(Token::Comma).ignored())
                .then(size_ty_parser())
                .then_ignore(just(Token::Comma).ignored().or_not())
                .then_ignore(just(Token::RAngle).ignored())
                .map_with(|(b, n), e| {
                    let sp: SimpleSpan = e.span();
                    Spanned::new(
                        UTyp::Poly(b.node, PolyTyp::Uni { degree: n }),
                        sp.into_range(),
                    )
                }),
            // Mle<F, N>
            just(Token::KwMleTy)
                .ignored()
                .ignore_then(just(Token::LAngle).ignored())
                .ignore_then(tid_tok())
                .then_ignore(just(Token::Comma).ignored())
                .then(size_ty_parser())
                .then_ignore(just(Token::Comma).ignored().or_not())
                .then_ignore(just(Token::RAngle).ignored())
                .map_with(|(b, n), e| {
                    Spanned::new(UTyp::Poly(b.node, PolyTyp::Mle { vars: n }), {
                        let sp: SimpleSpan = e.span();
                        sp.into_range()
                    })
                }),
            // Fin<range> or Fin<size_ty>
            // A bare size_ty N is the shorthand `Fin<N>`: no start (it starts at 0), end N
            just(Token::KwFin)
                .ignored()
                .ignore_then(just(Token::LAngle).ignored())
                .ignore_then(choice((
                    range_parser().map_with(|r, e| {
                        Spanned::new(UTyp::Fin(r), {
                            let sp: SimpleSpan = e.span();
                            sp.into_range()
                        })
                    }),
                    size_ty_parser().map_with(|s, e| {
                        Spanned::new(
                            UTyp::Fin(Range {
                                start: None,
                                step: None,
                                end: Some(s),
                            }),
                            {
                                let sp: SimpleSpan = e.span();
                                sp.into_range()
                            },
                        )
                    }),
                )))
                .then_ignore(just(Token::Comma).ignored().or_not())
                .then_ignore(just(Token::RAngle).ignored()),
            // Unit
            just(Token::KwUnit).ignored().map_with(|_, e| {
                Spanned::new(UTyp::Unit, {
                    let sp: SimpleSpan = e.span();
                    sp.into_range()
                })
            }),
            // Bool
            just(Token::KwBool).ignored().map_with(|_, e| {
                Spanned::new(UTyp::Bool, {
                    let sp: SimpleSpan = e.span();
                    sp.into_range()
                })
            }),
            // Vec<T, N>  (vec_ty = { "[" ~ typ ~ ";" ~ size_ty ~ "]" })
            just(Token::LBrack)
                .ignored()
                .ignore_then(typ_rec.clone())
                .then_ignore(just(Token::Semi).ignored())
                .then(size_ty_parser())
                .then_ignore(just(Token::Semi).ignored().or_not())
                .then_ignore(just(Token::RBrack).ignored())
                .map_with(|(t, n), e| {
                    Spanned::new(UTyp::Vec(Box::new(t), n), {
                        let sp: SimpleSpan = e.span();
                        sp.into_range()
                    })
                }),
            // Record { field: typ, ... }
            just(Token::LBrace)
                .ignored()
                .ignore_then(
                    tid_tok()
                        .then_ignore(just(Token::Colon).ignored())
                        .then(typ_rec.clone())
                        .separated_by(just(Token::Comma).ignored())
                        .allow_trailing()
                        .collect::<Vec<_>>(),
                )
                .then_ignore(just(Token::RBrace).ignored())
                .map_with(|fields: Vec<(Spanned<Tid>, Spanned<UTyp>)>, e| {
                    let mut ctx = share::Ctx::new();
                    for (name, typ) in fields {
                        let field_name = Spanned::new(name.node.0.clone(), name.span.clone());
                        ctx.insert(&field_name, &typ);
                    }
                    Spanned::new(UTyp::Record(ctx), {
                        let sp: SimpleSpan = e.span();
                        sp.into_range()
                    })
                }),
            // Base type variable
            tid_tok().map_with(|t, e| {
                Spanned::new(UTyp::Base(t.node), {
                    let sp: SimpleSpan = e.span();
                    sp.into_range()
                })
            }),
        ))
    })
    .labelled(Context::Type)
    .as_context()
}

// ── TypeVar parser ─────────────────────────────────────────────────────

/// Parse a type variable declaration.
/// Mirrors `tvar = { id ~ ":" ~ kind_ty }`
fn tvar_parser<'src, I>() -> impl Parser<'src, I, Spanned<TypeVar<Parsed>>, Extra<'src>> + Clone
where
    I: ValueInput<'src, Token = Token<'src>, Span = SimpleSpan>,
{
    tid_tok()
        .then_ignore(just(Token::Colon).ignored())
        .then(kind_parser())
        .map_with(|(id, kind), e| {
            let sp: SimpleSpan = e.span();
            Spanned::new(TypeVar { id, kind }, sp.into_range())
        })
}

/// Parse a list of type variables.
/// Mirrors `tvars = { tvar ~ ("," ~ tvar)* }`
fn tvars_parser<'src, I>() -> impl Parser<'src, I, Spanned<TypeVars<Parsed>>, Extra<'src>> + Clone
where
    I: ValueInput<'src, Token = Token<'src>, Span = SimpleSpan>,
{
    tvar_parser()
        .separated_by(just(Token::Comma).ignored())
        .allow_trailing()
        .collect::<Vec<_>>()
        .map_with(|v: Vec<_>, e| {
            let sp: SimpleSpan = e.span();
            Spanned::new(TypeVars(v), sp.into_range())
        })
        .labelled(Context::GenericParams)
        .as_context()
}

// ── Arg parser ─────────────────────────────────────────────────────────

/// Parse a qualifier.
/// Mirrors `qualifier = { instance | witness | pkey | vkey }`
fn qualifier_parser<'src, I>() -> impl Parser<'src, I, Spanned<Qualifier>, Extra<'src>> + Clone
where
    I: ValueInput<'src, Token = Token<'src>, Span = SimpleSpan>,
{
    choice((
        just(Token::KwInstance).ignored().to(Qualifier::Instance),
        just(Token::KwWitness).ignored().to(Qualifier::Witness),
        just(Token::KwPKey).ignored().to(Qualifier::PKey),
        just(Token::KwVKey).ignored().to(Qualifier::VKey),
    ))
    .map_with(|q, e| {
        let sp: SimpleSpan = e.span();
        Spanned::new(q, sp.into_range())
    })
}

/// Parse an argument.
/// Mirrors `arg = { qualifier? ~ id ~ ":" ~ typ }`
fn arg_parser<'src, I>() -> impl Parser<'src, I, Spanned<Arg<Parsed>>, Extra<'src>> + Clone
where
    I: ValueInput<'src, Token = Token<'src>, Span = SimpleSpan>,
{
    qualifier_parser()
        .or_not()
        .then(id_tok())
        .then_ignore(just(Token::Colon).ignored())
        .then(typ_parser())
        .map_with(|((qual, id), typ), e| {
            let sp: SimpleSpan = e.span();
            Spanned::new(
                Arg {
                    qualifier: qual,
                    id,
                    typ,
                },
                sp.into_range(),
            )
        })
        .labelled(Context::Argument)
        .as_context()
}

// ── Binary operator parser ─────────────────────────────────────────────

/// Parse a binary operator token.
/// Mirrors `bin_op = _{ concat_op | add_op | sub_op | mul_op | div_op | pow_op | rem_op }`
fn bin_op_parser<'src, I>() -> impl Parser<'src, I, BinOp, Extra<'src>> + Clone
where
    I: ValueInput<'src, Token = Token<'src>, Span = SimpleSpan>,
{
    choice((
        just(Token::PlusPlus).ignored().to(BinOp::Concat),
        just(Token::Plus).ignored().to(BinOp::Add),
        just(Token::Minus).ignored().to(BinOp::Sub),
        just(Token::Star).ignored().to(BinOp::Mul),
        just(Token::Slash).ignored().to(BinOp::Div),
        just(Token::Caret).ignored().to(BinOp::Pow),
        just(Token::Percent).ignored().to(BinOp::Rem),
        just(Token::AmpAmp).ignored().to(BinOp::And),
    ))
}

// ── Expression parser ──────────────────────────────────────────────────

/// Type alias for a boxed expression parser — needed to break the mutual
/// recursion cycle between exp_atom, exp_no_seq, and exp.
type ExpParser<'src, I> = Boxed<'src, 'src, I, ExpId, Extra<'src>>;

/// A full expression, and whether it is a sequence of statements (see [`exp_items_parser`]).
type ItemsParser<'src, I> = Boxed<'src, 'src, I, (ExpId, bool), Extra<'src>>;

/// What follows the first expression in brackets.
enum Bracket {
    /// `for x in iter`: a comprehension.
    Map((Spanned<Vid>, ExpId)),
    /// The other elements of a vector, after `,`.
    Vec(Vec<ExpId>),
}

/// Parse an expression atom (the primary/operand for pratt parsing).
/// Takes boxed recursive references to break the mutual recursion cycle.
/// Mirrors `exp_term` in the pest grammar (lines 65-90).
fn exp_atom<'src, I>(
    exp_no_seq: ExpParser<'src, I>,
    exp_items: ItemsParser<'src, I>,
) -> impl Parser<'src, I, ExpId, Extra<'src>> + Clone
where
    I: ValueInput<'src, Token = Token<'src>, Span = SimpleSpan>,
{
    let exp = exp_items.clone().map(|(e, _)| e);
    // What a sample excludes: `- v` or `- roots_of_unity(n)`, spanned from
    // the `-`
    let exclusion = just(Token::Minus)
        .ignore_then(choice((
            just(Token::KwRootsOfUnity)
                .ignore_then(
                    size_ty_parser().delimited_by(just(Token::LParen), just(Token::RParen)),
                )
                .map(Exclusion::RootsOfUnity),
            exp_no_seq.clone().map(Exclusion::Values),
        )))
        .map_with(|x, e| {
            let sp: SimpleSpan = e.span();
            Spanned::new(x, sp.into_range())
        })
        .or_not();
    choice((
        // Unit value: ()
        just(Token::LParen)
            .ignored()
            .then(just(Token::RParen).ignored())
            .map_with(|_, e| push(e, UExp::Unit)),
        // Parenthesized expression: ( exp )
        just(Token::LParen)
            .ignored()
            .ignore_then(exp.clone())
            .then_ignore(just(Token::RParen).ignored()),
        // fun(x, y) => exp
        just(Token::KwFun)
            .ignored()
            .ignore_then(just(Token::LParen).ignored())
            .ignore_then(
                id_tok()
                    .separated_by(just(Token::Comma).ignored())
                    .allow_trailing()
                    .collect::<Vec<_>>(),
            )
            .then_ignore(just(Token::RParen).ignored())
            .then_ignore(just(Token::FatArrow).ignored())
            .then(exp.clone())
            .map_with(|(vars, body), e| push(e, UExp::Fun(vars, body))),
        // interpolate(exp) or interpolate(exp, exp)
        just(Token::KwInterpolate)
            .ignored()
            .ignore_then(
                just(Token::LParen)
                    .ignored()
                    .ignore_then(exp_no_seq.clone())
                    .then(
                        just(Token::Comma)
                            .ignored()
                            .ignore_then(exp_no_seq.clone())
                            .or_not(),
                    )
                    .then_ignore(just(Token::Comma).ignored().or_not())
                    .then_ignore(just(Token::RParen).ignored())
                    .labelled(Context::CallArgs)
                    .as_context(),
            )
            .map_with(|(first, second), e| {
                let node = match second {
                    None => UExp::Interpolate(None, first),
                    Some(s) => UExp::Interpolate(Some(first), s),
                };
                push(e, node)
            }),
        // poly(exp)
        just(Token::KwPoly)
            .ignored()
            .ignore_then(
                just(Token::LParen)
                    .ignored()
                    .ignore_then(exp_no_seq.clone())
                    .then_ignore(just(Token::Comma).ignored().or_not())
                    .then_ignore(just(Token::RParen).ignored())
                    .labelled(Context::CallArgs)
                    .as_context(),
            )
            .map_with(|e, sp| push(sp, UExp::Poly(e))),
        // coef(exp)
        just(Token::KwCoef)
            .ignored()
            .ignore_then(
                just(Token::LParen)
                    .ignored()
                    .ignore_then(exp_no_seq.clone())
                    .then_ignore(just(Token::Comma).ignored().or_not())
                    .then_ignore(just(Token::RParen).ignored())
                    .labelled(Context::CallArgs)
                    .as_context(),
            )
            .map_with(|e, sp| push(sp, UExp::Coef(e))),
        // mle(exp)
        just(Token::KwMle)
            .ignored()
            .ignore_then(
                just(Token::LParen)
                    .ignored()
                    .ignore_then(exp_no_seq.clone())
                    .then_ignore(just(Token::Comma).ignored().or_not())
                    .then_ignore(just(Token::RParen).ignored())
                    .labelled(Context::CallArgs)
                    .as_context(),
            )
            .map_with(|e, sp| push(sp, UExp::Mle(e))),
        // dot(exp, exp) — dot product → Bin(Dot, a, b)
        just(Token::KwDot)
            .ignored()
            .ignore_then(
                just(Token::LParen)
                    .ignored()
                    .ignore_then(exp_no_seq.clone())
                    .then_ignore(just(Token::Comma).ignored())
                    .then(exp_no_seq.clone())
                    .then_ignore(just(Token::Comma).ignored().or_not())
                    .then_ignore(just(Token::RParen).ignored())
                    .labelled(Context::CallArgs)
                    .as_context(),
            )
            .map_with(|(a, b), e| push(e, UExp::Bin(BinOp::Dot, a, b))),
        // random<T>, optionally with an exclusion
        just(Token::KwRandom)
            .ignored()
            .ignore_then(just(Token::LAngle).ignored())
            .ignore_then(tid_tok())
            .then(exclusion.clone())
            .then_ignore(just(Token::RAngle).ignored())
            .map_with(|(t, x), e| push(e, UExp::Random(t, x))),
        // challenge<T>, optionally with an exclusion
        just(Token::KwChallenge)
            .ignored()
            .ignore_then(just(Token::LAngle).ignored())
            .ignore_then(tid_tok())
            .then(exclusion)
            .then_ignore(just(Token::RAngle).ignored())
            .map_with(|(t, x), e| push(e, UExp::Challenge(t, x))),
        // [exp for x in exp] (map comprehension) or [exp, exp, ...] (vector). The first
        // expression is parsed once, then `for` or `,`/`]` decides: trying each form in
        // turn would parse it twice, at every nesting level (exponential in depth).
        just(Token::LBrack)
            .ignored()
            .ignore_then(
                exp_items
                    .then(choice((
                        just(Token::KwFor)
                            .ignored()
                            .ignore_then(id_tok())
                            .then_ignore(just(Token::KwIn).ignored())
                            .then(stepped(exp_no_seq.clone()))
                            .map(Bracket::Map),
                        just(Token::Comma)
                            .ignored()
                            .ignore_then(exp_no_seq.clone())
                            .repeated()
                            .collect::<Vec<_>>()
                            .then_ignore(just(Token::Comma).ignored().or_not())
                            .map(Bracket::Vec),
                    )))
                    .or_not(),
            )
            .then_ignore(just(Token::RBrack).ignored())
            .validate(|contents, e, emitter| match contents {
                None => push(e, UExp::Vec(Exps(Vec::new()))),
                Some(((first, _), Bracket::Map((var, iter)))) => {
                    push(e, UExp::Map(first, var, iter))
                }
                Some(((first, sequence), Bracket::Vec(rest))) => {
                    // Only a comprehension body may be a sequence of statements. The error is
                    // reported at the sequence, and the vector is kept so parsing goes on.
                    if sequence {
                        let at = e.state().exprs.span(first).clone();
                        emitter.emit(Rich::custom(
                            at.into(),
                            "statements cannot appear directly in a vector element; wrap the \
                             element in parentheses, as in `[(let y = a; y), b]`",
                        ));
                    }
                    let elems = std::iter::once(first).chain(rest).collect();
                    push(e, UExp::Vec(Exps(elems)))
                }
            }),
        // reduce(op, exp)
        just(Token::KwReduce)
            .ignored()
            .ignore_then(
                just(Token::LParen)
                    .ignored()
                    .ignore_then(bin_op_parser())
                    .then_ignore(just(Token::Comma).ignored())
                    .then(exp_no_seq.clone())
                    .then_ignore(just(Token::Comma).ignored().or_not())
                    .then_ignore(just(Token::RParen).ignored())
                    .labelled(Context::CallArgs)
                    .as_context(),
            )
            .map_with(|(op, e), sp| push(sp, UExp::Reduce(op, e))),
        // pair(exp, exp)
        just(Token::KwPair)
            .ignored()
            .ignore_then(
                just(Token::LParen)
                    .ignored()
                    .ignore_then(exp_no_seq.clone())
                    .then_ignore(just(Token::Comma).ignored())
                    .then(exp_no_seq.clone())
                    .then_ignore(just(Token::Comma).ignored().or_not())
                    .then_ignore(just(Token::RParen).ignored())
                    .labelled(Context::CallArgs)
                    .as_context(),
            )
            .map_with(|(a, b), e| push(e, UExp::Pair(a, b))),
        // verify(exp) — single bool expression
        just(Token::KwVerify)
            .ignored()
            .ignore_then(just(Token::LParen).ignored())
            .ignore_then(exp_no_seq.clone())
            .then_ignore(just(Token::Comma).or_not().ignored())
            .then_ignore(just(Token::RParen).ignored())
            .map_with(|exp, e| push(e, UExp::Verify(exp))),
        // eval<range>(exp) or eval<size>(exp) or eval(exp) or eval(exp, exp)
        eval_exp_parser(exp_no_seq.clone()),
        // Record construction: {| field: val, ... |}
        just(Token::LBraceBar)
            .ignored()
            .ignore_then(
                id_tok()
                    .then_ignore(just(Token::Colon).ignored())
                    .then(exp_no_seq.clone())
                    .separated_by(just(Token::Comma).ignored())
                    .allow_trailing()
                    .collect::<Vec<_>>(),
            )
            .then_ignore(just(Token::BarRBrace).ignored())
            .map_with(|fields: Vec<(Spanned<Vid>, ExpId)>, e| {
                let mut ctx = share::Ctx::new();
                for (name, val) in fields {
                    let field_name = Spanned::new(name.node.0.clone(), name.span.clone());
                    ctx.insert(&field_name, &val);
                }
                push(e, UExp::Record(ctx))
            }),
        // Positive literal
        positive_tok().map_with(|n, e| push(e, UExp::Lit(Size::Lit(n)))),
        // app_exp: id(exps) — function application
        id_tok()
            .then(
                just(Token::LParen)
                    .ignored()
                    .ignore_then(
                        exp_no_seq
                            .clone()
                            .separated_by(just(Token::Comma).ignored())
                            .allow_trailing()
                            .collect::<Vec<_>>(),
                    )
                    .then_ignore(just(Token::RParen).ignored())
                    .labelled(Context::CallArgs)
                    .as_context(),
            )
            .map_with(|(id, args), e| push(e, UExp::App(id, Exps(args)))),
        // ram_exp: id[exp] — array access
        id_tok()
            .map_with(|id, e| push(e, UExp::Var(id)))
            .then_ignore(just(Token::LBrack).ignored())
            .then(stepped(exp_no_seq.clone()))
            .then_ignore(just(Token::RBrack).ignored())
            .map_with(|(id_var, idx), e| push(e, UExp::Ram(id_var, idx))),
        // Bare identifier: uppercase → Size::Var, lowercase → Exp::Var
        id_tok().map_with(|id, e| {
            let node = if id.node.0.starts_with(|c: char| c.is_uppercase()) {
                UExp::Lit(Size::Var(Tid::from(id.node.0.as_str())))
            } else {
                UExp::Var(id)
            };
            push(e, node)
        }),
    ))
}

/// eval<range>(exp) or eval<size>(exp) or eval(exp) or eval(exp, exp)
/// Mirrors `eval_exp = { "eval" ~ eval_selector? ~ "(" ~ exp_no_seq ~ ("," ~ exp_no_seq)? ~ ")" }`
fn eval_exp_parser<'src, I>(
    exp_no_seq: ExpParser<'src, I>,
) -> impl Parser<'src, I, ExpId, Extra<'src>> + Clone
where
    I: ValueInput<'src, Token = Token<'src>, Span = SimpleSpan>,
{
    // The selector normalizes both range and size_ty to Range<Size>.
    let selector = just(Token::LAngle)
        .ignored()
        .ignore_then(choice((
            range_parser(),
            size_ty_parser().map_with(|s, e| {
                let sp: SimpleSpan = e.span();
                Range {
                    start: Some(Spanned::new(s.node, sp.into_range())),
                    step: None,
                    end: None,
                }
            }),
        )))
        .then_ignore(just(Token::RAngle).ignored())
        .or_not();

    just(Token::KwEval)
        .ignored()
        .ignore_then(selector)
        .then(
            just(Token::LParen)
                .ignored()
                .ignore_then(exp_no_seq.clone())
                .then(
                    just(Token::Comma)
                        .ignored()
                        .ignore_then(exp_no_seq)
                        .or_not(),
                )
                .then_ignore(just(Token::Comma).ignored().or_not())
                .then_ignore(just(Token::RParen).ignored())
                .labelled(Context::CallArgs)
                .as_context(),
        )
        .map_with(|(sel, (poly, second)), e| {
            let node = match (sel, second) {
                (None, None) => UExp::Evaluate(poly, None, None),
                (None, Some(s)) => UExp::Evaluate(poly, None, Some(s)),
                (Some(r), Some(f)) => UExp::Evaluate(poly, Some(r), Some(f)),
                (Some(_), None) => UExp::Evaluate(poly, None, None),
            };
            push(e, node)
        })
}

/// Parse an expression without `;` sequencing, using pratt parsing.
/// Mirrors `exp_no_seq = { exp_term ~ (record_set_op | proj_op | bin_op ~ exp_term)* }`
fn exp_no_seq_parser<'src, I>() -> impl Parser<'src, I, ExpId, Extra<'src>> + Clone
where
    I: ValueInput<'src, Token = Token<'src>, Span = SimpleSpan>,
{
    recursive(|exp_no_seq_rec| {
        // Build the exp parser using the recursive exp_no_seq reference
        let exp_items = exp_items_parser(exp_no_seq_rec.clone().boxed()).boxed();
        let atom = exp_atom(exp_no_seq_rec.clone().boxed(), exp_items);

        atom.pratt((
            // Every operator binds at its row of `Precedence`, which gives the order and why.
            bin_op(BinOp::And, Token::AmpAmp),
            bin_op(BinOp::Equ, Token::EqEq),
            bin_op(BinOp::Neq, Token::BangEq),
            bin_op(BinOp::Concat, Token::PlusPlus),
            // `start..end`; see `range`.
            pratt::infix(
                Associativity::Left(Precedence::Range.power()),
                just(Token::DotDot).ignored().labelled(Terminal::Operator),
                |a, _, b, e| range(a, b, e),
            ),
            bin_op(BinOp::Add, Token::Plus),
            bin_op(BinOp::Sub, Token::Minus),
            bin_op(BinOp::Mul, Token::Star),
            bin_op(BinOp::Div, Token::Slash),
            bin_op(BinOp::Rem, Token::Percent),
            bin_op(BinOp::Pow, Token::Caret),
            // Prefix: unary minus → Exp::Neg(x)
            pratt::prefix(
                Precedence::Neg.power(),
                just(Token::Minus).ignored().labelled(Terminal::Operator),
                |_, rhs, sp| push(sp, UExp::Neg(rhs)),
            ),
            // Postfix: record set r.set(field, val) — must come before projection
            // so that `.set(` is not consumed as projection `.set`.
            // record_set_op = { "." ~ "set" ~ "(" ~ id ~ "," ~ exp_no_seq ~ ")" }
            pratt::postfix(
                Precedence::Postfix.power(),
                just(Token::Dot)
                    .ignored()
                    .labelled(Terminal::Operator)
                    .ignore_then(
                        select! { Token::Id(s) => s }
                            .labelled(Terminal::Set)
                            .filter(|s: &Cow<'_, str>| s == "set"),
                    )
                    .ignore_then(just(Token::LParen).ignored())
                    .ignore_then(id_tok())
                    .then_ignore(just(Token::Comma).ignored())
                    .then(exp_no_seq_rec.clone().boxed())
                    .then_ignore(just(Token::Comma).ignored().or_not())
                    .then_ignore(just(Token::RParen).ignored()),
                |lhs, (field, val): (Spanned<Vid>, ExpId), sp| {
                    let field_name = Spanned::new(field.node.0.clone(), field.span.clone());
                    push(sp, UExp::SetRecord(lhs, field_name, val))
                },
            ),
            // Postfix: projection r.field
            pratt::postfix(
                Precedence::Postfix.power(),
                just(Token::Dot)
                    .ignored()
                    .labelled(Terminal::Operator)
                    .ignore_then(id_tok()),
                |lhs, field: Spanned<Vid>, sp| {
                    let field_name = Spanned::new(field.node.0.clone(), field.span.clone());
                    push(sp, UExp::Proj(lhs, field_name))
                },
            ),
        ))
        .boxed()
    })
    .labelled(Context::Expression)
    .as_context()
}

/// One item of a block, before the `;` that may follow it.
enum BlockItem {
    Stmt(Stmt),
    Exp(ExpId),
}

/// Inner exp parser — takes the recursive exp_no_seq reference.
/// `exp = { item ~ (";" ~ item)* ~ ";"? }`, `item = { let_stmt | log_stmt | exp_no_seq }`
///
/// Statements are parsed as a list into an [`Exp::Block`](crate::ast::Exp::Block),
/// so the parser's stack depth does not grow with their number (issue #252).
/// Each statement spans its own tokens, through its `;`. A block is
/// `item (; item)* ;?`: each item is parsed once, and the `;` after it decides
/// whether it is a statement or the block's value. Trying `e;` and then `e`
/// would parse `e` twice, at every nesting level (exponential in depth).
fn exp_items_parser<'src, I>(
    exp_no_seq: ExpParser<'src, I>,
) -> impl Parser<'src, I, (ExpId, bool), Extra<'src>> + Clone
where
    I: ValueInput<'src, Token = Token<'src>, Span = SimpleSpan>,
{
    // A binding needs its `;`: requiring it here, without consuming it, reports a missing one
    // where the binding ends, as an error of the binding.
    let semi_ahead = just(Token::Semi).ignored().rewind();
    let item = choice((
        // let x = exp_no_seq, before its `;`
        just(Token::KwLet)
            .ignored()
            .ignore_then(id_tok())
            .then(
                just(Token::Colon)
                    .ignored()
                    .ignore_then(typ_parser())
                    .or_not(),
            )
            .then_ignore(just(Token::Eq).ignored())
            .then(exp_no_seq.clone())
            .then_ignore(semi_ahead.clone())
            .map(|((var, _typ), val)| BlockItem::Stmt(Stmt::Let(var, val))),
        // id <- exp_no_seq, before its `;`  (transcript log)
        id_tok()
            .then_ignore(just(Token::LArrow).ignored())
            .then(exp_no_seq.clone())
            .then_ignore(semi_ahead)
            .map(|(id, val)| BlockItem::Stmt(Stmt::Log(id, val))),
        // exp_no_seq: sequencing before a `;`, else the block's value
        exp_no_seq.map(BlockItem::Exp),
    ))
    .map_with(|item, e| (item, e.span()));
    let semi = just(Token::Semi).map_with(|_, e| e.span());
    item.clone()
        .then(semi.clone().then(item).repeated().collect::<Vec<_>>())
        .then(semi.or_not())
        .try_map_with(|((first, rest), last_semi), e| {
            // Pair each item with the `;` after it.
            let (semis, mut items): (Vec<_>, Vec<_>) = rest.into_iter().unzip();
            items.insert(0, first);
            let semis = semis.into_iter().map(Some).chain([last_semi]);
            let mut stmts = Vec::with_capacity(items.len());
            let mut tail = None;
            for ((item, item_span), semi) in items.into_iter().zip(semis) {
                let Some(semi) = semi else {
                    // The last item has no `;`, so it is an expression (a binding parses only
                    // before a `;`): the block's value.
                    let BlockItem::Exp(value) = item else {
                        return Err(Rich::custom(item_span, "expected ';'"));
                    };
                    tail = Some(value);
                    break;
                };
                let stmt = match item {
                    BlockItem::Stmt(stmt) => stmt,
                    BlockItem::Exp(val) => Stmt::Discard(val),
                };
                stmts.push(Spanned::new(stmt, item_span.start..semi.end));
            }
            if stmts.is_empty() {
                // A lone expression is itself, not a block.
                return Ok((tail.expect("an item without `;`"), false));
            }
            // A parenthesized block as the value continues this block: it binds into
            // what follows it, which is nothing, so splicing it keeps one flat block.
            let tail = match tail {
                Some(value) => match e.state().exprs[value].clone() {
                    UExp::Block(inner) => {
                        stmts.extend(inner.stmts);
                        inner.tail
                    }
                    _ => Some(value),
                },
                None => None,
            };
            Ok((push(e, UExp::Block(Block { stmts, tail })), true))
        })
}

/// Parse a top-level expression (allows `;` sequencing).
/// Public entry point — builds the full exp parser from exp_no_seq.
fn exp_parser<'src, I>() -> impl Parser<'src, I, ExpId, Extra<'src>> + Clone
where
    I: ValueInput<'src, Token = Token<'src>, Span = SimpleSpan>,
{
    exp_items_parser(exp_no_seq_parser().boxed()).map(|(e, _)| e)
}

// ── Declaration parser ─────────────────────────────────────────────────

/// Parse a comma-separated argument list inside `(...)`.
/// Labelled with `Context::ArgumentList` so error reporting can distinguish
/// errors inside the argument list from errors in generic params or body.
fn arg_list_parser<'src, I>() -> impl Parser<'src, I, Vec<Spanned<Arg<Parsed>>>, Extra<'src>> + Clone
where
    I: ValueInput<'src, Token = Token<'src>, Span = SimpleSpan>,
{
    arg_parser()
        .separated_by(just(Token::Comma).ignored())
        .allow_trailing()
        .collect::<Vec<_>>()
        .labelled(Context::ArgumentList)
        .as_context()
}

/// Parse a declaration.
/// Mirrors `decl = { proto_decl | func_decl | type_decl }`
fn item_parser<'src, I>() -> impl Parser<'src, I, Spanned<Item>, Extra<'src>> + Clone
where
    I: ValueInput<'src, Token = Token<'src>, Span = SimpleSpan>,
{
    choice((
        // proto_decl = { "proto" ~ id ~ "<" ~ tvars ~ ">" ~ "(" ~ args ~ ")" ~ "where" ~ where_exp ~ "{" ~ exp ~ "}" }
        just(Token::KwProto)
            .ignored()
            .ignore_then(id_tok())
            .then_ignore(just(Token::LAngle).ignored())
            .then(tvars_parser())
            .then_ignore(just(Token::RAngle).ignored())
            .then_ignore(just(Token::LParen).ignored())
            .then(arg_list_parser())
            .then_ignore(just(Token::RParen).ignored())
            .then_ignore(just(Token::KwWhere).ignored())
            .then(exp_parser())
            .then_ignore(just(Token::LBrace).ignored())
            .then(exp_parser().or_not())
            .then_ignore(just(Token::RBrace).ignored())
            .map_with(|((((name, tvars), args), relation), body), e| {
                let span: SimpleSpan = e.span();
                let range = span.into_range();
                let relation = e.state().exprs.extract(relation);
                let body = body.map(|b| e.state().exprs.extract(b));
                Spanned::new(
                    Item::Decl(Decl::proto(
                        name,
                        tvars,
                        Spanned::new(Args(args), range.clone()),
                        relation,
                        body,
                    )),
                    range,
                )
            }),
        // func_decl = { "fn" ~ id ~ "<" ~ tvars ~ ">" ~ "(" ~ args ~ ")" ~ ("->" ~ typ)? ~ "{" ~ exp ~ "}" }
        just(Token::KwFn)
            .ignored()
            .ignore_then(id_tok())
            .then_ignore(just(Token::LAngle).ignored())
            .then(tvars_parser())
            .then_ignore(just(Token::RAngle).ignored())
            .then_ignore(just(Token::LParen).ignored())
            .then(arg_list_parser())
            .then_ignore(just(Token::RParen).ignored())
            .then(
                just(Token::Arrow)
                    .ignored()
                    .ignore_then(typ_parser())
                    .or_not(),
            )
            .then_ignore(just(Token::LBrace).ignored())
            .then(exp_parser().or_not())
            .then_ignore(just(Token::RBrace).ignored())
            .map_with(|((((name, tvars), args), ret), body), e| {
                let span: SimpleSpan = e.span();
                let range = span.into_range();
                let body = body.map(|b| e.state().exprs.extract(b));
                Spanned::new(
                    Item::Decl(Decl::func(
                        name,
                        tvars,
                        Spanned::new(Args(args), range.clone()),
                        ret,
                        body,
                    )),
                    range,
                )
            }),
        // type_decl = { "type" ~ id ~ "=" ~ typ ~ ";" }
        just(Token::KwType)
            .ignored()
            .ignore_then(tid_tok())
            .then_ignore(just(Token::Eq).ignored())
            .then(typ_parser())
            .then_ignore(just(Token::Semi).ignored())
            .map_with(|(name, typ), e| {
                let span: SimpleSpan = e.span();
                let range = span.into_range();
                Spanned::new(Item::TypeAlias(TypeAlias { name, typ }), range)
            })
            .labelled(Context::TypeAlias)
            .as_context(),
    ))
    .labelled(Context::Declaration)
    .as_context()
}

// ── Entry point ────────────────────────────────────────────────────────

/// Check if a token is a declaration-starting keyword (`fn`, `proto`, `type`).
fn is_decl_start(tok: &Token<'_>) -> bool {
    matches!(tok, Token::KwFn | Token::KwProto | Token::KwType)
}

/// Parse source text into its top-level items (declarations and type aliases), in source
/// order.
///
/// This is the chumsky equivalent of `ParsedModule::parse` (parse phase only).
///
/// **Error recovery**: If parsing a declaration fails, the error is
/// recorded and one token is skipped before retrying. This allows collecting
/// multiple errors in a single pass. Malformed declarations are absent from
/// the output.
pub fn parse_items(src: &str) -> (Vec<Spanned<Item>>, Vec<Diagnostic>) {
    let eoi = SimpleSpan::new((), src.len()..src.len());
    let stream = Stream::from_iter(lex_iter(src).filter(|(t, _)| !t.is_trivia()));
    let input = stream.map(eoi, |(t, s)| (t, s));

    // Parse declarations with recovery: try decl_parser, on failure emit the
    // error and skip all non-declaration tokens (returning None). This produces
    // one error per malformed declaration, not one per skipped token.
    // via_parser emits the original error before trying the fallback.
    use chumsky::recovery::via_parser;

    // Skip one token (the malformed decl's starting keyword), then skip all
    // non-declaration tokens until we reach the next declaration keyword.
    // This ensures we make progress even when the current token is a decl keyword.
    let skip_to_decl = any()
        .ignored()
        .then(
            any()
                .filter(|t: &Token<'_>| !is_decl_start(t))
                .ignored()
                .repeated(),
        )
        .to(None::<Spanned<Item>>);

    let recovery_parser = item_parser()
        .map(Some)
        .recover_with(via_parser(skip_to_decl))
        .repeated()
        .collect::<Vec<Option<Spanned<Item>>>>();

    let mut state = extra::SimpleState(State {
        exprs: Exprs::new(),
    });
    let result = recovery_parser.parse_with_state(input, &mut state);
    let (output, errs) = result.into_output_errors();
    let errors: Vec<Diagnostic> = errs.iter().map(rich_to_diagnostic).collect();

    let items: Vec<Spanned<Item>> = output.unwrap_or_default().into_iter().flatten().collect();

    (items, errors)
}

/// The declarations [`parse_items`] finds in `src`, without its type aliases, and its errors.
pub fn parse_decls(src: &str) -> (Vec<Spanned<UDecl>>, Vec<Diagnostic>) {
    let (items, errors) = parse_items(src);
    (crate::ast::item::split(items).0, errors)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parse_simple_fn() {
        let src = "fn f<F: Field>(instance a: F) -> F { a }";
        let (decls, errors) = parse_decls(src);
        assert!(errors.is_empty(), "errors: {:?}", errors);
        assert_eq!(decls.len(), 1);
    }

    // ── Error recovery tests ────────────────────────────────────────────

    #[test]
    fn recovery_skips_malformed_decl() {
        // Two valid decls with a malformed one in between.
        // The malformed decl `fn f<: Field>(` has a broken generic param.
        let src = "fn f<F: Field>(instance a: F) -> F { a }\n\
                   fn f<: Field>(instance a: F) -> F { a }\n\
                   fn g<F: Field>(instance a: F) -> F { a }";
        let (decls, errors) = parse_decls(src);
        assert_eq!(
            decls.len(),
            2,
            "expected 2 valid decls, got {}",
            decls.len()
        );
        assert_eq!(errors.len(), 1, "expected 1 error, got {}", errors.len());
    }

    #[test]
    fn recovery_multiple_errors() {
        // Two malformed decls with valid ones in between
        let src = "fn f<: Field>(instance a: F) -> F { a }\n\
                   fn g<F: Field>(instance a: F) -> F { a }\n\
                   fn h<: Field>(instance a: F) -> F { a }";
        let (decls, errors) = parse_decls(src);
        assert_eq!(decls.len(), 1, "expected 1 valid decl, got {}", decls.len());
        assert_eq!(errors.len(), 2, "expected 2 errors, got {}", errors.len());
    }

    #[test]
    fn parse_unary_minus_precedence() {
        // -a * a should parse as (-a) * a, not -(a * a)
        // Unary minus has precedence 3 (tighter than * = 2, looser than ^ = 4)
        let src = "fn f<F: Field>(instance a: F) -> F { -a * a }";
        let (decls, errors) = parse_decls(src);
        assert!(errors.is_empty(), "errors: {:?}", errors);
        use crate::ast::{BinOp, Body, Exp};
        match &decls[0].node.body {
            Body::Func { body: Some(body) } => {
                // Should be Mul(Neg(a), a) = (-a)*a
                // NOT Neg(Mul(a, a)) = -(a*a)
                match body.node() {
                    Exp::Bin(op, lhs, _) => {
                        assert_eq!(*op, BinOp::Mul, "top should be Mul");
                        match &body.exprs[*lhs] {
                            Exp::Neg(_) => {}
                            other => panic!("expected Neg on lhs, got {:?}", other),
                        }
                    }
                    other => panic!("expected Bin(Mul), got {:?}", other),
                }
            }
            other => panic!("expected Func with body, got {:?}", other),
        }
    }

    #[test]
    fn parse_range_kind() {
        let src = "fn f<F: Field, V: 2..21>(instance a: F) -> F { a }";
        let (decls, errors) = parse_decls(src);
        assert!(errors.is_empty(), "errors: {:?}", errors);
        assert_eq!(decls.len(), 1);
    }

    #[test]
    fn parse_empty_body() {
        let src = "fn f<F: Field>(instance a: F) -> F {}";
        let (decls, errors) = parse_decls(src);
        assert!(errors.is_empty(), "errors: {:?}", errors);
        assert_eq!(decls.len(), 1);
        use crate::ast::Body;
        match &decls[0].node.body {
            Body::Func { body: None } => {}
            other => panic!("expected Func with no body, got {:?}", other),
        }
    }

    #[test]
    fn parse_empty_proto_body() {
        let src = "proto p<F: Field>(instance a: F) where a == a {}";
        let (decls, errors) = parse_decls(src);
        assert!(errors.is_empty(), "errors: {:?}", errors);
        assert_eq!(decls.len(), 1);
        use crate::ast::Body;
        match &decls[0].node.body {
            Body::Proto { body: None, .. } => {}
            other => panic!("expected Proto with no body, got {:?}", other),
        }
    }

    #[test]
    fn parse_complex_range_kind() {
        let src = "fn f<G: Group, F: Scalar<G>, M: Size, N: 2..((M - 1) - (M - 1) / 2) + 1>(instance a: F) -> F { a }";
        let (decls, errors) = parse_decls(src);
        assert!(errors.is_empty(), "errors: {:?}", errors);
        assert_eq!(decls.len(), 1);
    }

    #[test]
    fn parse_spartan_tvars() {
        let src = "fn bullet_collect<G: Group, F: Scalar<G>, M: Size, N: 2..((M - 1) - (M - 1) / 2) + 1>(instance a: F) -> F { a }";
        let (decls, errors) = parse_decls(src);
        assert!(errors.is_empty(), "errors: {:?}", errors);
        assert_eq!(decls.len(), 1);
    }

    #[test]
    fn parse_eval_selector() {
        let src = "fn f<F: Field>(instance p: F) -> F { eval<0>(p) }";
        let (decls, errors) = parse_decls(src);
        assert!(errors.is_empty(), "errors: {:?}", errors);
        assert_eq!(decls.len(), 1);
    }

    #[test]
    fn parse_ram_range() {
        let src = "fn f<F: Field>(instance x: [F; 4]) -> F { x[0..3] }";
        let (decls, errors) = parse_decls(src);
        assert!(errors.is_empty(), "errors: {:?}", errors);
        assert_eq!(decls.len(), 1);
    }

    #[test]
    fn parse_ram_complex_range() {
        let src = "fn f<F: Field, M: Size>(instance x: [F; M]) -> F { x[((M - 1) - (M - 1) / 2)..(M - 1)] }";
        let (decls, errors) = parse_decls(src);
        assert!(errors.is_empty(), "errors: {:?}", errors);
        assert_eq!(decls.len(), 1);
    }

    #[test]
    fn parse_ram_range_paren_start() {
        let src = "fn f<F: Field, M: Size>(instance x: [F; M]) -> F { x[(M - 1)..(M - 1)] }";
        let (decls, errors) = parse_decls(src);
        assert!(errors.is_empty(), "errors: {:?}", errors);
        assert_eq!(decls.len(), 1);
    }

    #[test]
    fn parse_ram_range_simple_start() {
        let src = "fn f<F: Field, M: Size>(instance x: [F; M]) -> F { x[M..(M - 1)] }";
        let (decls, errors) = parse_decls(src);
        assert!(errors.is_empty(), "errors: {:?}", errors);
        assert_eq!(decls.len(), 1);
    }

    /// `..` reads its bounds as sizes at any length, and a stepped range only exists where
    /// `,` cannot separate items.
    #[test]
    fn parse_ranges() {
        let parse = |exp: &str| {
            let src = format!("fn f<F: Field, M: Size>(instance x: [F; M]) -> F {{ {exp} }}");
            parse_decls(&src)
        };
        let body = |exp: &str| {
            let (mut decls, errors) = parse(exp);
            assert!(errors.is_empty(), "{exp}: {errors:?}");
            decls.remove(0).node.body.body().expect("a body")
        };
        let long = ["(M - M)"; 6].join(" + ");
        for (exp, step) in [
            (format!("x[{long}..M]"), false),
            (format!("x[{long}, {long} + 1..M]"), true),
            (format!("x[0, {long} + 1..M]"), true),
            (
                format!("x[((((((((((((((((({long})))))))))))))))))..M]"),
                false,
            ),
        ] {
            let tree = body(&exp);
            let UExp::Ram(_, index) = tree.node() else {
                panic!("expected an index: {exp}");
            };
            let UExp::Range(range) = &tree.exprs[*index] else {
                panic!("expected a range: {exp}");
            };
            assert_eq!(range.step.is_some(), step, "{exp}");
        }
        // A size not followed by `..` is an expression.
        let tree = body(&format!("x[{long}]"));
        let UExp::Ram(_, index) = tree.node() else {
            panic!("expected an index");
        };
        assert!(matches!(tree.exprs[*index], UExp::Bin(..)));
        // Arithmetic binds tighter than `..`, and `..` tighter than `++` and `==`.
        let tree = body("0..M + 1");
        assert!(
            matches!(tree.node(), UExp::Range(r) if matches!(r.end.as_ref().unwrap().node, Size::Add(..)))
        );
        for (exp, op, range_on_left) in [
            ("0..M ++ x", BinOp::Concat, true),
            ("x ++ 0..M", BinOp::Concat, false),
            ("x == 0..M", BinOp::Equ, false),
            ("x != 0..M", BinOp::Neq, false),
        ] {
            let tree = body(exp);
            let UExp::Bin(found, l, r) = tree.node() else {
                panic!("expected an operation: {exp}");
            };
            let range = if range_on_left { l } else { r };
            assert!(
                *found == op && matches!(tree.exprs[*range], UExp::Range(_)),
                "{exp}"
            );
        }
        let tree = body("x * 2 ++ x");
        assert!(matches!(tree.node(), UExp::Bin(BinOp::Concat, l, _)
            if matches!(tree.exprs[*l], UExp::Bin(BinOp::Mul, ..))));
        // Outside an index or a domain, `,` separates items: never a stepped range.
        for exp in [
            format!("[{long}, {long}]"),
            "[x, 1..3]".into(),
            "[0, 2..M]".into(),
        ] {
            let tree = body(&exp);
            assert!(
                matches!(tree.node(), UExp::Vec(elems) if elems.len() == 2),
                "{exp}"
            );
        }
        // A comprehension's domain takes a stepped range.
        let tree = body("[i for i in 0, 2..M]");
        let UExp::Map(_, _, domain) = tree.node() else {
            panic!("expected a comprehension");
        };
        assert!(matches!(&tree.exprs[*domain], UExp::Range(r) if r.step.is_some()));
        // A bound must be a size, and `,` in an index must start a stepped range.
        for exp in ["x[f(M)..M]", "x[0, 1]"] {
            assert!(!parse(exp).1.is_empty(), "{exp}");
        }
    }

    #[test]
    fn parse_reduce_with_eval() {
        let src = r#"fn f<F: Field>(instance p: F) -> F {
            reduce(+, [eval<0>(p, t) for t in [0, 1]])
        }"#;
        let (decls, errors) = parse_decls(src);
        assert!(errors.is_empty(), "errors: {:?}", errors);
        assert_eq!(decls.len(), 1);
    }

    #[test]
    fn parse_record_return_type() {
        let src = "fn f<F: Field>(instance a: F) -> { x: F, y: F } { a }";
        let (decls, errors) = parse_decls(src);
        assert!(errors.is_empty(), "errors: {:?}", errors);
        assert_eq!(decls.len(), 1);
    }

    #[test]
    fn parse_spartan_bullet_body() {
        let src = r#"fn bullet_collect<G: Group, F: Scalar<G>, M: Size, N: 2..((M - 1) - (M - 1) / 2) + 1>(
    vkey g_base: G,
    vkey h_base: G,
    vkey g_folded: [G; 2^N],
    witness a_folded: [F; 2^N],
    witness x_folded: [F; 2^N],
    witness y_folded: F,
    witness r_Upsilon_folded: F
) -> { challenges: [F; N], challenges_inv: [F; N], Ls: [G; N], Rs: [G; N], final_x: F, final_y: F, final_r: F } {
    let x_1 = x_folded[0..2^(N-1)];
    let inner = bullet_collect(g_base, h_base, next_g, next_a, next_x, next_y, next_r);
    {|
        challenges: [c] ++ inner.challenges,
        final_x: inner.final_x
    |}
}"#;
        let (decls, errors) = parse_decls(src);
        assert!(errors.is_empty(), "errors: {:?}", errors);
        assert_eq!(decls.len(), 1);
    }

    #[test]
    fn parse_spartan_proto() {
        let src = r#"proto spartan<G: Group, F: Scalar<G>, M: Size>(
    instance mat_a_t:   Poly<F, 2*M, 1>,
    instance io:        [F; 2^(M - 1) - 1],
    witness az:       [F; 2^M]
) where
    az * bz == cz
{
    ()
}"#;
        let (decls, errors) = parse_decls(src);
        assert!(errors.is_empty(), "errors: {:?}", errors);
        assert_eq!(decls.len(), 1);
    }

    #[test]
    fn parse_proto_simple() {
        let src = r#"proto p<G: Group, F: Scalar<G>, M: Size>(
    instance a: Poly<F, 2*M, 1>
) where
    a == b
{
    ()
}"#;
        let (decls, errors) = parse_decls(src);
        assert!(errors.is_empty(), "errors: {:?}", errors);
        assert_eq!(decls.len(), 1);
    }

    #[test]
    fn parse_proto_minimal() {
        let src = "proto p<F: Field>(instance a: F) where a == b { () }";
        let (decls, errors) = parse_decls(src);
        assert!(errors.is_empty(), "errors: {:?}", errors);
        assert_eq!(decls.len(), 1);
    }

    #[test]
    fn parse_proto_where_mul() {
        let src = "proto p<F: Field>(instance a: F, instance b: F, instance c: F) where a * b == c { () }";
        let (decls, errors) = parse_decls(src);
        assert!(errors.is_empty(), "errors: {:?}", errors);
        assert_eq!(decls.len(), 1);
    }

    #[test]
    fn parse_proto_no_where() {
        // With the new design, the where clause uses the same parser as
        // the body, so bare expressions are syntactically valid.
        // Type checking (not parsing) determines if the relation is valid.
        let src = "proto p<F: Field>(instance a: F) where a { () }";
        let (decls, errors) = parse_decls(src);
        assert!(errors.is_empty(), "errors: {:?}", errors);
        assert_eq!(decls.len(), 1);
    }

    #[test]
    fn parse_proto_where_eq() {
        let src = "proto p<F: Field>(instance a: F) where a == b { () }";
        let (decls, errors) = parse_decls(src);
        assert!(errors.is_empty(), "errors: {:?}", errors);
        assert_eq!(decls.len(), 1);
    }

    #[test]
    fn parse_proto_let_body() {
        let src = "proto p<F: Field>(instance a: F) where a == b { let r = a; r }";
        let (decls, errors) = parse_decls(src);
        assert!(errors.is_empty(), "errors: {:?}", errors);
        assert_eq!(decls.len(), 1);
    }

    #[test]
    fn parse_eq_weights() {
        let src = r#"fn eq_weights<G: Group, F: Scalar<G>>(instance x: [F; 1]) -> [F; 2] {
    [(1 - x[0]), x[0]]
}"#;
        let (decls, errors) = parse_decls(src);
        assert!(errors.is_empty(), "errors: {:?}", errors);
        assert_eq!(decls.len(), 1);
    }

    #[test]
    fn parse_with_comments() {
        let src = r#"// This is a comment
fn f<F: Field>(instance a: F) -> F { a }"#;
        let (decls, errors) = parse_decls(src);
        assert!(errors.is_empty(), "errors: {:?}", errors);
        assert_eq!(decls.len(), 1);
    }

    #[test]
    fn parse_range_kind_simple() {
        let src = "fn f<G: Group, F: Scalar<G>, M: Size, V: 3..M + 1>(instance a: F) -> F { a }";
        let (decls, errors) = parse_decls(src);
        assert!(errors.is_empty(), "errors: {:?}", errors);
        assert_eq!(decls.len(), 1);
    }

    #[test]
    fn parse_range_kind_long_name() {
        let src = "fn f<F: Field, NUM_VARS_CONST: Size, V: 3..NUM_VARS_CONST + 1, MAX_DEGREE_CONST: Size>(instance a: F) -> F { a }";
        let (decls, errors) = parse_decls(src);
        assert!(errors.is_empty(), "errors: {:?}", errors);
        assert_eq!(decls.len(), 1);
    }

    #[test]
    fn parse_sumcheck_round() {
        let src = r#"fn f<F: Field, NUM_VARS_CONST: Size, V: 3..NUM_VARS_CONST + 1, MAX_DEGREE_CONST: Size>(
    witness curr_poly: Poly<F, V, MAX_DEGREE_CONST>,
    instance points: [F; MAX_DEGREE_CONST + 1],
    instance challenges: [F; NUM_VARS_CONST - V + 1],
    instance prev_eval: F,
    instance ch: F,
    instance curr_round: Fin<NUM_VARS_CONST>
) -> Unit {
    let residual_poly = eval(curr_poly, [ch]);
}"#;
        let (decls, errors) = parse_decls(src);
        assert!(errors.is_empty(), "errors: {:?}", errors);
        assert_eq!(decls.len(), 1);
    }

    #[test]
    fn parse_nested_map_comprehension() {
        let src = r#"fn f<F: Field>(instance p: F) -> F {
    reduce(+, [
        eval<0>(p, t)
        for t in [
            [p[(i / 2) % 2] for j in 0..3]
            for i in 0..4
        ]
    ])
}"#;
        let (decls, errors) = parse_decls(src);
        assert!(errors.is_empty(), "errors: {:?}", errors);
        assert_eq!(decls.len(), 1);
    }

    #[test]
    fn parse_map_with_eval_selector() {
        let src = r#"fn f<F: Field>(instance p: F) -> F {
    [eval<0>(p, t) for t in [0, 1]]
}"#;
        let (decls, errors) = parse_decls(src);
        assert!(errors.is_empty(), "errors: {:?}", errors);
        assert_eq!(decls.len(), 1);
    }

    #[test]
    fn parse_reduce_with_map_eval() {
        let src = r#"fn f<F: Field>(instance p: F) -> F {
    reduce(+, [
        eval<0>(p, t)
        for t in [
            [p[(i / 2) % 2] for j in 0..3]
            for i in 0..4
        ]
    ])
}"#;
        let (decls, errors) = parse_decls(src);
        assert!(errors.is_empty(), "errors: {:?}", errors);
        assert_eq!(decls.len(), 1);
    }

    #[test]
    fn parse_two_eq_weights() {
        let src = r#"fn eq_weights<G: Group, F: Scalar<G>>(instance x: [F; 1]) -> [F; 2] {
    [(1 - x[0]), x[0]]
}
fn eq_weights<G: Group, F: Scalar<G>, EK: 2..21>(instance x: [F; EK]) -> [F; 2^EK] {
    let x_lo = x[0..(EK-1)];
    let a    = x[EK-1];
    let prev = eq_weights(x_lo);
    (prev * (1 - a)) ++ (prev * a)
}"#;
        let (decls, errors) = parse_decls(src);
        assert!(errors.is_empty(), "errors: {:?}", errors);
        assert_eq!(decls.len(), 2);
    }

    #[test]
    fn parse_comments_and_two_eq_weights() {
        let src = r#"// Comment 1
// Comment 2

fn eq_weights<G: Group, F: Scalar<G>>(instance x: [F; 1]) -> [F; 2] {
    [(1 - x[0]), x[0]]
}
fn eq_weights<G: Group, F: Scalar<G>, EK: 2..21>(instance x: [F; EK]) -> [F; 2^EK] {
    let x_lo = x[0..(EK-1)];
    let a    = x[EK-1];
    let prev = eq_weights(x_lo);
    (prev * (1 - a)) ++ (prev * a)
}"#;
        let (decls, errors) = parse_decls(src);
        assert!(errors.is_empty(), "errors: {:?}", errors);
        assert_eq!(decls.len(), 2);
    }

    #[test]
    fn parse_sc_recurse_d3_prefix() {
        let src = r#"fn sumcheck_deg3<G: Group, F: Scalar<G>, M: Size, V: 3..M + 1>(
    instance curr_poly:       Poly<F, V, 3>,
    instance points:          [F; 4],
    instance prev_challenges: [F; M - V + 1],
    instance prev_eval:       F,
    instance round_challenge: F,
    instance curr_round:      Fin<M>,
    vkey g_evs_d3:            [G; 4],
    vkey h_evs:               G
) -> { final_eval: F, challenges: [F; M] } {
    let residual_poly = eval(curr_poly, [round_challenge]);
    let round_poly = reduce(+, [
        eval<0>(residual_poly, tail)
        for tail in [
            [points[(i / (2^j)) % 2] for j in 0..(V - 2)]
            for i in 0..(2^(V - 2))
        ]
    ]);
    let evs_local = [round_poly(t) for t in points];
    evs <- evs_local;
    verify(prev_eval == evs[0] + evs[1]);
    let g = interpolate(points, evs);
    r_next <- challenge<F>;
    let next_prev = g(r_next);
    let new_challenges = prev_challenges ++ [r_next];

    let r_poly_sc = random<F>;
    comm_evs <- dot(g_evs_d3, evs) + h_evs * r_poly_sc;
    let r_eval_sc = random<F>;
    comm_eval_sc <- g_evs_d3[0] * next_prev + h_evs * r_eval_sc;
    let d_vec_sc = [random<F> for i in 0..4];
    let r_delta_sc = random<F>;
    let r_beta_sc = random<F>;
    delta_sc <- dot(g_evs_d3, d_vec_sc) + h_evs * r_delta_sc;
    let a_d_dot_sc = dot(d_vec_sc, evs);
    beta_sc <- g_evs_d3[0] * a_d_dot_sc + h_evs * r_beta_sc;
    c_sc <- challenge<F>;
    z_vec_sc <- [c_sc * evs[i] + d_vec_sc[i] for i in 0..4];
    z_delta_sc <- c_sc * r_poly_sc + r_delta_sc;
    z_beta_sc <- c_sc * r_eval_sc + r_beta_sc;
    verify(dot(g_evs_d3, z_vec_sc) + h_evs * z_delta_sc == comm_evs * c_sc + delta_sc);

    sumcheck_deg3(residual_poly, points, new_challenges, next_prev, r_next, curr_round + 1, g_evs_d3, h_evs)
}"#;
        let (decls, errors) = parse_decls(src);
        assert!(errors.is_empty(), "errors: {:?}", errors);
        assert_eq!(decls.len(), 1);
    }

    #[test]
    fn parse_schnorr() {
        let src = include_str!("../../../examples/schnorr/schnorr.zippel");
        let (decls, errors) = parse_decls(src);
        assert!(errors.is_empty(), "errors: {:?}", errors);
        assert_eq!(decls.len(), 1);
    }

    /// Golden test: chumsky parser parses the example without errors.
    fn check_golden(path: &str) {
        let src = std::fs::read_to_string(path).unwrap();
        let (decls, errors) = parse_decls(&src);
        assert!(errors.is_empty(), "{}: parse errors: {:?}", path, errors);
        assert!(!decls.is_empty(), "{}: parsed zero declarations", path);
    }

    macro_rules! golden_test {
        ($name:ident, $path:literal) => {
            #[test]
            fn $name() {
                check_golden($path);
            }
        };
    }

    golden_test!(golden_bccgp, "../examples/bccgp/bccgp.zippel");
    golden_test!(golden_cds, "../examples/cds/cds.zippel");
    golden_test!(
        golden_coin_proof,
        "../examples/coin_proof/coin_proof.zippel"
    );
    golden_test!(
        golden_pedersen_eq,
        "../examples/pedersen_eq/pedersen_eq.zippel"
    );
    golden_test!(golden_cp, "../examples/cp/cp.zippel");
    golden_test!(golden_dekart, "../examples/dekart/dekart.zippel");
    golden_test!(golden_dory_ipa, "../examples/dory_ipa/dory_ipa.zippel");
    golden_test!(golden_groth16, "../examples/groth16/groth16.zippel");
    golden_test!(golden_hadamard, "../examples/hadamard/hadamard.zippel");
    golden_test!(
        golden_hyperplonk_piop,
        "../examples/hyperplonk_piop/hyperplonk_piop.zippel"
    );
    golden_test!(
        golden_hyperplonk_multiset,
        "../examples/hyperplonk_multiset/hyperplonk_multiset.zippel"
    );
    golden_test!(
        golden_hyperplonk_permutation,
        "../examples/hyperplonk_permutation/hyperplonk_permutation.zippel"
    );
    golden_test!(
        golden_hyperplonk_productcheck,
        "../examples/hyperplonk_productcheck/hyperplonk_productcheck.zippel"
    );
    golden_test!(
        golden_hyperplonk_zerocheck,
        "../examples/hyperplonk_zerocheck/hyperplonk_zerocheck.zippel"
    );
    golden_test!(golden_hyrax_ipa, "../examples/hyrax_ipa/hyrax_ipa.zippel");
    golden_test!(golden_hyrax_pcs, "../examples/hyrax_pcs/hyrax_pcs.zippel");
    golden_test!(
        golden_hyrax_podp,
        "../examples/hyrax_podp/hyrax_podp.zippel"
    );
    golden_test!(golden_hyrax_pop, "../examples/hyrax_pop/hyrax_pop.zippel");
    golden_test!(golden_ipa, "../examples/ipa/ipa.zippel");
    golden_test!(
        golden_ipa_weighted,
        "../examples/ipa_weighted/ipa_weighted.zippel"
    );
    golden_test!(golden_kzg, "../examples/kzg/kzg.zippel");
    golden_test!(golden_kzh, "../examples/kzh/kzh.zippel");
    golden_test!(
        golden_marlin_kzg,
        "../examples/marlin_kzg/marlin_kzg.zippel"
    );
    golden_test!(
        golden_membership,
        "../examples/membership/membership.zippel"
    );
    golden_test!(
        golden_mle_sumcheck,
        "../examples/mle_sumcheck/mle_sumcheck.zippel"
    );
    golden_test!(
        golden_okamoto_elgamal,
        "../examples/okamoto_elgamal/okamoto_elgamal.zippel"
    );
    golden_test!(golden_okamoto, "../examples/okamoto/okamoto.zippel");
    golden_test!(golden_pari, "../examples/pari/pari.zippel");
    golden_test!(golden_pst13, "../examples/pst13/pst13.zippel");
    golden_test!(
        golden_r1cs_sigma,
        "../examples/r1cs_sigma/r1cs_sigma.zippel"
    );
    golden_test!(
        golden_schnorr_3round,
        "../examples/schnorr_3round/schnorr_3round.zippel"
    );
    golden_test!(golden_schnorr, "../examples/schnorr/schnorr.zippel");
    golden_test!(golden_spartan, "../examples/spartan/spartan.zippel");
    golden_test!(
        golden_sumcheck_full,
        "../examples/sumcheck/sumcheck_full.zippel"
    );
    golden_test!(golden_sumcheck, "../examples/sumcheck/sumcheck.zippel");
    golden_test!(golden_zerocheck, "../examples/zerocheck/zerocheck.zippel");
    golden_test!(
        golden_zeromorph_kzg,
        "../examples/zeromorph_kzg/zeromorph_kzg.zippel"
    );

    // ── Span correctness tests ──────────────────────────────────────────

    #[test]
    fn span_decl_covers_full_source() {
        let src = "fn f<F: Field>(instance a: F) -> F { a }";
        let (decls, errors) = parse_decls(src);
        assert!(errors.is_empty(), "errors: {:?}", errors);
        assert_eq!(decls.len(), 1);
        let span = &decls[0].span;
        assert_eq!(span.start, 0, "decl span should start at 0");
        assert_eq!(span.end, src.len(), "decl span should cover full source");
    }

    #[test]
    fn span_multiple_decls_nonzero() {
        let src =
            "fn f<F: Field>(instance a: F) -> F { a }\nfn g<F: Field>(instance b: F) -> F { b }";
        let (decls, errors) = parse_decls(src);
        assert!(errors.is_empty(), "errors: {:?}", errors);
        assert_eq!(decls.len(), 2);
        for d in &decls {
            assert!(d.span.start < d.span.end, "span should be non-empty");
        }
        // First decl starts at 0, second starts after first
        assert_eq!(decls[0].span.start, 0);
        assert!(decls[1].span.start > decls[0].span.start);
    }
}
