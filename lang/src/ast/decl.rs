use crate::ast::phase::{Concrete, Parsed, Phase};
use thiserror::Error;

use crate::ast::exp::ExpTraversal;
use crate::ast::item::TypeAliases;
use crate::ast::size::EvalError;
use crate::ast::spanned::Spanned;
use crate::ast::{Args, CSig, Expr, Sig};
use crate::id::{Tid, TidSubst, Vid};
use crate::typ::infer::{Cx, TypeError, TypeTable, VarTypes};
use crate::typ::subst::SubstError;
use crate::typ::{CKind, CTyp, RangeError, SizeSubsts, TypeVars};
use share::{Ctx, Set};

/// Body of a Zippel declaration (a protocol or a function), in phase `P`.
/// Specs are given either by an explicit relation on inputs (precondition)
/// or by the return type of the function.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum Body<P: Phase> {
    /// A protocol body declaration
    ///
    /// # fields
    /// - `body`: The body of the protocol.
    /// - `relation`: The relation describing the protocol — a single
    ///   `Bool` expression from the `where` clause, combined with `&&`
    ///   and let bindings. The graph wraps it in `Assert` (the relation
    ///   IS the assertion).
    Proto {
        /// Executable part of the protocol, lowered into the DAG; `None`
        /// for an empty body `{}`.
        body: Option<Expr<P>>,
        /// The `Bool` relation this protocol must satisfy; the graph
        /// builder turns it into the protocol's assertion.
        relation: Expr<P>,
    },

    /// A function body declaration
    ///
    /// # fields
    /// - `body`: The body of the function. `None` for an empty body `{}`,
    ///   which is semantically equivalent to `Unit`.
    Func {
        /// The body of the function. `None` for an empty body `{}`,
        /// which is semantically equivalent to `Unit`.
        body: Option<Expr<P>>,
    },
}

/// A zippel declaration is either a protocol or a function.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Decl<P: Phase> {
    /// Name, size-type variables, arguments, and (for functions) return type.
    pub sig: Sig<P>,
    /// What the declaration computes: protocol, function, or type alias.
    pub body: Body<P>,
}

/// Failures raised while concretizing a symbolically sized declaration.
#[derive(Error, Debug)]
pub enum DeclError {
    /// A size expression in the declaration could not be evaluated to a `usize`.
    #[error("DeclError: Error evaluating size type variables: \n\n{0}")]
    EvalError(#[from] EvalError),
    /// A `Range` size-type variable of the named signature violates its own
    /// `start`/`end`/`step` well-formedness check after substitution.
    #[error("DeclError: Invalid ranges in declaration {0}: \n\n{1}")]
    InvalidRange(CSig, RangeError),
    /// Substituting size-type variables into the declaration's types failed.
    #[error("DeclError: {0}")]
    SubstError(#[from] SubstError),
}

impl<P: Phase> Body<P> {
    /// Whether this body is a protocol body (has a relation).
    pub fn is_proto(&self) -> bool {
        matches!(self, Body::Proto { .. })
    }

    /// Whether this body is a function body.
    pub fn is_func(&self) -> bool {
        matches!(self, Body::Func { .. })
    }

    /// Consumes the body and returns its expression, `None` for an empty body.
    pub fn body(self) -> Option<Expr<P>> {
        match self {
            Body::Proto { body, .. } => body,
            Body::Func { body } => body,
        }
    }
    /// Consumes the body and returns the protocol relation, or `None` for
    /// function bodies and type aliases.
    pub fn relation(self) -> Option<Expr<P>> {
        match self {
            Body::Proto { relation, .. } => Some(relation),
            _ => None,
        }
    }
}

/// Useful constructors
impl<P: Phase> Decl<P> {
    /// Builds a protocol declaration: a signature with no return type plus a
    /// [`Body::Proto`] holding the `where`-clause relation and optional body.
    pub fn proto(
        name: Spanned<Vid>,
        typevars: Spanned<TypeVars<P>>,
        args: Spanned<Args<P>>,
        relation: Expr<P>,
        body: Option<Expr<P>>,
    ) -> Self {
        let sig = Sig {
            name,
            typevars,
            args,
            ret: None,
        };
        let body = Body::Proto { relation, body };
        Decl { sig, body }
    }

    /// Builds a function declaration from its signature parts and optional body.
    pub fn func(
        name: Spanned<Vid>,
        typevars: Spanned<TypeVars<P>>,
        args: Spanned<Args<P>>,
        ret: Option<Spanned<P::Typ>>,
        body: Option<Expr<P>>,
    ) -> Self {
        let sig = Sig {
            name,
            typevars,
            args,
            ret,
        };
        let body = Body::Func { body };
        Decl { sig, body }
    }
}

/// A collection of declarations
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Decls<P: Phase>(pub Vec<Decl<P>>);

/// Untyped body with symbolic sizes
pub type UBody = Body<Parsed>;

/// Concrete body: full-magnitude literals, machine-sized ranges
pub type CBody = Body<Concrete>;

/// Untyped decl with symbolic sizes
pub type UDecl = Decl<Parsed>;

/// Concrete declaration: `usize` signature, full-magnitude body literals
pub type CDecl = Decl<Concrete>;

/// Untyped declarations with symbolic sizes
pub type UDecls = Decls<Parsed>;

/// Concrete declarations
pub type CDecls = Decls<Concrete>;

impl UDecl {
    /// Returns every range-variable substitution, evaluating dependent bounds in
    /// declaration order. Supplied sizes evaluate bounds; they do not pin range variables.
    ///
    /// # Errors
    /// Returns `DeclError::SubstError` if a size-type variable cannot be
    /// enumerated (for example a non-`Range` kind or an unbound variable).
    pub fn get_size_substitutions(
        &'_ self,
        sizes: &Ctx<Tid, usize>,
    ) -> Result<Set<SizeSubsts>, DeclError> {
        Ok(SizeSubsts::from_typevars(&self.sig.typevars.node, sizes)?)
    }

    /// Concretize a declaration with a given size substitution
    ///
    /// # Errors
    /// Returns `DeclError::EvalError` if a size expression in the signature or
    /// body cannot be evaluated under `substs`, and `DeclError::InvalidRange`
    /// if a resulting `Range` fails its well-formedness check.
    pub fn concretize(
        &self,
        substs: &SizeSubsts,
        aliases: &TypeAliases,
    ) -> Result<CDecl, DeclError> {
        let mut csig = self.sig.concretize(&substs.0, aliases)?;
        let cbody = self.body.clone().traverse_exp(
            &mut |literal| literal.eval_literal(&substs.0),
            &mut |size| size.node.eval(&substs.0),
            &mut |range| range.concretize(&substs.0),
        )?;

        // Remove typevars substituted
        csig.typevars.node = csig
            .typevars
            .node
            .into_iter()
            .filter(|tv| !substs.contains(&tv.id.node))
            .collect();

        // Check the ranges
        csig.check_ranges()
            .map_err(|e| DeclError::InvalidRange(csig.clone(), e))?;
        Ok(CDecl {
            sig: csig.clone(),
            body: {
                cbody
                    .check_ranges()
                    .map_err(|e| DeclError::InvalidRange(csig.clone(), e))?;
                cbody
            },
        })
    }
}

impl<P: Phase> IntoIterator for Decls<P> {
    type Item = Decl<P>;
    type IntoIter = std::vec::IntoIter<Decl<P>>;

    fn into_iter(self) -> Self::IntoIter {
        self.0.into_iter()
    }
}

impl<P: Phase> FromIterator<Decl<P>> for Decls<P> {
    fn from_iter<I: IntoIterator<Item = Decl<P>>>(iter: I) -> Self {
        Decls(iter.into_iter().collect())
    }
}

impl CBody {
    /// Type-checks this body against its own (concretized) signature and the
    /// set of visible function signatures `fctx`, returning the type of every node.
    ///
    /// The kind context is taken from the signature's type variables, and
    /// singleton `Range` type variables are additionally bound as `Fin` values
    /// so they can be used as ordinary scalars inside the body.
    ///
    /// # Errors
    /// Returns a `TypeError` if inference of the relation or body fails; if a
    /// protocol relation is not relation-pure (mentions `Challenge`, `Log`, or
    /// `Verify`); if the relation does not infer to `Bool`; if a
    /// protocol body does not infer to `Unit`; or if a function body's type
    /// (`Unit` for `{}`) does not fit the declared return type (`CTyp::fits`).
    pub fn typecheck(&self, sig: CSig, fctx: &Set<CSig>) -> Result<BodyTypes, TypeError> {
        let mut types = BodyTypes::default();
        // Kind context
        let kctx = sig.typevars.node.to_ctx();
        // The arguments' types, and singleton size constants, go into `vctx`.
        let mut vctx = sig.args.node.to_ctx();
        for (tid, kind) in kctx.iter() {
            if let CKind::Range(r) = kind
                && r.step() == 1
                && r.end() == r.start() + 1
            {
                vctx.insert(&Vid::new(&tid.0), &CTyp::Fin(r.clone()));
            }
        }
        let mut vctx = VarTypes::new(vctx);
        match self {
            Body::Proto { body, relation } => {
                // Relation must be relation-pure (no Challenge/Log/Verify)
                if !relation.root().is_relation_pure() {
                    return Err(TypeError::decl(
                        &sig.name,
                        TypeError::located(relation.span(), TypeError::NotPureRel),
                    ));
                }
                // Relation must infer to Bool (the relation IS the assertion)
                let rel_typ = relation.root().infer(
                    &Cx { kctx: &kctx, fctx },
                    &mut vctx,
                    &mut types.relation,
                )?;
                if !matches!(rel_typ, CTyp::Bool) {
                    return Err(TypeError::decl(
                        &sig.name,
                        TypeError::located(
                            relation.span(),
                            TypeError::RelationNotBool(kctx.clone(), rel_typ.clone()),
                        ),
                    ));
                }
                // Body must infer to Unit (empty body is Unit)
                if let Some(body) = body {
                    let br =
                        body.root()
                            .infer(&Cx { kctx: &kctx, fctx }, &mut vctx, &mut types.body)?;
                    if br != CTyp::Unit {
                        let last = crate::typ::infer::tail(body.root());
                        return Err(TypeError::decl(
                            &sig.name,
                            TypeError::located(
                                last.span(),
                                TypeError::Unit(kctx.clone(), br.clone()),
                            ),
                        ));
                    }
                }
                Ok(types)
            }
            Body::Func { body } => {
                // The return type: its annotation, or `Unit` when it has none.
                let ret = sig.ret.as_ref().map_or(CTyp::Unit, |r| r.node.clone());
                match body {
                    Some(body) => {
                        let br = body.root().infer(
                            &Cx { kctx: &kctx, fctx },
                            &mut vctx,
                            &mut types.body,
                        )?;
                        if br.fits(&ret, &kctx) {
                            Ok(types)
                        } else {
                            Err(TypeError::decl(
                                &sig.name,
                                TypeError::located(
                                    body.span(),
                                    TypeError::FuncRet(
                                        kctx.clone(),
                                        sig.name.node.clone(),
                                        sig.ret.clone(),
                                        br.clone(),
                                    ),
                                ),
                            ))
                        }
                    }
                    None => match &sig.ret {
                        // Empty body `{}` is semantically Unit, checked like any other body; with
                        // no annotation it returns `Unit`, which always fits.
                        Some(annotation) if !CTyp::Unit.fits(&annotation.node, &kctx) => {
                            Err(TypeError::decl(
                                &sig.name,
                                TypeError::located(
                                    &annotation.span,
                                    TypeError::FuncRet(
                                        kctx.clone(),
                                        sig.name.node.clone(),
                                        sig.ret.clone(),
                                        CTyp::Unit,
                                    ),
                                ),
                            ))
                        }
                        _ => Ok(types),
                    },
                }
            }
        }
    }
}

/// The types inference gave the nodes of a body's trees (see [`CBody::typecheck`]).
#[derive(Debug, Default, Clone)]
pub struct BodyTypes {
    /// The `where` clause's nodes.
    pub relation: TypeTable,
    /// The body's nodes.
    pub body: TypeTable,
}

impl<P: Phase> ExpTraversal<P> for Body<P> {
    type Output<Q: Phase> = Body<Q>;
    fn traverse_exp<Q: Phase, E>(
        self,
        literal: &mut dyn FnMut(P::Literal) -> Result<Q::Literal, E>,
        size: &mut dyn FnMut(P::Size) -> Result<Q::Size, E>,
        range: &mut dyn FnMut(P::Range) -> Result<Q::Range, E>,
    ) -> Result<Body<Q>, E> {
        match self {
            Body::Proto { relation, body } => Ok(Body::Proto {
                relation: relation.traverse_exp(literal, size, range)?,
                body: body
                    .map(|b| b.traverse_exp(literal, size, range))
                    .transpose()?,
            }),
            Body::Func { body } => Ok(Body::Func {
                body: body
                    .map(|b| b.traverse_exp(literal, size, range))
                    .transpose()?,
            }),
        }
    }
}

impl TidSubst for CBody {
    fn map_tids(&mut self, f: &dyn Fn(&Tid) -> Option<Tid>) {
        match self {
            Body::Proto { relation, body } => {
                relation.map_tids(f);
                if let Some(body) = body {
                    body.map_tids(f);
                }
            }
            Body::Func { body } => {
                if let Some(body) = body {
                    body.map_tids(f);
                }
            }
        }
    }
}

impl CBody {
    /// Checks every range and `eval` selector in the relation and body.
    ///
    /// # Errors
    /// The first malformed range.
    pub fn check_ranges(&self) -> Result<(), RangeError> {
        match self {
            Body::Proto { relation, body } => {
                relation.check_ranges()?;
                body.as_ref()
                    .map_or(Ok(()), crate::ast::CExpr::check_ranges)
            }
            Body::Func { body } => body
                .as_ref()
                .map_or(Ok(()), crate::ast::CExpr::check_ranges),
        }
    }
}
