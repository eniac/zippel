//! Public polynomial arguments: an `instance` or `vkey` argument of a proto is absorbed into
//! the transcript, so a polynomial in it must have a canonical encoding. Univariate and
//! multilinear ones do (coefficients, an evaluation table), and so does any polynomial in one
//! variable (its coefficients); a general polynomial in two or more variables may be an
//! unexpanded product, which has none short of expanding it. A protocol takes such a
//! polynomial as its multilinear factors and builds it in the body.

use std::ops::Range;

use crate::ast::decl::CBody;
use crate::ast::sig::CSig;
use crate::diagnostic::Diagnostic;
use crate::typ::PolyTyp;
use lang_derive::Diagnostic as DiagnosticDerive;

/// E0015: A public proto argument holds a general polynomial in two or more variables.
#[derive(DiagnosticDerive)]
#[diag(
    "public argument `{$name}` holds a general polynomial",
    code = "E0015",
    error,
    Semantic
)]
struct PublicGeneralPoly {
    #[span(label = "absorbed into the transcript, which needs a `Uni` or `Mle` polynomial")]
    span: Range<usize>,
    name: String,
    #[note(
        "pass its multilinear factors (e.g. `[Mle<F, N>; D]`) and build it in the body with \
         `reduce(*, factors)`"
    )]
    _note: (),
}

/// A diagnostic for each public argument of a proto among `instances` whose type holds a
/// general polynomial in two or more variables.
pub(super) fn check_public_poly_args<'a>(
    instances: impl IntoIterator<Item = (&'a CSig, &'a CBody)>,
) -> Vec<(&'a CSig, Diagnostic)> {
    let general =
        |shape: &PolyTyp<usize>| matches!(shape, PolyTyp::General { vars, .. } if *vars >= 2);
    instances
        .into_iter()
        .filter(|(_, body)| body.is_proto())
        .flat_map(|(sig, _)| {
            sig.args.node.0.iter().filter_map(move |arg| {
                let arg = &arg.node;
                (arg.qualifier.is_public() && arg.typ.node.any_poly(&general)).then(|| {
                    let diagnostic = PublicGeneralPoly {
                        span: arg.typ.span.clone(),
                        name: arg.id.node.0.clone(),
                        _note: (),
                    }
                    .build();
                    (sig, diagnostic)
                })
            })
        })
        .collect()
}
