//! Size binding validator — checks that size variables used in types are
//! declared in the typevar list.
//!
//! Size variables are `Size::Var(Tid)` values that appear in:
//! - `UTyp::Poly(_, shape)` — the polynomial's sizes
//! - `UTyp::Vec(_, N)` — vector length
//! - `UTyp::Fin(Range<N>)` — finite range
//! - `Range<N>` — range bounds in typevar kinds

use crate::ast::phase::Parsed;
use std::collections::HashSet;
use std::ops::Range;

use crate::ast::Sig;
use crate::ast::size::Size;
use crate::ast::spanned::Spanned;
use crate::diagnostic::{Applicability, Diagnostic, Phase};
use crate::id::Tid;
use crate::typ::Kind;
use crate::typ::UTyp;

/// E0003: Use of a size variable not declared in the typevar list.
/// Uses the builder API because `also` produces a variable number of
/// secondary labels.
fn unbound_size_var(
    name: &Tid,
    first: &Range<usize>,
    also: &[Range<usize>],
    typevar_span: &Range<usize>,
    is_empty: bool,
) -> Diagnostic {
    let replacement = if is_empty {
        format!("{name}: Size")
    } else {
        format!("{name}: Size, ")
    };
    let sugg_span = typevar_span.start..typevar_span.start;

    let mut d = Diagnostic::error(
        Phase::Semantic,
        first.clone(),
        &format!("unbound size variable `{name}`"),
    )
    .code("E0003")
    .primary_label(&format!("`{name}` is not declared as a type variable"))
    .suggestion(
        &format!("add `{name}: Size` to the type variable list"),
        sugg_span,
        &replacement,
        Applicability::MachineApplicable,
    );

    for s in also {
        d = d.secondary_label(s.clone(), &format!("`{name}` also used here"));
    }

    d
}

/// Check that all size variables used in a signature's types are declared
/// in the typevar list.
pub fn check_size_binding(sig: &Sig<Parsed>) -> Vec<Diagnostic> {
    // Collect declared typevar names
    let declared: Vec<Tid> = sig.typevars.node.ids();
    let typevar_span = sig.typevars.span.clone();
    let is_empty = declared.is_empty();

    // Collect all unbound size var occurrences, preserving first-seen order.
    let mut unbound: Vec<(Tid, Range<usize>)> = Vec::new();

    // Check size vars in argument types
    for arg in &sig.args.node.0 {
        collect_size_vars_in_typ(&arg.node.typ.node, &declared, &mut unbound);
    }

    // Check size vars in return type
    if let Some(ret) = &sig.ret {
        collect_size_vars_in_typ(&ret.node, &declared, &mut unbound);
    }

    // Check size vars in typevar kinds (e.g. Range bounds)
    for tv in &sig.typevars.node.0 {
        if let Kind::Range(r) = &tv.node.kind {
            for bound in r.bounds() {
                collect_size_vars_in_size(bound, &declared, &mut unbound);
            }
        }
    }

    // Group occurrences by name (preserving first-seen order) and emit one
    // diagnostic per name with "also used here" secondary labels.
    let mut errors = Vec::new();
    let mut seen: HashSet<Tid> = HashSet::new();
    for (i, (name, first)) in unbound.iter().enumerate() {
        if !seen.insert(name.clone()) {
            continue;
        }
        let also: Vec<Range<usize>> = unbound[i + 1..]
            .iter()
            .filter(|(n, _)| n == name)
            .map(|(_, s)| s.clone())
            .collect();
        errors.push(unbound_size_var(
            name,
            first,
            &also,
            &typevar_span,
            is_empty,
        ));
    }

    errors
}

/// Collect all `Size::Var` names used in a type and check they're declared.
fn collect_size_vars_in_typ(typ: &UTyp, declared: &[Tid], unbound: &mut Vec<(Tid, Range<usize>)>) {
    match typ {
        UTyp::Poly(_, shape) => {
            for n in shape.sizes() {
                collect_size_vars_in_size(n, declared, unbound);
            }
        }
        UTyp::Vec(inner, n) => {
            collect_size_vars_in_size(n, declared, unbound);
            collect_size_vars_in_typ(&inner.node, declared, unbound);
        }
        UTyp::Base(_) | UTyp::Unit | UTyp::Bool => {}
        UTyp::Fin(r) => {
            for bound in r.bounds() {
                collect_size_vars_in_size(bound, declared, unbound);
            }
        }
        UTyp::Record(fields) => {
            for (_, t) in fields.iter() {
                collect_size_vars_in_typ(&t.node, declared, unbound);
            }
        }
    }
}

/// Collect size variables from a `Spanned<Size>` and check they're declared.
fn collect_size_vars_in_size(
    size: &Spanned<Size>,
    declared: &[Tid],
    unbound: &mut Vec<(Tid, Range<usize>)>,
) {
    match &size.node {
        Size::Var(id) => {
            if !declared.contains(id) {
                unbound.push((id.clone(), size.span.clone()));
            }
        }
        Size::Lit(_) => {}
        Size::Add(a, b) | Size::Sub(a, b) | Size::Mul(a, b) | Size::Div(a, b) | Size::Pow(a, b) => {
            collect_size_vars_in_size(a, declared, unbound);
            collect_size_vars_in_size(b, declared, unbound);
        }
    }
}
