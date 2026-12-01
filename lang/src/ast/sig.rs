use crate::ast::Size;
use crate::ast::arg::{Arg, Args};
use crate::ast::item::TypeAliases;
use crate::ast::phase::{Concrete, Parsed, Phase};
use crate::ast::range::RangeError;
use crate::ast::size::EvalError;
use crate::ast::spanned::Spanned;
use crate::id::{Tid, TidSubst, Vid};
use crate::typ::unify::UnifyError;
use crate::typ::{CKind, CTyp, TypeVars};
use share::Ctx;
use std::fmt;
use thiserror::Error;

/// Why a call does not fit a signature. Type parameters are named as declared.
#[derive(PartialEq, Error, Debug)]
#[allow(clippy::large_enum_variant)]
pub enum SigError {
    /// Carries `(expected, got)`.
    #[error("it takes {0} argument{}, but got {1}", if *.0 == 1 { "" } else { "s" })]
    ArityMismatch(usize, usize),
    /// Argument `index` (from 0) does not fit its parameter type.
    #[error("argument {} has type {found}, which does not fit {expected}", index + 1)]
    Mismatch {
        index: usize,
        expected: CTyp,
        found: CTyp,
        cause: UnifyError,
    },
    /// A type parameter has no solution.
    #[error("type parameter `{param}` ({kind}) {reason}")]
    Uninferable {
        param: Tid,
        kind: CKind,
        reason: Uninferable,
    },
    /// A type parameter's solution violates its kind under the other solutions.
    #[error("type parameter `{param}` ({kind}) cannot be `{bound_to}`")]
    KindUnsatisfied {
        param: Tid,
        kind: CKind,
        bound_to: Tid,
    },
}

/// Why a type parameter has no solution, as a predicate on the parameter.
#[derive(PartialEq, Error, Debug, Clone)]
pub enum Uninferable {
    /// No argument type mentions it and its kind does not determine it.
    #[error("appears in no argument type")]
    Undetermined,
    /// Its kind refers to this parameter, which is itself unsolved.
    #[error("depends on `{0}`, which appears in no argument type")]
    DependsOn(Tid),
    /// No caller type has the kind it requires (in caller names).
    #[error("must be a type of kind {0}, but none is in scope")]
    NoMatch(CKind),
    /// Several caller types have the kind it requires.
    #[error("could be {}", one_of(.0))]
    Ambiguous(Vec<Tid>),
}

/// "`A`, `B` or `C`".
fn one_of(ts: &[Tid]) -> String {
    let names: Vec<String> = ts.iter().map(|t| format!("`{t}`")).collect();
    match names.split_last() {
        Some((last, rest)) if !rest.is_empty() => format!("{} or {last}", rest.join(", ")),
        _ => names.concat(),
    }
}

/// Function and protocol argument signatures, in the representation of phase `N`.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Sig<P: Phase> {
    /// Declared name of the function or protocol; also the overload key.
    pub name: Spanned<Vid>,
    /// Type variables bound by the declaration, with their kinds — size
    /// variables, range-kinded variables, field/group tags.
    pub typevars: Spanned<TypeVars<P>>,
    /// Formal parameters, in declaration order.
    pub args: Spanned<Args<P>>,
    /// Declared return type; `None` when the declaration leaves it implicit.
    pub ret: Option<Spanned<P::Typ>>,
}

/// A signature as written.
pub type USig = Sig<Parsed>;

/// A signature after concretization.
pub type CSig = Sig<Concrete>;

impl USig {
    /// This signature with every size evaluated at `sizes`.
    ///
    /// # Errors
    /// A size does not evaluate under `sizes`.
    pub fn concretize(
        &self,
        sizes: &Ctx<Tid, usize>,
        aliases: &TypeAliases,
    ) -> Result<CSig, EvalError> {
        Ok(Sig {
            name: self.name.clone(),
            typevars: Spanned::new(
                self.typevars.node.concretize(sizes)?,
                self.typevars.span.clone(),
            ),
            args: Spanned::new(
                self.args.node.concretize(sizes, aliases)?,
                self.args.span.clone(),
            ),
            ret: self
                .ret
                .as_ref()
                .map(|r| {
                    Ok(Spanned::new(
                        r.node.concretize(sizes, aliases)?,
                        r.span.clone(),
                    ))
                })
                .transpose()?,
        })
    }
}

impl USig {
    /// Calls `f` on every size in this signature's kinds and types, including those of the
    /// aliases in `aliases` they name.
    pub fn for_each_size(&self, aliases: &TypeAliases, f: &mut dyn FnMut(&Size)) {
        for tv in self.typevars.node.iter() {
            tv.kind.for_each_size(f);
        }
        for arg in self.args.node.iter() {
            arg.node.typ.node.for_each_size(aliases, f);
        }
        if let Some(ret) = &self.ret {
            ret.node.for_each_size(aliases, f);
        }
    }
}

impl CSig {
    /// Checks every range in the kinds and types.
    ///
    /// # Errors
    /// The first malformed range.
    pub fn check_ranges(&self) -> Result<(), RangeError> {
        self.typevars.node.check_ranges()?;
        self.args.node.check_ranges()?;
        self.ret.as_ref().map_or(Ok(()), |r| r.node.check_ranges())
    }
}

impl TidSubst for CSig {
    fn map_tids(&mut self, f: &dyn Fn(&Tid) -> Option<Tid>) {
        self.typevars.node.map_tids(f);
        self.args.node.map_tids(f);
        if let Some(ret) = &mut self.ret {
            ret.node.map_tids(f);
        }
    }
}

/// `name<typevars>(args)[ -> ret]`
impl<P: Phase> fmt::Display for Sig<P>
where
    Arg<P>: fmt::Display,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}<{}>({})", self.name, self.typevars, self.args)?;
        if let Some(ret) = &self.ret {
            write!(f, " -> {ret}")?;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    use crate::parser::parse_decls;

    fn make_csig(decl_str: &str) -> CSig {
        let (mut decls, errors) = parse_decls(decl_str);
        assert!(errors.is_empty(), "parse errors: {:?}", errors);
        let udecl = decls.pop().map(|s| s.node).unwrap();
        let cdecl = udecl
            .concretize(
                &crate::typ::subst::SizeSubsts::new(),
                &crate::ast::item::TypeAliases::default(),
            )
            .unwrap();
        cdecl.sig
    }

    #[test]
    fn test_sig_display() {
        let sig = make_csig("fn foo<T: Field>(instance x: T) -> T { x }");
        let display_str = sig.to_string();
        assert!(display_str.contains("foo"));
        assert!(display_str.contains("<T: Field>"));
    }
}
