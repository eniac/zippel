use crate::ast::phase::{Concrete, Parsed, Phase};
use std::fmt;

use crate::ast::item::TypeAliases;
use crate::ast::range::RangeError;
use crate::ast::size::EvalError;
use crate::ast::spanned::Spanned;
use crate::id::{Tid, TidSubst, Vid};
use crate::typ::{CTyp, Qualifier};
use share::Ctx;

/// An argument of a declaration: `[qualifier ]id: typ`, e.g. `witness x: F`.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Arg<P: Phase> {
    /// Who knows the argument (`witness`, `pkey`, `vkey`, `instance`, or local when unwritten), in
    /// the representation of phase `P`.
    pub qualifier: P::Qualifier,
    /// The bound value variable.
    pub id: Spanned<Vid>,
    /// Declared type of the argument, in the representation of phase `P`.
    pub typ: Spanned<P::Typ>,
}

/// The argument list of a signature, in declaration order.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Args<P: Phase>(pub Vec<Spanned<Arg<P>>>);

/// An argument as written.
pub type UArg = Arg<Parsed>;
/// Argument list of a freshly parsed declaration, as written.
pub type UArgs = Args<Parsed>;

/// An argument after concretization.
pub type CArg = Arg<Concrete>;
/// Argument list after concretization.
pub type CArgs = Args<Concrete>;

impl<P: Phase> Args<P> {
    /// Iterates over the arguments in declaration order.
    pub fn iter(&self) -> std::slice::Iter<'_, Spanned<Arg<P>>> {
        self.0.iter()
    }
    /// Number of arguments.
    pub fn len(&self) -> usize {
        self.0.len()
    }
    /// Whether the signature takes no arguments.
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
    /// Collects the arguments into the variable context used by type
    /// inference, mapping each identifier to its declared type.
    pub fn to_ctx(&self) -> Ctx<Vid, P::Typ> {
        self.0
            .iter()
            .map(|arg| (arg.node.id.node.clone(), arg.node.typ.node.clone()))
            .collect()
    }
}

impl<P: Phase> IntoIterator for Args<P> {
    type Item = Spanned<Arg<P>>;
    type IntoIter = std::vec::IntoIter<Spanned<Arg<P>>>;
    fn into_iter(self) -> Self::IntoIter {
        self.0.into_iter()
    }
}

impl<P: Phase> FromIterator<Spanned<Arg<P>>> for Args<P> {
    fn from_iter<I: IntoIterator<Item = Spanned<Arg<P>>>>(iter: I) -> Self {
        Args(iter.into_iter().collect())
    }
}

impl<const L: usize, P: Phase> From<[Spanned<Arg<P>>; L]> for Args<P> {
    fn from(args: [Spanned<Arg<P>>; L]) -> Self {
        Args(args.into_iter().collect())
    }
}

impl UArg {
    /// This argument with its type concretized at `sizes`; an unwritten qualifier becomes
    /// [`Qualifier::Local`].
    ///
    /// # Errors
    /// A size in the type does not evaluate under `sizes`.
    pub fn concretize(
        &self,
        sizes: &Ctx<Tid, usize>,
        aliases: &TypeAliases,
    ) -> Result<CArg, EvalError> {
        Ok(Arg {
            qualifier: self.qualifier.as_ref().map_or(Qualifier::Local, |q| q.node),
            id: self.id.clone(),
            typ: Spanned::new(
                self.typ.node.concretize(sizes, aliases)?,
                self.typ.span.clone(),
            ),
        })
    }
}

impl UArgs {
    /// Every argument concretized at `sizes`.
    ///
    /// # Errors
    /// As [`UArg::concretize`].
    pub fn concretize(
        &self,
        sizes: &Ctx<Tid, usize>,
        aliases: &TypeAliases,
    ) -> Result<CArgs, EvalError> {
        self.0
            .iter()
            .map(|a| {
                Ok(Spanned::new(
                    a.node.concretize(sizes, aliases)?,
                    a.span.clone(),
                ))
            })
            .collect()
    }
}

impl CArgs {
    /// Checks every range in the argument types.
    ///
    /// # Errors
    /// The first malformed range.
    pub fn check_ranges(&self) -> Result<(), RangeError> {
        self.0
            .iter()
            .try_for_each(|a| CTyp::check_ranges(&a.node.typ.node))
    }
}

impl TidSubst for CArgs {
    fn map_tids(&mut self, f: &dyn Fn(&Tid) -> Option<Tid>) {
        self.0
            .iter_mut()
            .for_each(|arg| arg.node.typ.node.map_tids(f));
    }
}

/// `[qualifier ]id: typ`, as written.
impl fmt::Display for UArg {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if let Some(qualifier) = &self.qualifier {
            write!(f, "{qualifier} ")?;
        }
        write!(f, "{}: {}", self.id, self.typ)
    }
}

/// `[qualifier ]id: typ` in source syntax, which has no keyword for a local argument.
impl fmt::Display for CArg {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if !self.qualifier.is_local() {
            write!(f, "{} ", self.qualifier)?;
        }
        write!(f, "{}: {}", self.id, self.typ)
    }
}

impl<P: Phase> fmt::Display for Args<P>
where
    Arg<P>: fmt::Display,
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        crate::display::sep(f, &self.0, ", ")
    }
}

#[cfg(test)]
mod tests {
    use super::{CArg, UArg};
    use crate::ast::item::TypeAliases;
    use crate::ast::range::{CRange, Range};
    use crate::ast::size::Size;
    use crate::ast::{Parsed, Phase};
    use crate::id::Tid;
    use crate::testing::{concrete_instance_arg, dummy, instance_arg};
    use crate::typ::{CTyp, UTyp};
    use share::Ctx;

    #[test]
    fn arg_concretize() {
        let n = || Box::new(dummy(Size::Var(Tid::from("N"))));
        let two = || Box::new(dummy(Parsed::lit(2)));
        let arg: UArg = instance_arg(
            "a",
            UTyp::Fin(Range {
                start: Some(dummy(Size::Div(n(), two()))),
                step: None,
                end: Some(dummy(Size::Mul(n(), two()))),
            }),
        );
        let result = arg
            .concretize(&Ctx::singleton("N".into(), 2), &TypeAliases::default())
            .unwrap();
        let expected: CArg = concrete_instance_arg(
            "a",
            CTyp::Fin(CRange {
                start: 1,
                step: None,
                end: Some(4),
            }),
        );
        assert_eq!(result, expected);
    }
}
