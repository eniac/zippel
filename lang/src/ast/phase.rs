//! The two phases a declaration passes through: [`Parsed`] (what the parser produces, with
//! symbolic sizes) and [`Concrete`] (what concretization produces, with every size a number).
//! Each phase names how it represents the parts that differ between them, so a container such
//! as [`Expr`], [`Sig`] or [`Arg`] holds
//! the representation of its own phase, and concretization is the one conversion between them.

use std::fmt;

use num::BigUint;

use crate::ast::range::{CRange, Range};
use crate::ast::size::Size;
use crate::ast::spanned::Spanned;
use crate::typ::{CKind, CTyp, Kind, Qualifier, UTyp};

/// A phase of a declaration, implemented by the markers [`Parsed`] and [`Concrete`].
pub trait Phase: Clone + Eq + Ord + fmt::Debug {
    /// How an integer literal in an expression is represented.
    type Literal: Clone + Eq + Ord + fmt::Debug + fmt::Display;
    /// How the order of a `roots_of_unity` exclusion is represented.
    type Size: Clone + Eq + Ord + fmt::Debug + fmt::Display;
    /// How a type is represented.
    type Typ: Clone + Eq + Ord + fmt::Debug + fmt::Display;
    /// How an integer range (`Fin` bounds, comprehension ranges, `eval` selectors) is
    /// represented.
    type Range: Clone + Eq + Ord + fmt::Debug + fmt::Display;
    /// How a type variable's kind is represented.
    type Kind: Clone + Eq + Ord + fmt::Debug + fmt::Display;
    /// How an argument's qualifier is represented.
    type Qualifier: Clone + Eq + Ord + fmt::Debug;

    /// The small compiler-synthesized literal `value`.
    fn lit(value: usize) -> Self::Literal;
}

/// The phase the parser produces: sizes are symbolic, and every part carries where it was
/// written.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Parsed {}

/// The phase concretization produces: sizes are numbers, types carry no source positions.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Concrete {}

impl Phase for Parsed {
    type Literal = Size;
    type Size = Spanned<Size>;
    type Typ = UTyp;
    type Range = Range<Size>;
    type Kind = Kind<Size>;
    /// The qualifier keyword as written; an argument may have none.
    type Qualifier = Option<Spanned<Qualifier>>;

    fn lit(value: usize) -> Size {
        Size::Lit(value.into())
    }
}

impl Phase for Concrete {
    type Literal = BigUint;
    type Size = usize;
    type Typ = CTyp;
    type Range = CRange;
    type Kind = CKind;
    /// Every argument has a qualifier: an unwritten one is [`Qualifier::Local`].
    type Qualifier = Qualifier;

    fn lit(value: usize) -> BigUint {
        value.into()
    }
}
