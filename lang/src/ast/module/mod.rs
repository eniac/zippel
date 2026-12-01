//! Modules: building them from declarations, concretizing their sizes, and type-checking them.

use crate::ast::decl::{BodyTypes, CDecl, DeclError, UDecl};
use crate::ast::item::TypeAliases;
use crate::ast::phase::{Concrete, Parsed, Phase};
use crate::ast::sig::USig;
use crate::ast::spanned::Spanned;
use crate::ast::{Body, CBody, CSig, Sig};
use crate::diagnostic::Diagnostic;
use crate::id::Tid;

use std::collections::{HashMap, HashSet};

use crate::typ::{Kind, SizeSubsts};
use share::{Ctx, Set};

mod error;

pub use error::{ExpandedRange, ModuleError};

/// Declarations indexed by their signatures.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Module<P: Phase> {
    decls: Ctx<Sig<P>, Body<P>>,
}

/// A parsed source file: its declarations, with sizes still symbolic, and its type aliases as
/// written, which concretization expands.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParsedModule {
    decls: Module<Parsed>,
    aliases: TypeAliases,
}

/// The declarations concretization produces, before type checking ([`TypedModule`]).
pub type ConcreteModule = Module<Concrete>;

impl<P: Phase> Module<P> {
    /// Number of declarations in the module.
    pub fn len(&self) -> usize {
        self.decls.len()
    }
    /// Whether the module declares nothing.
    pub fn is_empty(&self) -> bool {
        self.decls.is_empty()
    }
    /// Iterate over `(signature, body)` pairs, ordered by signature.
    pub fn iter(&self) -> impl DoubleEndedIterator<Item = (&Sig<P>, &Body<P>)> {
        self.decls.iter()
    }
    /// The signature to body map.
    pub const fn decls(&self) -> &Ctx<Sig<P>, Body<P>> {
        &self.decls
    }
    /// Names of all declarations, including each overload separately.
    pub fn get_names(&self) -> impl Iterator<Item = &str> {
        self.decls.iter().map(|(sig, _)| sig.name.0.as_str())
    }
}

/// Module with concrete sizes
impl ConcreteModule {
    /// Type-check every declaration, then, if all do, run the checks that follow resolved calls
    /// (`semantic::check_instances`, e.g. E0013). Diagnostics are sorted by source position.
    ///
    /// Range-kinded type variables expand one declaration into several instances that share
    /// source spans, so an error common to several instances is reported once, naming the
    /// first failing instance.
    ///
    /// # Errors
    /// The diagnostics, if any declaration fails to type-check or a check that follows
    /// resolved calls fails.
    pub fn typecheck(self) -> Result<TypedModule, Vec<Diagnostic>> {
        let (diagnostics, types) = self.check();
        if diagnostics.is_empty() {
            Ok(TypedModule {
                module: self,
                types,
            })
        } else {
            Err(diagnostics)
        }
    }

    /// The diagnostics of every declaration that fails to type-check, and the types of every
    /// one that checks.
    fn check(&self) -> (Vec<Diagnostic>, ModuleTypes) {
        let fctx: Set<CSig> = self.iter().map(|(sig, _)| sig.clone()).collect();
        let mut instances: HashMap<&str, usize> = HashMap::new();
        for (sig, _) in self.iter() {
            *instances.entry(sig.name.node.0.as_str()).or_default() += 1;
        }
        // Instances share source spans, so an error common to several is reported once, naming
        // the instance when the declaration has several.
        let mut seen = HashSet::new();
        let mut diags = Vec::new();
        let mut report = |sig: &CSig, mut d: Diagnostic| {
            if seen.insert((d.span.clone(), d.summary.clone())) {
                if instances[sig.name.node.0.as_str()] > 1 {
                    d = d.note(&format!("in the instance `{}`", one_line(&sig.to_string())));
                }
                diags.push(d);
            }
        };
        let mut types = ModuleTypes::new();
        let mut failed = false;
        for (sig, body) in self.iter() {
            match body.typecheck(sig.clone(), &fctx) {
                Ok(body_types) => {
                    types.insert(sig.clone(), body_types);
                }
                Err(e) => {
                    failed = true;
                    report(sig, Diagnostic::from(e));
                }
            }
        }
        // Checks that follow calls need every call resolved, so they run once every
        // declaration type-checks.
        if !failed {
            let typed = self.iter().map(|(sig, body)| (sig, body, &types[sig]));
            for (sig, d) in crate::semantic::check_instances(typed) {
                report(sig, d);
            }
        }
        diags.sort_by_key(|d| d.span.start);
        (diags, types)
    }
}

/// The types of the nodes of a module's declarations, by signature.
type ModuleTypes = std::collections::BTreeMap<CSig, BodyTypes>;

/// A module whose declarations all type-check, with the types of their nodes: what lowering
/// takes.
#[derive(Debug, Clone)]
pub struct TypedModule {
    module: ConcreteModule,
    types: ModuleTypes,
}

impl TypedModule {
    /// The module.
    pub const fn module(&self) -> &ConcreteModule {
        &self.module
    }

    /// Each declaration, with the types of its nodes and the declarations its calls resolve to.
    pub fn iter(&self) -> impl Iterator<Item = (&CSig, &CBody, &BodyTypes)> {
        self.module
            .iter()
            .map(|(sig, body)| (sig, body, &self.types[sig]))
    }
}

/// The parsed module: semantic checks, size parameters and concretization.
impl ParsedModule {
    /// Type variables whose values a caller may supply to [`Self::concretize`]: the `Size`
    /// parameters. A range-kinded variable takes every value of its range instead.
    pub fn size_params(&self) -> Set<Tid> {
        self.iter()
            .flat_map(|(sig, _)| sig.typevars.0.iter())
            .filter(|tv| matches!(tv.kind, Kind::SizeVar))
            .map(|tv| tv.id.node.clone())
            .collect()
    }

    /// The range-kinded type variables, which [`Self::concretize`] expands over their
    /// whole range; a caller cannot supply their values.
    pub fn range_params(&self) -> Set<Tid> {
        self.iter()
            .flat_map(|(sig, _)| sig.typevars.0.iter())
            .filter(|tv| matches!(tv.kind, Kind::Range(_)))
            .map(|tv| tv.id.node.clone())
            .collect()
    }

    /// Parse source text into a polymorphic, untyped module with symbolic
    /// sizes, running the semantic checks that need no type information
    /// ([`crate::semantic::check_decls`]).
    ///
    /// Returns `(Some(module), diagnostics)` if parsing produced any declarations and the type
    /// aliases form no cycle, `(None, diagnostics)` otherwise. Diagnostics are sorted by
    /// (span.start, severity, phase) for deterministic output.
    ///
    /// The module keeps its type aliases as written; concretization expands them.
    pub fn parse(src: &str) -> (Option<Self>, Vec<Diagnostic>) {
        let (items, mut diags) = crate::parser::parse_items(src);
        let (decls, aliases) = crate::ast::item::split(items);

        // Skip semantic checks only if we got NO declarations
        if decls.is_empty() && !diags.is_empty() {
            return (None, diags);
        }

        diags.extend(crate::semantic::check_decls(&decls, 0..src.len()));
        let aliases = TypeAliases::new(&aliases)
            .map_err(|cycles| diags.extend(cycles))
            .ok();

        // Deterministic ordering: span.start → severity → phase
        diags.sort_by(|a, b| {
            a.span
                .start
                .cmp(&b.span.start)
                .then_with(|| a.severity.cmp(&b.severity))
                .then_with(|| a.phase.cmp(&b.phase))
        });

        (
            aliases.map(|aliases| Self::from_decls(decls, aliases)),
            diags,
        )
    }

    /// A module of `decls` and `aliases`. Runs no semantic checks; [`Self::parse`] does.
    pub fn from_decls(decls: Vec<Spanned<UDecl>>, aliases: TypeAliases) -> Self {
        ParsedModule {
            decls: Module {
                decls: decls
                    .into_iter()
                    .map(|d| (d.node.sig, d.node.body))
                    .collect(),
            },
            aliases,
        }
    }

    /// The module's type aliases.
    pub const fn aliases(&self) -> &TypeAliases {
        &self.aliases
    }

    /// Number of declarations.
    pub fn len(&self) -> usize {
        self.decls.len()
    }

    /// Whether the module declares nothing.
    pub fn is_empty(&self) -> bool {
        self.decls.is_empty()
    }

    /// Iterate over `(signature, body)` pairs, ordered by signature.
    pub fn iter(&self) -> impl DoubleEndedIterator<Item = (&USig, &Body<Parsed>)> {
        self.decls.iter()
    }

    /// Rebuild owned `UDecl` values from the stored signature/body pairs,
    /// for passes that want whole declarations rather than the split map.
    pub fn iter_decls(&self) -> impl Iterator<Item = UDecl> + '_ {
        self.decls.iter().map(|(sig, body)| UDecl {
            sig: sig.clone(),
            body: body.clone(),
        })
    }

    /// Concretize sizes in all declarations to generate a ConcreteModule
    ///
    /// Each declaration is expanded once per assignment of its range-kinded
    /// type variables, with `sizes` supplying values for the remaining
    /// `Size` variables.
    ///
    /// # Errors
    /// [`ModuleError::SizeForRange`] if `sizes` gives a range-kinded variable a value,
    /// [`ModuleError::DeclarationError`] if a declaration's ranges or sizes do not evaluate,
    /// [`ModuleError::OverlapDeclaration`] if two instances share a signature, and
    /// [`ModuleError::InterchangeableDeclarations`] if two declarations of the same name accept
    /// exactly the same arguments.
    pub fn concretize(&self, sizes: &Ctx<Tid, usize>) -> Result<ConcreteModule, ModuleError> {
        self.check_supplied_sizes(sizes)?;
        let instances = self
            .instances(sizes, false)
            .map(|instance| instance.map(|(_, decl)| decl))
            .collect::<Result<Vec<_>, _>>()?;
        ConcreteModule::from_instances(instances)
    }

    /// Checks that `sizes` gives no value to a range-kinded type variable: only `Size`
    /// variables take values from `sizes`, so such a value would otherwise be ignored.
    ///
    /// # Errors
    /// [`ModuleError::SizeForRange`] naming the variable.
    pub(crate) fn check_supplied_sizes(&self, sizes: &Ctx<Tid, usize>) -> Result<(), ModuleError> {
        let params = self.size_params();
        for (name, _) in sizes.iter().filter(|(name, _)| !params.contains(name)) {
            if let Some((var, Kind::Range(range))) = self
                .iter()
                .flat_map(|(sig, _)| sig.typevars.0.iter())
                .map(|tv| (&tv.id, &tv.kind))
                .find(|(id, kind)| id.node == *name && matches!(kind, Kind::Range(_)))
            {
                return Err(ModuleError::SizeForRange {
                    var: var.clone(),
                    range: range.to_string(),
                });
            }
        }
        Ok(())
    }

    /// The concrete instances of every declaration, in [`Self::iter`] order, each with the
    /// position of its declaration in that order. A declaration has one instance per
    /// assignment of its range-kinded type variables (only nonempty dependent ranges when
    /// `require_nonempty`), with `sizes` supplying the `Size` variables; range bindings shadow
    /// supplied values. Instances are produced lazily, so a caller can stop early.
    ///
    /// An error is [`ModuleError::DeclarationError`]: with [`DeclError::SubstError`] when the
    /// declaration's ranges do not evaluate, otherwise when an instance does not concretize.
    pub(crate) fn instances<'a>(
        &'a self,
        sizes: &'a Ctx<Tid, usize>,
        require_nonempty: bool,
    ) -> impl Iterator<Item = Result<(usize, CDecl), ModuleError>> + 'a {
        self.iter_decls()
            .enumerate()
            .flat_map(move |(source, decl)| {
                SizeSubsts::iter_typevars(&decl.sig.typevars.node, sizes, require_nonempty).map(
                    move |substs| {
                        let located = |error| {
                            ModuleError::DeclarationError(decl.sig.name.span.clone(), error)
                        };
                        let mut substs =
                            substs.map_err(|error| located(DeclError::SubstError(error)))?;
                        for (name, value) in sizes.iter() {
                            if !substs.contains(name) {
                                substs.0.insert(name, value);
                            }
                        }
                        let concrete = decl.concretize(&substs, &self.aliases).map_err(located)?;
                        Ok((source, concrete))
                    },
                )
            })
    }
}

impl ConcreteModule {
    /// The module of `instances`.
    ///
    /// # Errors
    /// [`ModuleError::OverlapDeclaration`] if two instances have the same signature, and
    /// [`ModuleError::InterchangeableDeclarations`] if two declarations of the same name accept
    /// exactly the same arguments.
    pub(crate) fn from_instances(
        instances: impl IntoIterator<Item = CDecl>,
    ) -> Result<Self, ModuleError> {
        let mut decls = Ctx::new();
        for instance in instances {
            decls.insert_with(instance.sig, instance.body, &|sig, _, _| {
                Err(ModuleError::OverlapDeclaration(sig.clone()))
            })?;
        }
        let sigs: Vec<&CSig> = decls.iter().map(|(sig, _)| sig).collect();
        for (i, a) in sigs.iter().enumerate() {
            if let Some(b) = sigs[i + 1..].iter().find(|b| a.interchangeable_with(b)) {
                let (first, second) = if a.name.span.start <= b.name.span.start {
                    (a, b)
                } else {
                    (b, a)
                };
                return Err(ModuleError::InterchangeableDeclarations(
                    (*first).clone(),
                    (**second).clone(),
                ));
            }
        }
        Ok(Module { decls })
    }
}

impl<P: Phase> IntoIterator for Module<P> {
    type Item = (Sig<P>, Body<P>);
    type IntoIter = std::collections::btree_map::IntoIter<Sig<P>, Body<P>>;
    fn into_iter(self) -> Self::IntoIter {
        self.decls.into_iter()
    }
}

fn one_line(s: &str) -> String {
    s.split_whitespace().collect::<Vec<_>>().join(" ")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn from_decl_subst1() {
        let ex = concat!(
            "fn sum<N: 1..4, F: Field>(instance a: [F; N]) -> F {\n",
            "    sum(a[0..2^(N-1)]) + sum(a[2^(N-1)..2^N])\n",
            "}\n",
            "fn sum<F: Field>(instance a: [F; 0]) -> F {\n",
            "   a[0]\n",
            "}"
        );
        let umod = ParsedModule::parse(ex).0.unwrap();
        assert_eq!(umod.len(), 2);
        let cmod = umod.concretize(&Ctx::new()).unwrap();
        assert_eq!(cmod.len(), 4);
    }

    #[test]
    fn from_decl_duplicate() {
        let ex = concat!(
            "fn sum<N: 1..2, F: Field>(instance a: [F; N]) -> F {\n",
            "    sum(a[0..2^(N-1)]) + sum(a[2^(N-1)..2^N])\n",
            "}\n",
            "fn sum<F: Field>(instance a: [F; 1]) -> F {\n",
            "   a[0]\n",
            "}"
        );
        assert!(
            ParsedModule::parse(ex)
                .0
                .unwrap()
                .concretize(&Ctx::new())
                .is_err()
        );
    }

    #[test]
    fn from_decl_underflow() {
        let ex = concat!(
            "fn sum<N: 0..3, F: Field>(instance a: [F; N]) -> F {\n",
            "    sum(a[0..2^(N-1)]) + sum(a[2^(N-1)..2^N])\n",
            "}"
        );
        assert!(
            ParsedModule::parse(ex)
                .0
                .unwrap()
                .concretize(&Ctx::new())
                .is_err()
        );
    }

    #[test]
    fn from_decl_subst2() {
        let ex = concat!(
            "fn sum<N: 1..4, F: Field>(instance a: [F; N]) -> F {\n",
            "    sum(a[0..2^(N-1)]) + sum(a[2^(N-1)..2^N])\n",
            "}\n",
            "fn sum<F: Field>(instance a: [F; 0]) -> F {\n",
            "   a[0]\n",
            "}\n",
            "fn prod_sum<N: 0..4, M: 0..3, F: Field>(instance a: [F; N], instance b: [F; M]) -> F {\n",
            "   sum(a) * sum(b)\n",
            "}\n"
        );
        let umod = ParsedModule::parse(ex).0.unwrap();
        assert_eq!(umod.len(), 3);
        let cmod = umod.concretize(&Ctx::new()).unwrap();
        assert_eq!(cmod.len(), 16);
    }

    /// The concretized signature of the only declaration in `src`, at `sizes`.
    fn concrete_sig(src: &str, sizes: &Ctx<Tid, usize>) -> CSig {
        let umod = ParsedModule::parse(src).0.unwrap();
        let cmod = umod.concretize(sizes).unwrap();
        assert_eq!(cmod.len(), 1);
        cmod.iter().next().unwrap().0.clone()
    }

    #[test]
    fn type_alias_is_kept_when_parsed_and_expanded_when_concretized() {
        let ex = concat!(
            "type Point = { x: F, y: F };\n",
            "fn origin<F: Field>(instance zero: F) -> Point {\n",
            "    {| x: zero, y: zero |}\n",
            "}\n"
        );
        let umod = ParsedModule::parse(ex).0.unwrap();
        let (sig, _) = umod.iter().next().unwrap();
        assert_eq!(
            sig.ret.as_ref().map(|r| &r.node),
            Some(&crate::typ::UTyp::Base(Tid::from("Point")))
        );
        let ret = concrete_sig(ex, &Ctx::new()).ret.map(|r| r.node);
        assert_eq!(ret.map(|t| t.to_string()), Some("{x: F, y: F}".to_string()));
    }

    #[test]
    fn type_alias_takes_sizes_from_the_declaration_using_it() {
        let ex = concat!(
            "type Row = [F; N];\n",
            "type Table = [Row; 2];\n",
            "fn first<F: Field, N: Size>(instance t: Table) -> F {\n",
            "    let row = t[0];\n",
            "    row[0]\n",
            "}\n"
        );
        let sig = concrete_sig(ex, &Ctx::singleton(Tid::from("N"), 3));
        assert_eq!(sig.args.0[0].typ.node.to_string(), "[[F; 3]; 2]");
        let umod = ParsedModule::parse(ex).0.unwrap();
        let mut sizes = Vec::new();
        let (usig, _) = umod.iter().next().unwrap();
        usig.for_each_size(umod.aliases(), &mut |size| sizes.push(size.to_string()));
        assert_eq!(sizes, ["N", "2"]);
    }

    #[test]
    fn type_alias_cycle_builds_no_module() {
        let (module, diags) = ParsedModule::parse(concat!(
            "type A = B;\n",
            "type B = A;\n",
            "fn f<F: Field>(instance a: A) -> F { a }\n"
        ));
        assert!(module.is_none());
        assert!(diags.iter().any(|d| d.code.as_deref() == Some("E0011")));
    }

    #[test]
    fn typed_let_binding() {
        let ex = concat!(
            "fn f<F: Field>(instance a: F, instance b: F) -> F {\n",
            "    let c: F = a + b;\n",
            "    c\n",
            "}\n"
        );
        let umod = ParsedModule::parse(ex).0.unwrap();
        assert_eq!(umod.len(), 1);
        let cmod = umod.concretize(&Ctx::new()).unwrap();
        assert_eq!(cmod.len(), 1);
    }

    #[test]
    fn test_concretize_size_var() {
        let ex = "fn foo<S: Size, F: Field>(instance a: [F; S]) -> F { a[0] }";
        let umod = ParsedModule::parse(ex).0.unwrap();
        assert_eq!(umod.len(), 1);

        let mut sizes = Ctx::new();
        sizes.insert(&Tid::from("S"), &5);

        let cmod = umod.concretize(&sizes).unwrap();
        assert_eq!(cmod.len(), 1);

        let (sig, _) = cmod.iter().next().unwrap();
        let arg_typ = &sig.args.0[0].typ;
        assert_eq!(
            arg_typ.clone(),
            crate::testing::dummy(crate::typ::CTyp::vec(
                &crate::typ::CTyp::base(&Tid::from("F")),
                5
            ))
        );
    }

    #[test]
    fn test_module_overlap_error_message() {
        let ex = concat!(
            "fn sum<N: 1..2, F: Field>(instance a: [F; N]) -> F {\n",
            "    a[0]\n",
            "}\n",
            "fn sum<F: Field>(instance a: [F; 1]) -> F {\n",
            "    a[0]\n",
            "}\n"
        );
        let umod = ParsedModule::parse(ex).0.unwrap();
        let res = umod.concretize(&Ctx::new());
        assert!(res.is_err());
        let err_msg = res.unwrap_err().to_string();
        assert!(err_msg.contains("Overlapping declarations"));
        assert!(err_msg.contains("sum"));
    }

    /// Issue #173: overload resolution fails when a Size type variable is
    /// passed to a function overloaded on a Range type variable.
    /// `eq_weights` has two overloads: `[F; 1]` and `[F; N]` where `N: 2..20`.
    /// The protocol passes `placeholder_tau: [F; M]` where `M: Size`.
    /// After concretization (M pinned to e.g. 4), the call should resolve
    /// to the recursive overload with N=4.
    #[test]
    fn test_issue_173_overload_resolution_with_size_var() {
        let ex = concat!(
            "fn eq_weights<F: Field>(instance x: [F; 1]) -> [F; 2] {\n",
            "    [(1 - x[0]), x[0]]\n",
            "}\n",
            "fn eq_weights<F: Field, N: 2..20>(instance x: [F; N]) -> [F; 2^N] {\n",
            "    let x_lo = x[0..(N-1)];\n",
            "    let a    = x[N-1];\n",
            "    let prev = eq_weights(x_lo);\n",
            "    (prev * (1 - a)) ++ (prev * a)\n",
            "}\n",
            "proto spartan<F: Field, M: Size>(\n",
            "    instance placeholder_tau: [F; M]\n",
            ") where placeholder_tau[0] == placeholder_tau[0] {\n",
            "    let tau = eq_weights(placeholder_tau);\n",
            "    verify(placeholder_tau[0] == placeholder_tau[0])\n",
            "}\n"
        );
        let umod = ParsedModule::parse(ex).0.unwrap();

        // Without size pinning, M stays abstract — concretize cannot resolve
        // the overload since it doesn't know if M=1 (base case) or M∈2..20.
        let no_size = umod.concretize(&Ctx::new());
        assert!(no_size.is_err(), "expected error without size pinning");

        // Pin M=4 (a power of 2, within N's range 2..20)
        let mut sizes = Ctx::new();
        sizes.insert(&Tid::from("M"), &4);

        let result = umod.concretize(&sizes);
        match result {
            Ok(cmod) => {
                // Should produce concrete declarations for the protocol and
                // all recursive eq_weights instantiations (N=4, N=3, N=2, N=1)
                assert!(
                    cmod.len() >= 3,
                    "expected at least 3 decls, got {}",
                    cmod.len()
                );
            }
            Err(e) => {
                panic!("concretize failed (issue #173 not fixed): {}", e);
            }
        }
    }
}
