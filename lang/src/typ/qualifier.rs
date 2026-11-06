use std::cmp::Ordering;
use std::fmt;

/// Visibility qualifier attached to every protocol variable and DAG node.
///
/// The five qualifiers form a total order `Witness <= Local <= PKey <= VKey <= Instance`,
/// from "known only to the prover" up to "known to everyone". Qualifier
/// propagation in `graph` joins the qualifiers of an operation's children, and the
/// result decides whether a node is projected into the prover subgraph, the
/// verifier subgraph, or both.
#[derive(Debug, Copy, Clone, PartialEq, Eq, Hash)]
pub enum Qualifier {
    /// Secret prover input (surface keyword `witness`); never revealed to the verifier.
    Witness,
    /// The default for an unannotated argument or a compiler-introduced intermediate:
    /// a value local to the party that computes it, not part of the transcript.
    Local,
    /// A prover-only parameter (surface keyword `pkey`), such as a proving key: public
    /// data the verifier never reads and the transcript never absorbs.
    PKey,
    /// A public parameter the verifier reads (surface keyword `vkey`), such as a
    /// verifying key or a commitment key. Known to both parties like `instance`, but
    /// not part of the statement.
    VKey,
    /// Public statement data (surface keyword `instance`) known to prover and verifier alike.
    Instance,
}

impl Qualifier {
    /// Returns `true` for [`Qualifier::Witness`].
    pub fn is_witness(&self) -> bool {
        matches!(self, Qualifier::Witness)
    }
    /// Returns `true` for [`Qualifier::Local`].
    pub fn is_local(&self) -> bool {
        matches!(self, Qualifier::Local)
    }
    /// Returns `true` for [`Qualifier::PKey`].
    pub fn is_pkey(&self) -> bool {
        matches!(self, Qualifier::PKey)
    }
    /// Returns `true` for [`Qualifier::Instance`].
    pub fn is_instance(&self) -> bool {
        matches!(self, Qualifier::Instance)
    }
    /// Returns `true` for [`Qualifier::VKey`].
    pub fn is_vkey(&self) -> bool {
        matches!(self, Qualifier::VKey)
    }
    /// Returns `true` for data known to both parties: [`Qualifier::VKey`] or
    /// [`Qualifier::Instance`]. The verifier may read and compute from exactly these.
    pub fn is_public(&self) -> bool {
        matches!(self, Qualifier::VKey | Qualifier::Instance)
    }
    /// Joins two qualifiers in the secrecy lattice, yielding the least (most secret)
    /// of the two.
    ///
    /// This is the propagation rule: a value derived from a `witness` is itself a
    /// witness, and only a value derived exclusively from `instance` data stays
    /// `Instance`. A value derived from public data that includes a `vkey` is `VKey`.
    pub fn join(&self, other: &Self) -> Self {
        match (self, other) {
            // Witness ≤ Local ≤ PKey ≤ VKey ≤ Instance (join = min in the lattice)
            (Qualifier::Witness, _) | (_, Qualifier::Witness) => Qualifier::Witness,
            (Qualifier::Local, _) | (_, Qualifier::Local) => Qualifier::Local,
            (Qualifier::PKey, _) | (_, Qualifier::PKey) => Qualifier::PKey,
            (Qualifier::VKey, _) | (_, Qualifier::VKey) => Qualifier::VKey,
            (Qualifier::Instance, Qualifier::Instance) => Qualifier::Instance,
        }
    }
}

/// Witness <= Local <= PKey <= VKey <= Instance
impl PartialOrd for Qualifier {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Qualifier {
    fn cmp(&self, other: &Self) -> Ordering {
        let rank = |q: &Qualifier| -> u8 {
            match q {
                Qualifier::Witness => 0,
                Qualifier::Local => 1,
                Qualifier::PKey => 2,
                Qualifier::VKey => 3,
                Qualifier::Instance => 4,
            }
        };
        rank(self).cmp(&rank(other))
    }
}

impl fmt::Display for Qualifier {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Qualifier::Witness => "witness",
            Qualifier::Local => "local",
            Qualifier::PKey => "pkey",
            Qualifier::VKey => "vkey",
            Qualifier::Instance => "instance",
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn qualifier_join_lattice_consistency() {
        use Qualifier::*;
        let all = [Witness, Local, PKey, VKey, Instance];
        for &a in &all {
            for &b in &all {
                let j = a.join(&b);
                // join(a,b) == min(a,b) in the ordering
                assert_eq!(
                    j,
                    a.min(b),
                    "join({:?}, {:?}) = {:?}, expected {:?}",
                    a,
                    b,
                    j,
                    a.min(b)
                );
                // Commutativity
                assert_eq!(
                    a.join(&b),
                    b.join(&a),
                    "join is not commutative for {:?}, {:?}",
                    a,
                    b
                );
            }
        }
    }
}
