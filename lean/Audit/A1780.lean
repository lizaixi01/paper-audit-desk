import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.SetTheory.Cardinal.Finite

set_option autoImplicit false

namespace Audit.A1780

open scoped BigOperators

def matchAfterDeletion {n : Nat} (G : SimpleGraph (Fin n)) (v : Fin n) :=
  {M : G.Subgraph // M.IsMatching ∧ M.verts = ({v} : Set (Fin n))ᶜ}

def maximumMatchings {n : Nat} (G : SimpleGraph (Fin n)) :=
  {M : G.Subgraph // M.IsMatching ∧
    ∀ N : G.Subgraph, N.IsMatching → N.verts.ncard ≤ M.verts.ncard}

def claim_1 : Prop :=
  ∀ (n : Nat) (G : SimpleGraph (Fin n)), 0 < n →
    (∀ v : Fin n, Nonempty (matchAfterDeletion G v)) →
    Nat.card (maximumMatchings G) = ∑ v : Fin n, Nat.card (matchAfterDeletion G v)

end Audit.A1780
