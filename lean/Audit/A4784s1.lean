import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Set.Card

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4784s1

/-- Colour unordered pairs, ignoring nonedges. A copy of P_n has n distinct
vertices, and only its consecutive edges have to have the chosen colour. -/
def arrowsPath (n : ℕ) {m : ℕ} (G : SimpleGraph (Fin m)) : Prop :=
  ∀ col : Sym2 (Fin m) → Bool, ∃ v : Fin n ↪ Fin m, ∃ b : Bool,
    ∀ i j : Fin n, i.val + 1 = j.val →
      G.Adj (v i) (v j) ∧ col s(v i, v j) = b

/-- Theorem 1.1, in witness form for the strict upper bound on the minimum. -/
def claim_1 : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ m : ℕ, ∃ G : SimpleGraph (Fin m), arrowsPath n G ∧ G.edgeSet.ncard < 137 * n

end Audit.A4784s1
