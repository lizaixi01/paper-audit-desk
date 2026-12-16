import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Set.Card

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4784s10

/-- Colour unordered pairs, ignoring nonedges. A copy of P_n has n distinct
vertices, and only its consecutive edges have to have the chosen colour. -/
def arrowsPath (n : ℕ) {m : ℕ} (G : SimpleGraph (Fin m)) : Prop :=
  ∀ col : Sym2 (Fin m) → Bool, ∃ v : Fin n ↪ Fin m, ∃ b : Bool,
    ∀ i j : Fin n, i.val + 1 = j.val →
      G.Adj (v i) (v j) ∧ col s(v i, v j) = b

/-- The minimum among the edge counts of all finite graphs arrowing P_n. -/
def isSizeRamsey (n r : ℕ) : Prop :=
  (∃ m : ℕ, ∃ G : SimpleGraph (Fin m), arrowsPath n G ∧ G.edgeSet.ncard = r) ∧
  ∀ m : ℕ, ∀ G : SimpleGraph (Fin m), arrowsPath n G → r ≤ G.edgeSet.ncard

/-- A natural-number multiplier suffices for upper bounds and for the
reciprocal of a positive lower-bound constant. The last clause records the
vertex bound for the family of graphs, without an algorithmic cost claim. -/
def claim_1 : Prop :=
  ∃ r : ℕ → ℕ, (∀ n : ℕ, isSizeRamsey n (r n)) ∧
    (∃ k N : ℕ, 0 < k ∧ ∀ n : ℕ, N ≤ n → n ≤ k * r n) ∧
    (∃ k N : ℕ, 0 < k ∧ ∀ n : ℕ, N ≤ n → r n ≤ k * n ^ 2) ∧
    (∃ N : ℕ, ∀ n : ℕ, N ≤ n → r n < 900 * n) ∧
    (∃ N : ℕ, ∀ n : ℕ, N ≤ n → r n < 720 * n) ∧
    (∃ k N : ℕ, 0 < k ∧ ∀ n : ℕ, N ≤ n → r n ≤ k * n) ∧
    (∃ k N : ℕ, 0 < k ∧ ∀ n : ℕ, N ≤ n →
      ∃ m : ℕ, m ≤ k * n ∧ ∃ G : SimpleGraph (Fin m), arrowsPath n G)

end Audit.A4784s10
