import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Set.Card
import Mathlib.Topology.Instances.Real.Lemmas

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4784s11

open Filter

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

/-- The proposition Erdős asked to prove or disprove, quoted on p. 1.
This is the historical question, not an assertion of the authors. -/
def claim_1 : Prop :=
  ∃ r : ℕ → ℕ, (∀ n : ℕ, isSizeRamsey n (r n)) ∧
    Tendsto (fun n : ℕ => (r n : ℝ) / (n : ℝ)) atTop atTop ∧
    Tendsto (fun n : ℕ => (r n : ℝ) / (n : ℝ) ^ 2) atTop (nhds (0 : ℝ))

end Audit.A4784s11
