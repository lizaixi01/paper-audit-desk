import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9818s1

def claim_1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected →
    ∀ (side : Fin n → Bool), (∀ u v, G.Adj u v → side u ≠ side v) →
    ∀ w, side w = false → 2 ≤ G.degree w → (∀ u, G.degree u ≤ G.degree w) →
    let Δ : ℝ := G.degree w
    ∀ v, G.Adj w v →
      let d : ℝ := G.degree v
      let S := (G.neighborFinset v).erase w
      1 / (Δ * d) = ∑ _u ∈ S, 1 / (Δ * d * (d - 1))

end Audit.A9818s1
