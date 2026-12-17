import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3761s51

open scoped BigOperators

noncomputable def twoLayers {V : Type} [Fintype V] (G : SimpleGraph V) (w v : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun u => u ≠ w ∧ G.Adj u v)

def claim_1 : Prop := by
  classical
  exact ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (side : V → Bool) (w : V),
    G.Connected → (∀ u v, G.Adj u v → side u ≠ side v) →
    (∀ u, G.degree u ≤ G.degree w) → 2 ≤ G.degree w →
    ∀ v, G.Adj w v →
      (1 : ℝ) / ((G.degree w : ℝ) * (G.degree v : ℝ)) =
      ∑ u ∈ twoLayers G w v,
        (1 : ℝ) / ((G.degree w : ℝ) * (G.degree v : ℝ) * ((G.degree v : ℝ) - 1))

end Audit.A3761s51
