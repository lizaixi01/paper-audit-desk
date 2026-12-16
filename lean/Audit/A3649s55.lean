import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3649s55

def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k l : ℕ),
    let n : ℤ := (Fintype.card V : ℤ)
    let Δ : ℤ := sSup ((fun v : V => ((G.neighborSet v).ncard : ℤ)) '' (Set.univ : Set V))
    let μ : ℝ := Real.sqrt (∑ v : V, ((G.neighborSet v).ncard : ℝ)^2) / (n : ℝ)
    (k ≤ l) →
    (∀ u v : V, G.Adj u v → ((G.neighborSet u ∩ G.neighborSet v).ncard : ℤ) ≤ (k : ℤ)) →
    (∀ u v : V, u ≠ v → ((G.neighborSet u ∩ G.neighborSet v).ncard : ℤ) ≤ (l : ℤ)) →
    SimpleGraph.Connected G →
    Δ^2 - Δ * ((k : ℤ) - (l : ℤ) + 1) > (l : ℤ) * (n - 1) →
    μ = ((k : ℝ) - (l : ℝ) + 1 + Real.sqrt (((k : ℝ) - (l : ℝ) + 1)^2 + 4 * (l : ℝ) * ((n : ℝ) - 1))) / 2 →
    (∀ u v : V, G.Adj u v → (G.neighborSet u ∩ G.neighborSet v).ncard = k) ∧
    (∀ u v : V, u ≠ v → ¬G.Adj u v → (G.neighborSet u ∩ G.neighborSet v).ncard = l)

end Audit.A3649s55
