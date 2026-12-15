import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3613s10

noncomputable def independencePolynomial {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (activity : ℝ) : ℝ := by
  classical
  exact ∑ I : Finset V,
    if ∀ u ∈ I, ∀ v ∈ I, u ≠ v → ¬ G.Adj u v then activity ^ I.card else 0

def claim_1 : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (d N : ℕ) (activity : ℝ),
    Fintype.card V = N →
    (∀ v : V, (G.neighborSet v).ncard = d) →
    G.Colorable 2 →
    0 < d →
    0 ≤ activity →
    independencePolynomial G activity ≤
      (2 * (1 + activity) ^ d - 1) ^ ((N : ℝ) / (2 * (d : ℝ)))

end Audit.A3613s10
