import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3635s21

def claim_1 : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∃ ζ₀ : ℝ, 0 < ζ₀ ∧ ζ₀ < 1 ∧
    ∀ ζ : ℝ, 0 < ζ → ζ ≤ ζ₀ →
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (Δ : ℝ),
        (∀ v : V, (G.degree v : ℝ) ≤ Δ) →
        (∀ v : V,
          ((G.induce (G.neighborSet v)).edgeFinset.card : ℝ) ≤ ζ * Δ ^ 2) →
        ∃ n : ℕ, G.Colorable n ∧ (n : ℝ) ≤ K * Δ / Real.log (1 / ζ)

end Audit.A3635s21
