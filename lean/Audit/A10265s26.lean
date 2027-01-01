import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10265s26

def claim_1 : Prop :=
  ∀ (N_l : ℕ), 1 < N_l →
  ∀ (τ s : ℝ), 0 < τ → 0 ≤ s →
  ∀ (a0 : ℝ) (a : Fin (N_l - 1) → ℝ → ℝ) (u : ℝ → ℝ),
    (∀ i, Differentiable ℝ (a i)) →
    (∀ i, a i 0 = a0) →
    (∀ (i : Fin (N_l - 1)) (t : ℝ),
      τ * deriv (a i) t =
        (s - ∏ j : Fin (N_l - 1), a j t) *
          (∏ j ∈ Finset.univ.erase i, a j t)) →
    (∀ t : ℝ, u t = ∏ j : Fin (N_l - 1), a j t) →
    ∀ t : ℝ,
      τ * deriv u t =
        ((N_l : ℝ) - 1) *
          Real.rpow (u t) ((2 : ℝ) - 2 / ((N_l : ℝ) - 1)) *
          (s - u t)

end Audit.A10265s26
