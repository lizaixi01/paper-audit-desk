import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10265s64

noncomputable def lambda1_at_opt (n : ℕ) (τ s : ℝ) : ℝ :=
  (((n : ℝ) - 1) / τ) * Real.rpow s ((2 * (n : ℝ) - 4) / ((n : ℝ) - 1))

def claim_1 : Prop :=
  ∀ (α : ℕ → ℝ) (τ s c : ℝ),
    0 < τ →
    0 < s →
    0 < c →
    (∀ n : ℕ, 2 ≤ n → α n = c / lambda1_at_opt n τ s) →
    ∃ C : ℝ,
      0 < C ∧
      ∃ N₀ : ℕ,
        2 ≤ N₀ ∧
        ∀ n : ℕ, N₀ ≤ n → |α n| ≤ C / ((n : ℝ) * s ^ 2)

end Audit.A10265s64
