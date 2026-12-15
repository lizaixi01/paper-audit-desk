import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3036s5

def claim_1 : Prop :=
  ∀ (N₀ E₀ : ℕ) (K : ℕ → ℝ),
    N₀ > 0 → E₀ > 0 →
    (∀ n : ℕ, n > 0 →
      K n = 2 * K (n - 1) - (N₀ : ℝ) / 3 + ((5 : ℝ)^(n - 1) + 1) / 6 * (E₀ : ℝ)) →
    (∀ n : ℕ,
      K n = (2 : ℝ)^n * K 0 + (1 - (2 : ℝ)^n) / 3 * (N₀ : ℝ) + ((5 : ℝ) * (3 : ℝ)^n - (2 : ℝ)^(n + 2) - 1) / 6 * (E₀ : ℝ))

end Audit.A3036s5
