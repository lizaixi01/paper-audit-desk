import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3036s5

def claim_1 : Prop :=
  ∀ (K : ℕ → ℝ) (N₀ E₀ : ℝ),
    (∀ n : ℕ, 0 < n →
      K n = 2 * K (n - 1) - N₀ / 3 + ((5 : ℝ) ^ (n - 1) + 1) / 6 * E₀) ∧
    (∀ n : ℕ,
      K n = (2 : ℝ) ^ n * K 0 + (1 - (2 : ℝ) ^ n) / 3 * N₀ +
        (5 * (3 : ℝ) ^ n - (2 : ℝ) ^ (n + 2) - 1) / 6 * E₀)

end Audit.A3036s5
