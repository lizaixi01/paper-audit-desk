import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3271s52

def claim_1 : Prop :=
  ∀ (k : ℕ) (Rbar Rhat RhatPrev γ γbar : ℕ → ℝ),
    0 < k →
    γbar k ≠ 0 →
    (γ k / γbar k) * (2 - γ k / γbar k) ≠ 0 →
    Rbar k - Rhat k =
      ((1 - (γ k / γbar k) ^ 2) / ((γ k / γbar k) * (2 - γ k / γbar k))) *
        (Rhat k - RhatPrev (k - 1))

end Audit.A3271s52
