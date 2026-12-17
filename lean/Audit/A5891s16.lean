import Mathlib.Data.Real.Basic

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5891s16

def claim_1 : Prop :=
  ∀ (k l s m : ℕ), l ≤ k → 0 < s →
    ∃ (C : ℝ) (t : ℕ), 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (m : ℝ) * ((n : ℝ) + ↑((k+l)*s))^((k+l)*s*m) ≤ C * (n : ℝ)^t

end Audit.A5891s16
