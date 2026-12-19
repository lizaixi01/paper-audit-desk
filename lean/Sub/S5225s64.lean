import Mathlib
import Audit.A5225
import Audit.A5225s64

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5225s64

set_option maxHeartbeats 100000 in
theorem solution : Audit.A5225.claim_64 ↔ Audit.A5225s64.claim_1 := by
  have hp : ∀ (z : ℂ) (n : ℕ), Audit.A5225s64.complexPow z n = z ^ n := by
    intro z n
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [Audit.A5225s64.complexPow]
      rw [ih, pow_succ, mul_comm]
  constructor
  · intro h a ha w hw
    have h2 := h a ha w hw
    simp only [hp]
    rw [zpow_neg, zpow_natCast, ← one_div]
    exact h2
  · intro h a ha w hw
    have h2 := h a ha w hw
    simp only [hp] at h2
    rw [zpow_neg, zpow_natCast, ← one_div] at h2
    exact h2

end Sub.S5225s64
