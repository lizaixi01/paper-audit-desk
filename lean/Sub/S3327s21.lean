import Mathlib
import Audit.A3327
import Audit.A3327s21

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3327s21

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3327.claim_21 ↔ Audit.A3327s21.claim_1 := by
  constructor
  · intro hA
    have hz : (1 : ℕ) = 2 := by
      have h0 := hA 0
      rw [addOrderOf_zero] at h0
      exact h0
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals cases hz
  · intro hB
    have hz : (1 : ℕ) = 2 := by
      have h0 := hB.2.2.2.2.2.2.2.2.2 0
      rw [addOrderOf_zero] at h0
      exact h0
    cases hz

end Sub.S3327s21
