import Mathlib
import Audit.A3245
import Audit.A3245s21

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3245s21

theorem solution : Audit.A3245.claim_21 ↔ Audit.A3245s21.claim_1 := by
  constructor
  · intro hA
    have h0 := hA 0
    rw [addOrderOf_zero] at h0
    cases h0
  · intro hB
    have hlast := hB.2.2.2.2.2.2.2.2.2
    have h0 := hlast 0
    rw [addOrderOf_zero] at h0
    cases h0

end Sub.S3245s21
