import Mathlib
import Audit.A3514
import Audit.A3514s21

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3514s21

open scoped BigOperators

theorem solution : Audit.A3514.claim_21 ↔ Audit.A3514s21.claim_1 := by
  unfold Audit.A3514.claim_21 Audit.A3514s21.claim_1
  constructor
  · intro h n p δ ab ac bc hp
    exact h n p δ (ab,ac,bc) hp
  · intro h n p δ ω hp
    rcases ω with ⟨ab,ac,bc⟩
    exact h n p δ ab ac bc hp

end Sub.S3514s21
