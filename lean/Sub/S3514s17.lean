import Mathlib
import Audit.A3514
import Audit.A3514s17

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3514s17

open scoped BigOperators

theorem solution : Audit.A3514.claim_17 ↔ Audit.A3514s17.claim_1 := by
  unfold Audit.A3514.claim_17 Audit.A3514s17.claim_1
  constructor
  · intro h n p ε K hnp hp hp1 he hk
    have hkpos : 0 < K := (Real.rpow_pos_of_pos hp _).trans hk
    exact h ε K n p he hp hp1 hkpos hk hnp
  · intro h ε K n p he hp hp1 hkpos hk hnp
    exact h n p ε K hnp hp hp1 he hk

end Sub.S3514s17
