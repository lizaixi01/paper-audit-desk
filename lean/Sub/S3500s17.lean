import Mathlib
import Audit.A3500
import Audit.A3500s17

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3500s17

open scoped BigOperators

theorem solution : Audit.A3500.claim_17 ↔ Audit.A3500s17.claim_1 := by
  unfold Audit.A3500.claim_17 Audit.A3500s17.claim_1
  simp only [Nat.card_eq_fintype_card]

end Sub.S3500s17
