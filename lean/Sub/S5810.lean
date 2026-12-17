import Mathlib
import Audit.A4637
import Audit.A4637s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5810

theorem solution : Audit.A4637.claim_2 ↔ Audit.A4637s2.claim_1 := by
  unfold Audit.A4637.claim_2 Audit.A4637.robinIneq Audit.A4637.powerFree Audit.A4637.divisorSum
    Audit.A4637s2.claim_1 Audit.A4637s2.tFree Audit.A4637s2.sumDiv
  constructor
  · intro h n hn hfree h5041
    have h' := h n h5041 hfree
    push_cast at h' ⊢
    exact h'
  · intro h n h5041 hfree
    have h' := h n (by omega) hfree h5041
    push_cast at h' ⊢
    exact h'

end Sub.S5810
