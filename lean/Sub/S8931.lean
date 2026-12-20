import Mathlib
import Audit.A8889
import Audit.A8889s9

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8931

theorem solution : Audit.A8889.claim_9 ↔ Audit.A8889s9.claim_1 := by
  constructor
  · intro h a b α ha hb hab
    have hh := h a b hab α ha hb
    simpa [Audit.A8889s9.claim_1, Audit.A8889.val30, Nat.cast_add] using hh
  · intro h p q hq α ha hb
    have hh := h p q α ha hb hq
    simpa [Audit.A8889s9.claim_1, Audit.A8889.val30, Nat.cast_add] using hh

end Sub.S8931
