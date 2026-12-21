import Mathlib
import Audit.A2687
import Audit.A2687s32

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S2687s32

theorem solution : Audit.A2687.claim_32 ↔ Audit.A2687s32.claim_1 := by
  apply and_congr Iff.rfl
  constructor
  · intro h c hc C hC
    exact Filter.eventually_atTop.1 (h C c hC hc)
  · intro h C c hC hc
    exact Filter.eventually_atTop.2 (h c hc C hC)

end Sub.S2687s32
