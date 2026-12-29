import Mathlib
import Audit.A10265
import Audit.A10265s48

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10265s48

open Audit.A10265 Audit.A10265s48

theorem solution : Audit.A10265.claim_48 ↔ Audit.A10265s48.claim_1 := by
  constructor
  · intro h τ s c x y hτ hs hc hxy hr
    exact h τ s c x y hτ hs hc hxy (sub_pos.mp (hr y hxy.le le_rfl))
  · intro h τ s c x y hτ hs hc hxy hy
    apply h τ s c x y hτ hs hc hxy
    intro u _ hu
    exact sub_pos.mpr (lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (Real.sinh_strictMono.monotone hu) hc.le) hy)

end Sub.S10265s48
