import Mathlib
import Audit.A10265
import Audit.A10265s29

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10265s29

open Audit.A10265 Audit.A10265s29 Filter

theorem as_depth (r s x y : ℝ) :
    learningTimeAsDepthGrows r s x y = time17 (1 / r) s x y := by
  funext n
  unfold learningTimeAsDepthGrows time17 factor17
  ring

theorem solution : Audit.A10265.claim_29 ↔ Audit.A10265s29.claim_1 := by
  constructor
  · intro h r s x y hr _ hx hxy hy
    rw [as_depth]
    exact (tendsto_add_atTop_iff_nat 2).mpr (h (1 / r) s x y (one_div_pos.mpr hr) hx hxy hy)
  · intro h τ s x y hτ hx hxy hy
    have p := h (1 / τ) s x y (one_div_pos.mpr hτ) ((hx.trans hxy).trans hy) hx hxy hy
    rw [as_depth, one_div, one_div, inv_inv] at p
    exact (tendsto_add_atTop_iff_nat 2).mp p

end Sub.S10265s29
