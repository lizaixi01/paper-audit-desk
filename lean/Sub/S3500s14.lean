import Mathlib
import Audit.A3500
import Audit.A3500s14

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3500s14

theorem solution : Audit.A3500.claim_14 ↔ Audit.A3500s14.claim_1 := by
  unfold Audit.A3500.claim_14 Audit.A3500s14.claim_1
  have e (x y : ℝ) : ((Real.sqrt 2 - 1) / 2) * x ^ 2 + 2 * ((Real.sqrt 2 - 2) / 2) * x * y + (Real.sqrt 2 - 1) * y ^ 2 = x * (Audit.A3500s14.a*x+Audit.A3500s14.b*y)+y*(Audit.A3500s14.b*x+Audit.A3500s14.c*y) := by
    unfold Audit.A3500s14.a Audit.A3500s14.b Audit.A3500s14.c
    ring
  constructor
  · intro h x y
    rw [← e]
    exact h x y
  · intro h x y
    rw [e]
    exact h x y

end Sub.S3500s14
