import Mathlib
import Audit.A4021
import Audit.A4021s17

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S6034

open scoped Classical

theorem solution : Audit.A4021.claim_17 ↔ Audit.A4021s17.claim_1 := by
  unfold Audit.A4021.claim_17 Audit.A4021s17.claim_1
  unfold Audit.A4021.expDeg Audit.A4021.logDeg Audit.A4021s17.expDeg Audit.A4021s17.logDeg
  simp only [Real.rpow_eq_pow, Complex.cpow_eq_pow, one_div]

end Sub.S6034
