import Mathlib
import Audit.A1718

set_option autoImplicit false

namespace Sub.S1718h2

theorem solution : ¬ Audit.A1718.claim_2 := by
  intro h
  have h2 : (1325 : Nat) * 52 * 156600 = 3132 * 53 * 5000 := h
  norm_num at h2

end Sub.S1718h2
