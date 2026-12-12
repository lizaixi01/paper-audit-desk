import Mathlib
import Audit.A1892

set_option autoImplicit false

namespace Sub.S1892h2

theorem solution : ¬ Audit.A1892.claim_2 := by
  intro h
  have h2 := h 2 3 (by norm_num) (by norm_num)
  have hL : Audit.A1892.degreeProduct 3 (Audit.A1892.starEdge 2) = 8 := by decide
  have hR : (3 - 2 : Nat) ^ 2 * 2 ^ (3 - 2) = 2 := by norm_num
  rw [hL, hR] at h2
  norm_num at h2

end Sub.S1892h2
