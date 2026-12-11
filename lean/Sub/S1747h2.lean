import Mathlib
import Audit.A1747

set_option autoImplicit false

namespace Sub.S1747h2

theorem solution : ¬ Audit.A1747.claim_2 := by
  intro h
  have h1 := h 1 (by norm_num)
  have h2 : Audit.A1747.totalDistance 1 false = 46 := by decide
  rw [h2] at h1
  norm_num at h1

end Sub.S1747h2
