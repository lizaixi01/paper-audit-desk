import Mathlib
import Audit.A1892

set_option autoImplicit false

namespace Sub.S1892h1

theorem solution : ¬ Audit.A1892.claim_1 := by
  intro h
  have h2 := h 2 2 0 (by norm_num) (by norm_num) (by norm_num)
  have h3 : Audit.A1892.graphDegree 2 (Audit.A1892.starEdge 2) 0 = 1 := by decide
  rw [h3] at h2
  norm_num at h2

end Sub.S1892h1
