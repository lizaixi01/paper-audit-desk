import Mathlib
import Audit.A1988

set_option autoImplicit false

namespace Sub.S1988h1

theorem solution : ¬ Audit.A1988.claim_1 := by
  intro h
  have h1 := h 1 (by norm_num)
  unfold Audit.A1988.printedPathVertices Audit.A1988.printedGraphVertices at h1
  norm_num at h1

end Sub.S1988h1
