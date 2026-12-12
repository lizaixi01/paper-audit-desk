import Mathlib
import Audit.A1995

set_option autoImplicit false

namespace Sub.S1995h1

theorem solution : ¬ Audit.A1995.claim_1 := by
  intro h
  have h15 := h 15 3 (by norm_num) (by norm_num)
  have hleft : Audit.A1995.joinEdgeCount 15 3 = 40 := by decide
  have hright : Audit.A1995.printedMaximum 15 3 = 39 := by decide
  rw [hleft, hright] at h15
  norm_num at h15

end Sub.S1995h1
