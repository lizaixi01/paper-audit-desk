import Mathlib
import Audit.A1849

set_option autoImplicit false

namespace Sub.S1849h2

theorem solution : ¬ Audit.A1849.claim_2 := by
  intro h
  have h10 := h 10 2 (by norm_num) (by norm_num)
  have e1 : Audit.A1849.printedDeletionBound 10 2 = 2 := by
    first
      | norm_num [Audit.A1849.printedDeletionBound, Audit.A1849.joinNumerical]
      | decide
  have e2 : Audit.A1849.printedComparison 10 2 = 1 := by
    first
      | norm_num [Audit.A1849.printedComparison]
      | decide
  rw [e1, e2] at h10
  norm_num at h10

end Sub.S1849h2
