import Mathlib
import Audit.A1998

set_option autoImplicit false

namespace Sub.S1998h3

theorem solution : ¬ Audit.A1998.claim_3 := by
  intro h
  have h2 : ¬ Audit.A1998.eShift 1 2 Audit.A1998.zeroWord = Audit.A1998.twiceFirst := by
    decide
  exact h2 h.1

end Sub.S1998h3
