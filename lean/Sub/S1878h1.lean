import Mathlib
import Audit.A1878

set_option autoImplicit false

namespace Sub.S1878h1

theorem solution : ¬ Audit.A1878.claim_1 := by
  intro h
  have h1 := h false false
  have h2 : ¬ (Audit.A1878.spanOfOneRow false false).length = 2 ^ 1 := by
    decide
  exact h2 h1

end Sub.S1878h1
