import Mathlib
import Audit.A2494
import Audit.A2494s1

set_option autoImplicit false

namespace Sub.S2494s1

theorem solution : Audit.A2494.claim_1 ↔ Audit.A2494s1.claim_1 := by
  constructor
  · intro h
    exfalso
    exact Audit.A2494.refute_claim_1 h
  · intro h
    exfalso
    have hb := (h 0 1 1).1
    simp at hb

end Sub.S2494s1
