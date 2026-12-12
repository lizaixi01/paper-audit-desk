import Mathlib
import Audit.A2526
import Audit.A2526s1

set_option autoImplicit false

namespace Sub.S2526s1

theorem solution : Audit.A2526.claim_1 ↔ Audit.A2526s1.claim_1 := by
  have hf : ¬ Audit.A2526.claim_1 := Audit.A2526.refute_claim_1
  have hs : ¬ Audit.A2526s1.claim_1 := by
    intro h
    have h0 := (h 1 1 0).1
    simp at h0
  constructor
  · intro h
    exfalso
    exact hf h
  · intro h
    exfalso
    exact hs h

end Sub.S2526s1
