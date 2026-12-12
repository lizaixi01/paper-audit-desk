import Mathlib
import Audit.A2490
import Audit.A2490s1

set_option autoImplicit false

namespace Sub.S2490s1

theorem solution : Audit.A2490.claim_1 ↔ Audit.A2490s1.claim_1 := by
  have ha : ¬ Audit.A2490.claim_1 := Audit.A2490.refute_claim_1
  have hb : ¬ Audit.A2490s1.claim_1 := by
    intro h
    have a := h 0 0 0 (by norm_num)
    simp [Audit.A2490s1.hNumOrd, Audit.A2490s1.iterD] at a
  constructor
  · intro h
    exact absurd h ha
  · intro h
    exact absurd h hb

end Sub.S2490s1
