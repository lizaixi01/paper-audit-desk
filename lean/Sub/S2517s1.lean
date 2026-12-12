import Mathlib
import Audit.A2517
import Audit.A2517s1

set_option autoImplicit false

namespace Sub.S2517s1

theorem solution : Audit.A2517.claim_1 ↔ Audit.A2517s1.claim_1 := by
  constructor
  · intro h
    exfalso
    exact Audit.A2517.refute_claim_1 h
  · intro h
    exfalso
    have hb := (h 0 1 1).1
    have he : Finset.Icc (1 : ℕ) 0 = ∅ := by decide
    simp [he] at hb

end Sub.S2517s1
