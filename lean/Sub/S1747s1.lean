import Mathlib
import Audit.A1747
import Audit.A1747s1

set_option autoImplicit false

namespace Sub.S1747s1

theorem solution : Audit.A1747.claim_1 ↔ Audit.A1747s1.claim_1 := by
  have h1 : ¬ Audit.A1747.claim_1 := by
    intro h
    have hc : Audit.A1747.secondTypeDistance 1 = 14 := h 1 (by decide)
    have hn : Audit.A1747.secondTypeDistance 1 ≠ 14 := by decide
    exact hn hc

  have h2 : ¬ Audit.A1747s1.claim_1 := by
    intro h
    have hc : Audit.A1747s1.g2 1 = 14 := h 1 (by decide)
    have hn : Audit.A1747s1.g2 1 ≠ 14 := by decide
    exact hn hc

  constructor
  · intro h
    exact (h1 h).elim
  · intro h
    exact (h2 h).elim

end Sub.S1747s1
