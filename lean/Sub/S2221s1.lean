import Mathlib
import Audit.A2221
import Audit.A2221s1

set_option autoImplicit false

namespace Sub.S2221s1

theorem solution : Audit.A2221.claim_1 ↔ Audit.A2221s1.claim_1 := by
  have h1 : ¬ Audit.A2221.claim_1 := Audit.A2221.refute_claim_1
  have h2 : ¬ Audit.A2221s1.claim_1 := by
    unfold Audit.A2221s1.claim_1
    decide +kernel
  constructor
  · intro h
    exact (h1 h).elim
  · intro h
    exact (h2 h).elim

end Sub.S2221s1
