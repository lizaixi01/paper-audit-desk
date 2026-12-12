import Mathlib
import Audit.A2498
import Audit.A2498s4

set_option autoImplicit false

namespace Sub.S2498s4

theorem solution : Audit.A2498.claim_4 ↔ Audit.A2498s4.claim_1 := by
  unfold Audit.A2498.claim_4 Audit.A2498s4.claim_1
    Audit.A2498.krawtchouk Audit.A2498s4.KrawtchoukPolynomial
  constructor
  · intro h q m x t hm hq hx ht
    exact h q m x t hq hm hx ht
  · intro h q m x t hq hm hx ht
    exact h q m x t hm hq hx ht

end Sub.S2498s4
