import Mathlib
import Audit.A2498
import Audit.A2498s5

set_option autoImplicit false

namespace Sub.S2498s5

theorem solution : Audit.A2498.claim_5 ↔ Audit.A2498s5.claim_1 := by
  have hk : ∀ q t x m : ℕ, Audit.A2498.krawtchouk q t x m = Audit.A2498s5.krawtchouk q t x m :=
    fun q t x m => rfl
  constructor
  · intro h q m x t hm hq hx ht
    have h1 := h q m x t hq hm hx ht
    rwa [hk] at h1
  · intro h q m x t hq hm hx ht
    have h1 := h q m x t hm hq hx ht
    rwa [← hk] at h1

end Sub.S2498s5
