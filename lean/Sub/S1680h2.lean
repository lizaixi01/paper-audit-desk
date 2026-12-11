import Mathlib
import Audit.A1680

set_option autoImplicit false

namespace Sub.S1680h2

theorem solution : ¬ Audit.A1680.claim_2 := by
  intro h
  have h1 : Audit.A1680.schubertF 0 0 0 0 = Int.ofNat (Audit.A1680.boundedSchubertCount 0 0 0 0) := h 0 0 0 0
  have e1 : Audit.A1680.schubertF 0 0 0 0 = 0 := by decide
  have e2 : Audit.A1680.boundedSchubertCount 0 0 0 0 = 1 := by decide
  rw [e1, e2] at h1
  norm_num at h1

end Sub.S1680h2
