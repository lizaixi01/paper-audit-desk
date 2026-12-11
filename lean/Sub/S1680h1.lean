import Mathlib
import Audit.A1680

set_option autoImplicit false

namespace Sub.S1680h1

theorem solution : ¬ Audit.A1680.claim_1 := by
  intro h
  have h0 := h 0 0 0
  have hne : Audit.A1680.schubertF (0 + 1) 0 0 0 ≠ ((List.range (0 + 1)).map (fun i => Audit.A1680.schubertF 0 0 0 (-Int.ofNat i))).sum := by
    decide
  exact hne h0

end Sub.S1680h1
