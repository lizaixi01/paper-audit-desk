import Mathlib
import Audit.A2350

set_option autoImplicit false

namespace Sub.S2350h2

theorem solution : ¬ Audit.A2350.claim_2 := by
  intro h
  have h2 := h.2
  have hcontra : ¬ (Audit.A2350.block (Audit.A2350.landmarks.filter (fun a => a != 0b00110)) 0b01100 = [0b10100]) := by
    decide
  exact hcontra h2

end Sub.S2350h2
