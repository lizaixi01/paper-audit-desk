import Mathlib
import Audit.A1743

set_option autoImplicit false

namespace Sub.S1743h1

theorem solution : ¬ Audit.A1743.claim_1 := by
  intro h
  obtain ⟨start, hstart⟩ := h 1 4 (by norm_num) (by norm_num)
  have hEq := hstart start (by omega)
  have hL : Audit.A1743.leftCoefficient 1 start 4 = 0 := by
    simp [Audit.A1743.leftCoefficient]
  have hR : Audit.A1743.rightCoefficient 1 4 = 1 := by
    decide
  rw [hL, hR] at hEq
  norm_num at hEq

end Sub.S1743h1
