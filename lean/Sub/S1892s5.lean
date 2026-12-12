import Mathlib
import Audit.A1892
import Audit.A1892s5

set_option autoImplicit false

namespace Sub.S1892s5

theorem solution : Audit.A1892.claim_5 ↔ Audit.A1892s5.claim_1 := by
  have h₀ : Audit.A1892.edgeProduct 3 (Audit.A1892.pathEdge 2) = 64 := by
    decide
  have h₁ : Audit.A1892s5.Prod2KPath 3 2 = 64 := by
    decide
  constructor
  · intro h
    have hc := h 2 3 (by decide) (by decide) (by decide)
    rw [h₀] at hc
    norm_num [Audit.A1892.shortFactors] at hc <;> simp at hc
  · intro h
    have hc := h 3 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [h₁] at hc
    norm_num at hc <;> simp at hc

end Sub.S1892s5
