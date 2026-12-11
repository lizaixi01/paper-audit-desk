import Mathlib
import Audit.A1723

set_option autoImplicit false

namespace Sub.S1723h1

theorem solution : ¬ Audit.A1723.claim_1 := by
  intro h
  have hp : List.Pairwise (· < ·) ([0, 1] : List Rat) := by
    apply List.Pairwise.cons
    · intro b hb
      simp at hb
      subst hb
      norm_num
    · apply List.Pairwise.cons
      · intro b hb
        simp at hb
      · exact List.Pairwise.nil
  obtain ⟨h1, h2⟩ := h [] 0 1 hp
  norm_num [Audit.A1723.integralProductValue, Audit.A1723.integralPrimitive, Audit.A1723.integralPoly, Audit.A1723.printedProductFactors, Audit.A1723.integralLinearFactor] at h1

end Sub.S1723h1
