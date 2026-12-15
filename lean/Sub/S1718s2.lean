import Mathlib
import Audit.A1718
import Audit.A1718s2

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S1718s2

theorem solution : Audit.A1718.claim_2 ↔ Audit.A1718s2.claim_1 := by
  constructor
  · intro h
    have hrat :
        (1325 : ℚ) * 52 * 156600 = (3132 : ℚ) * 53 * 5000 := by
      exact_mod_cast h
    have hc :
        Audit.A1718s2.c12453 = (1 : ℚ) / 156600 := by
      change
        (1325 / 3132 : ℚ) * (52 / 53) / 5000 = (1 : ℚ) / 156600
      field_simp
      exact hrat
    exact ⟨rfl, rfl, rfl, rfl, hc, rfl⟩
  · rintro ⟨htuple, htwice, hcl, hcd, hc1, hc2⟩
    have hrat :
        (1325 : ℚ) * 52 * 156600 = (3132 : ℚ) * 53 * 5000 := by
      have hq :
          (1325 / 3132 : ℚ) * (52 / 53) / 5000 = (1 : ℚ) / 156600 := by
        calc
          (1325 / 3132 : ℚ) * (52 / 53) / 5000 =
              Audit.A1718s2.CL12453 * Audit.A1718s2.CD12453 / 5000 := by
                rw [hcl, hcd]
          _ = Audit.A1718s2.c12453 := hc2.symm
          _ = (1 : ℚ) / 156600 := hc1
      field_simp at hq
      exact hq
    exact_mod_cast hrat

end Sub.S1718s2
