import Mathlib
import Audit.A10234
import Audit.A10234s43

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S10234s43

theorem solution : Audit.A10234.claim_43 ↔ Audit.A10234s43.claim_1 := by
  constructor
  · intro h z hz
    exact (h z hz).1
  · intro h z hz
    refine ⟨h z hz, ?_, ?_⟩
    · intro r
      constructor
      · rintro ⟨u, v, huv, h1, h2⟩
        have ha : (1 - r) * u + z * v = 0 := by linarith
        have hb : z * u + (1 - r) * v = 0 := by linarith
        have hsq : ((1 - r) ^ 2 - z ^ 2) = 0 := by
          rcases huv with hu | hv
          · have : ((1 - r) ^ 2 - z ^ 2) * u = 0 := by
              linear_combination (1 - r) * ha - z * hb
            exact (mul_eq_zero.mp this).resolve_right hu
          · have : ((1 - r) ^ 2 - z ^ 2) * v = 0 := by
              linear_combination (1 - r) * hb - z * ha
            exact (mul_eq_zero.mp this).resolve_right hv
        have hfac : (r - (1 + z)) * (r - (1 - z)) = 0 := by linarith
        rcases mul_eq_zero.mp hfac with h' | h'
        · left; linarith
        · right; linarith
      · rintro (rfl | rfl)
        · exact ⟨1, 1, Or.inl one_ne_zero, by ring, by ring⟩
        · exact ⟨1, -1, Or.inl one_ne_zero, by ring, by ring⟩
    · intro l _
      exact integral_gaussian l

end Sub.S10234s43
