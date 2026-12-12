import Mathlib
import Audit.A1937
import Audit.A1937s3

set_option autoImplicit false

namespace Sub.S1937s3

theorem solution : Audit.A1937.claim_3 ↔ Audit.A1937s3.claim_1 := by
  constructor
  · intro h
    exfalso
    have h1 := h 1 (by norm_num)
    unfold Audit.A1937.negligibleGap at h1
    obtain ⟨N, hN⟩ := h1 2 (by norm_num)
    have hi := hN (N + 2) (by omega)
    have hL : Audit.A1937.leftIndex 1 (N + 2) = 1 := by
      simp [Audit.A1937.leftIndex]
    have hR : Audit.A1937.rightIndex 1 (N + 2) = 1 + (N + 2) := by
      simp [Audit.A1937.rightIndex]
    rw [hL, hR] at hi
    have hmax : max 1 (1 + (N + 2)) = 1 + (N + 2) := max_eq_right (by omega)
    rw [hmax] at hi
    omega
  · intro h
    exfalso
    have h1 := h 1 (by norm_num)
    have hns := h1.1
    unfold Audit.A1937s3.notSeparated at hns
    obtain ⟨k, hk⟩ := hns
    simp at hk

end Sub.S1937s3
