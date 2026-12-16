import Mathlib
import Audit.A3311
import Audit.A3311s7

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3311s7

theorem solution : Audit.A3311.claim_7 ↔ Audit.A3311s7.claim_1 := by
  constructor
  · intro h7
    refine ⟨rfl, ?_⟩
    intro x y hx hy
    have hxy := h7 x y
    rw [div_eq_mul_inv]
    exact hxy
  · intro h1 x y
    obtain ⟨hset, hbody⟩ := h1
    by_cases hx : x = 0
    · subst hx
      simp [Audit.A3311.chiB, Audit.A3311.S23B, zpow_neg, zpow_zero, zpow_one,
        inv_zero, add_comm] <;> ring
    · by_cases hy : y = 0
      · subst hy
        simp [Audit.A3311.chiB, Audit.A3311.S23B, zpow_neg, zpow_zero, zpow_one,
          inv_zero, add_comm] <;> ring
      · have hxy := hbody x y hx hy
        rw [div_eq_mul_inv] at hxy
        exact hxy

end Sub.S3311s7
