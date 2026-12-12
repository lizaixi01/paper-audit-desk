import Mathlib
import Audit.A2389

set_option autoImplicit false

namespace Sub.S2389h1

theorem solution : ¬ Audit.A2389.claim_1 := by
  intro h
  have h1 := h (-(1 / 10 : ℝ)) (by norm_num)
  have h2 : Audit.A2389.remainderLower (-(1 / 10 : ℝ)) = 759 / 800 := by
    unfold Audit.A2389.remainderLower
    norm_num
  have h3 : (1 : ℝ) + (-(1 / 10 : ℝ)) = 9 / 10 := by norm_num
  rw [h2, h3] at h1
  have h4 : Real.sqrt (9 / 10 : ℝ) < 759 / 800 := by
    have h5 : (9 / 10 : ℝ) < (759 / 800 : ℝ) ^ 2 := by norm_num
    have h6 := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 9 / 10) h5
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 759 / 800)] at h6
  linarith

end Sub.S2389h1
