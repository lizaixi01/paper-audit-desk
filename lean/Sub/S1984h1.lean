import Mathlib
import Audit.A1984

set_option autoImplicit false

namespace Sub.S1984h1

theorem solution : ¬ Audit.A1984.claim_1 := by
  intro h
  unfold Audit.A1984.claim_1 Audit.A1984.reducedConstant at h
  have hb := abs_le.mp h
  have h5 : (223 : ℝ) / 100 ≤ Real.sqrt 5 := by
    have hh : Real.sqrt (((223 : ℝ) / 100) ^ 2) ≤ Real.sqrt 5 :=
      Real.sqrt_le_sqrt (by norm_num)
    rwa [Real.sqrt_sq (show (0 : ℝ) ≤ (223 : ℝ) / 100 by norm_num)] at hh
  have h10 : (316 : ℝ) / 100 ≤ Real.sqrt 10 := by
    have hh : Real.sqrt (((316 : ℝ) / 100) ^ 2) ≤ Real.sqrt 10 :=
      Real.sqrt_le_sqrt (by norm_num)
    rwa [Real.sqrt_sq (show (0 : ℝ) ≤ (316 : ℝ) / 100 by norm_num)] at hh
  have h2 : Real.sqrt 2 ≤ (142 : ℝ) / 100 := by
    have hh : Real.sqrt 2 ≤ Real.sqrt (((142 : ℝ) / 100) ^ 2) :=
      Real.sqrt_le_sqrt (by norm_num)
    rwa [Real.sqrt_sq (show (0 : ℝ) ≤ (142 : ℝ) / 100 by norm_num)] at hh
  linarith

end Sub.S1984h1
