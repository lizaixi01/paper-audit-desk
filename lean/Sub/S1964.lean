import Mathlib
import Audit.A1636

set_option autoImplicit false

namespace Sub.S1964

theorem solution : Audit.A1636.claim_9 := by
  intro x hx
  have hx1 : 0 < x + 1 := by linarith
  have h10 : (1 : ℝ) < (10 : ℝ) ^ (x + 1) := Real.one_lt_rpow (by norm_num) hx1
  have hpos : 0 < (10 : ℝ) ^ (x + 1) - 1 := by linarith
  have hlt : (10 : ℝ) ^ (x + 1) - 1 < (10 : ℝ) ^ (x + 1) := by linarith
  have step1 : Real.logb 2 ((10 : ℝ) ^ (x + 1) - 1) < Real.logb 2 ((10 : ℝ) ^ (x + 1)) :=
    Real.logb_lt_logb (by norm_num) hpos hlt
  have step2 : Real.logb 2 ((10 : ℝ) ^ (x + 1)) = (x + 1) * Real.logb 2 10 :=
    Real.logb_rpow_eq_mul_logb_of_pos (by norm_num)
  rw [step2] at step1
  exact step1

end Sub.S1964
