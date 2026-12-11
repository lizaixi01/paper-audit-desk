import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Audit.A2239

def claim_1 : Prop := (2:ℝ) ≤ Real.log (1/11) / Real.log 7 + 3

def claim_2 : Prop := (1:ℝ)/11 < 1/7

theorem prove_claim_2 : claim_2 := by norm_num [claim_2]

theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  have hl := Real.log_lt_log (by norm_num : (0:ℝ)<1/11) prove_claim_2
  have he : (1:ℝ)/7 = (7:ℝ)⁻¹ := by norm_num
  rw [he,Real.log_inv] at hl
  have hp : 0<Real.log (7:ℝ) := Real.log_pos (by norm_num)
  have hq : Real.log (1/11) / Real.log 7 < (-1:ℝ) :=
    (div_lt_iff₀ hp).mpr (by simpa using hl)
  unfold claim_1 at h
  linarith

end Audit.A2239
