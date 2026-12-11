import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false

namespace Audit.A2232

def cyclePoly (x : ℝ) := 1+4*x+2*x^2
noncomputable def cliqueValue : ℝ := Real.sqrt 6 / 2

def claim_1 : Prop := ∀ theta : ℝ, 0<theta → cyclePoly theta=1+6 →
  min theta cliqueValue=cliqueValue
def claim_2 : Prop := cyclePoly 1=1+6 ∧ (1:ℝ)<cliqueValue

theorem sqrtBound : (1:ℝ) < cliqueValue := by
  unfold cliqueValue
  have hsq := Real.sq_sqrt (by norm_num : (0:ℝ)≤6)
  have hnn := Real.sqrt_nonneg (6:ℝ)
  by_contra! h
  have htwo : Real.sqrt (6:ℝ)≤2 := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr htwo) (show 0≤2+Real.sqrt (6:ℝ) by linarith)]

theorem prove_claim_2 : claim_2 := ⟨by norm_num [cyclePoly],sqrtBound⟩

theorem refute_claim_1 : ¬ claim_1 := by
  intro h
  have bad:=h 1 (by norm_num) (by norm_num [cyclePoly])
  rw [min_eq_left sqrtBound.le] at bad
  exact ne_of_lt sqrtBound bad

end Audit.A2232
