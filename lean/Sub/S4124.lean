import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Audit.A2004

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S4124

open Audit.A2004

-- A counterexample to the isolated numerical implication, not a dynamical construction.
theorem refute_claim_1 : ¬ Audit.A2004.claim_1 := by
  have he : Real.exp 10 < 200 * 35 * 10 := by
    rw [show (10 : ℝ) = (10 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    exact lt_trans (pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos _).le
      (by decide : (10 : ℕ) ≠ 0)) (by norm_num)
  have hl := (Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 200 * 35 * 10)).2 he
  unfold claim_1 printedBound
  norm_num at hl ⊢
  refine ⟨_, ?_, le_rfl⟩
  linarith only [hl]

-- The preceding, sharper estimate already gives the desired conclusion.
theorem preceding_estimate_suffices : Audit.A2004.claim_2 := by
  have small : Real.log (200 * 35) < 13 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num)).2
    rw [show (13 : ℝ) = (13 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    exact lt_trans (by norm_num : (200 : ℝ) * 35 < 2^13)
      (pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num) (by decide : (13 : ℕ) ≠ 0))
  have ten : Real.log 10 < 4 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num)).2
    rw [show (4 : ℝ) = (4 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    exact lt_trans (by norm_num : (10 : ℝ) < 2^4)
      (pow_lt_pow_left₀ Real.exp_one_gt_two (by norm_num) (by decide : (4 : ℕ) ≠ 0))
  have hl : Real.log (200 * 35 * 10^96) < 400 := by
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num at small ⊢
    linarith only [small, ten]
  unfold claim_2 precedingBound
  norm_num at hl ⊢
  intro N h
  linarith only [hl,h]

end Sub.S4124
