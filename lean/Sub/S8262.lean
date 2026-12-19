import Mathlib
import Audit.A2905

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8262

open Audit.A2905

-- Lemma 3 allows α₂ = 0, β₂ = 1 together with α₁ = β₁ = 0.
-- Use f ≡ 1 on the closed strip [0,1], Q = exp(1)-1 and A = B = 1.
-- On the right boundary the logarithm is at least one. At the real
-- midpoint the complex logarithm is real and strictly between 0 and 1.
theorem refute_claim_5 : ¬ Audit.A2905.claim_5 := by
  intro h
  let Q := Real.exp 1-1
  have two : 1+1 < Real.exp 1 := Real.add_one_lt_exp one_ne_zero
  have q : 1 < Q := by unfold Q;linarith
  have growth (z : ℂ) : ‖(1:ℂ)‖ < 1*Real.exp (Real.exp (1*|z.im|)) := by
    rw [norm_one,one_mul,Real.one_lt_exp_iff]
    exact Real.exp_pos _
  have right (z : ℂ) (hz : z.re=1) : 1 ≤ Real.log ‖(Q:ℂ)+z‖ := by
    have low : Real.exp 1 ≤ ‖(Q:ℂ)+z‖ := by
      apply le_trans _ (Complex.re_le_norm _)
      rw [Complex.add_re,Complex.ofReal_re,hz]
      exact le_of_eq (sub_add_cancel _ _).symm
    exact (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le low)).mpr low
  have mid := h (fun _ => 1) 0 1 Q 1 1 1 1 0 0 0 1
    (by simpa using q) one_pos (by norm_num;linarith [Real.pi_gt_three]) one_pos
    le_rfl le_rfl le_rfl le_rfl zero_le_one zero_lt_one
    (differentiableOn_const _) continuousOn_const (fun z _ _ => growth z)
    (by intro z _;simp) (fun z hz => by simpa using right z hz)
    ((1/2:ℝ):ℂ) (by norm_num) (by norm_num)
  have hx : 1 < Q+1/2 := by linarith
  have low := Real.log_pos hx
  have high : Real.log (Q+1/2)<1 :=
    (Real.log_lt_iff_lt_exp (zero_lt_one.trans hx)).mpr (by unfold Q;linarith)
  have eq : ‖Complex.log ((Q:ℂ)+((1/2:ℝ):ℂ))‖ = Real.log (Q+1/2) := by
    rw [←Complex.ofReal_add,←Complex.ofReal_log (zero_lt_one.trans hx).le,Complex.norm_real,
      Real.norm_of_nonneg low.le]
  have impossible : (1:ℝ) ≤ Real.log (Q+1/2) ^ (1/2:ℝ) := by
    rw [eq] at mid
    simpa using mid
  exact (Real.rpow_lt_one low.le high (by norm_num : 0 < (1/2:ℝ))).not_ge impossible

end Sub.S8262
