import Audit.A5220
import Audit.A5220s6

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S5295

open Audit.A5220 Finset

noncomputable def alt (i m : ℕ) : ℝ :=
  ∑ j ∈ range (m+1), (-1:ℝ)^(m-j) * (m.choose j : ℝ) * (j:ℝ)^i

theorem altStep (i m : ℕ) :
    alt (i+1) (m+1) = ((m:ℝ)+1) * (alt i (m+1) + alt i m) := by
  unfold alt
  rw [sum_range_succ _ (m+1),sum_range_succ _ (m+1)]
  rw [add_right_comm _ (_ * _ ^ i), mul_add, ← sum_add_distrib, mul_sum]
  congr 1
  · apply sum_congr rfl
    intro j hj
    have h : j ≤ m := Nat.le_of_lt_succ (mem_range.mp hj)
    have C := congrArg (fun k : ℕ => (k:ℝ)) (Nat.choose_mul_succ_eq m j)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : j ≤ m+1)] at C
    push_cast at C
    rw [show m+1-j=m-j+1 by omega,pow_succ,pow_succ]
    linear_combination -(-1:ℝ)^(m-j) * (j:ℝ)^i * C
  · rw [pow_succ]
    push_cast
    ring

theorem altStirling (i m : ℕ) :
    alt i m = (m.factorial : ℝ) * (Nat.stirlingSecond i m : ℝ) := by
  induction i generalizing m with
  | zero =>
    cases m with
    | zero => simp [alt,Nat.stirlingSecond_zero]
    | succ m =>
      have e := add_pow (1:ℝ) (-1) (m+1)
      simp only [one_pow, one_mul, add_neg_cancel, zero_pow (Nat.succ_ne_zero m)] at e
      simpa [alt,Nat.stirlingSecond_zero_succ] using e.symm
  | succ i ih =>
    cases m with
    | zero => simp [alt,Nat.stirlingSecond_succ_zero]
    | succ m =>
      rw [altStep,ih,ih,Nat.stirlingSecond_succ_succ,Nat.factorial_succ]
      push_cast
      ring

theorem Sconvert (i m : ℕ) : qiS i m = (Nat.stirlingSecond i m : ℝ) := by
  change 1 / (m.factorial : ℝ) * alt i m = _
  rw [altStirling]
  have hn : (m.factorial : ℝ) ≠ 0 := by positivity
  field_simp

open Audit.A5220s6

theorem solution : Audit.A5220.claim_6 ↔ Audit.A5220s6.claim_1 := by
  have e : G = qiG := funext fun _ => one_div _
  simp only [Audit.A5220.claim_6, Audit.A5220s6.claim_1, e,
    qiLambda, Sconvert, factor, div_eq_mul_inv, Nat.succ_le_iff]

end Sub.S5295
