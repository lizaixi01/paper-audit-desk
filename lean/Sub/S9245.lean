import Mathlib
import Audit.A8731

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9245

open Audit.A8731

lemma w533_pmf_zero (p : ℝ) :
    bernSumPMF (Fin.cons p (fun _ : Fin 1 => 9 / 10)) 0 = (1 - p) / 10 := by
  unfold bernSumPMF
  rw [← Equiv.sum_comp (finTwoArrowEquiv Bool).symm]
  simp [Fintype.sum_prod_type, Fin.prod_univ_two]
  ring

lemma w533_pmf_one (p : ℝ) :
    bernSumPMF (Fin.cons p (fun _ : Fin 1 => 9 / 10)) 1 = (9 - 8 * p) / 10 := by
  unfold bernSumPMF
  rw [← Equiv.sum_comp (finTwoArrowEquiv Bool).symm]
  simp [Fintype.sum_prod_type, Fin.prod_univ_two,
    show (Finset.univ.filter (fun x => ![true, true] x = true)).card = 2 from rfl,
    show (Finset.univ.filter (fun x => ![true, false] x = true)).card = 1 from rfl,
    show (Finset.univ.filter (fun x => ![false, true] x = true)).card = 1 from rfl,
    show (Finset.univ.filter (fun x => ![false, false] x = true)).card = 0 from rfl]
  ring

lemma w533_pmf_two (p : ℝ) :
    bernSumPMF (Fin.cons p (fun _ : Fin 1 => 9 / 10)) 2 = 9 * p / 10 := by
  unfold bernSumPMF
  rw [← Equiv.sum_comp (finTwoArrowEquiv Bool).symm]
  simp [Fintype.sum_prod_type, Fin.prod_univ_two,
    show (Finset.univ.filter (fun x => ![true, true] x = true)).card = 2 from rfl,
    show (Finset.univ.filter (fun x => ![true, false] x = true)).card = 1 from rfl,
    show (Finset.univ.filter (fun x => ![false, true] x = true)).card = 1 from rfl,
    show (Finset.univ.filter (fun x => ![false, false] x = true)).card = 0 from rfl]
  ring

theorem refute_claim_9 : ¬ Audit.A8731.claim_9 := by
  intro h
  have hle := h 1 1 (by norm_num) (by norm_num) (by norm_num)
    (9 / 10) (1 / 10) (9 / 10) (fun _ => 9 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl)
    (fun i => ⟨by norm_num, by norm_num⟩) (fun i _ => rfl) (fun i j _ _ => rfl)
  have hlog9 : Real.log 9 = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hKL : klDivNat 2 (bernSumPMF (Fin.cons (9 / 10 : ℝ) (fun _ : Fin 1 => 9 / 10)))
      (bernSumPMF (Fin.cons (1 / 10 : ℝ) (fun _ : Fin 1 => 9 / 10)))
      = 49 / 25 * Real.log 3 - 9 / 50 * Real.log 41 := by
    have e1 : Real.log (1 / 9 : ℝ) = -2 * Real.log 3 := by
      rw [show (1 / 9 : ℝ) = (9 : ℝ)⁻¹ by norm_num, Real.log_inv, hlog9]
      ring
    have e2 : Real.log (9 / 41 : ℝ) = 2 * Real.log 3 - Real.log 41 := by
      rw [Real.log_div (by norm_num) (by norm_num), hlog9]
    unfold klDivNat
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero, w533_pmf_zero (9 / 10), w533_pmf_zero (1 / 10),
      w533_pmf_one (9 / 10), w533_pmf_one (1 / 10),
      w533_pmf_two (9 / 10), w533_pmf_two (1 / 10)]
    norm_num
    rw [e1, e2, hlog9]
    ring
  have hlog3 : 1 < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    calc Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
      _ < 3 := by norm_num
  have hlog41 : Real.log 41 < 4 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have h1 : (2.7 : ℝ) < Real.exp 1 :=
      lt_trans (by norm_num) Real.exp_one_gt_d9
    have h2 : (2.7 : ℝ) ^ 2 < (Real.exp 1) ^ 2 := by
      nlinarith [h1, Real.exp_pos 1]
    have h4 : (2.7 : ℝ) ^ 4 < (Real.exp 1) ^ 4 := by
      nlinarith [h2, sq_nonneg ((Real.exp 1) ^ 2 - (2.7 : ℝ) ^ 2),
        sq_pos_of_pos (Real.exp_pos 1)]
    have hexp : Real.exp 4 = (Real.exp 1) ^ 4 := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    rw [hexp]
    norm_num at h4 ⊢
    linarith
  norm_num at hle
  rw [hKL] at hle
  linarith

end Sub.S9245
