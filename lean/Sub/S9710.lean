import Mathlib
import Audit.A3378

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9710

open Audit.A3378
open Finset Real
private lemma o4mark {m : ℕ} (q w : Fin m → ℝ) (μ l a : ℝ) (ha : 0 < a)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) :
    wBernProb q w μ l * exp (a * (μ+l)) < ∏ i, (q i * exp (a * w i) + (1 - q i)) := by
  let P := fun s : Finset (Fin m) => (∏ i ∈ s, q i) * (∏ i ∈ univ \ s, (1 - q i))
  have nn : ∀ s, 0 ≤ P s := fun s => mul_nonneg (prod_nonneg fun i _ => (hq i).1)
    (prod_nonneg fun i _ => sub_nonneg.mpr (hq i).2)
  have tot : ∑ s ∈ univ.powerset, P s = 1 := by
    unfold P
    rw [← prod_add]
    simp
  have pos : 0 < ∑ s ∈ univ.powerset, P s := tot ▸ (by norm_num : (0:ℝ) < 1)
  obtain ⟨s,hs,hp⟩ := (sum_pos_iff_of_nonneg (fun s _ => nn s)).mp pos
  unfold wBernProb
  rw [sum_mul, prod_add (fun i => q i * exp (a * w i)) (fun i => 1 - q i)]
  simp only [prod_mul_distrib, ← exp_sum, ← mul_sum]
  apply sum_lt_sum
  · intro r _
    rw [mul_right_comm]
    split_ifs with hr
    · exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.le ha.le)) (nn r)
    · rw [zero_mul]; exact mul_nonneg (nn r) (exp_pos _).le
  · refine ⟨s,hs,?_⟩
    rw [mul_right_comm]
    split_ifs with h
    · exact mul_lt_mul_of_pos_left (exp_lt_exp.mpr (mul_lt_mul_of_pos_left h ha)) hp
    · rw [zero_mul]; exact mul_pos hp (exp_pos _)

private lemma o4mgf {m : ℕ} (q w : Fin m → ℝ) (a t : ℝ) (ht : t ≤ 1)
    (hw : ∀ i, 0 ≤ a * w i ∧ a * w i ≤ t) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) :
    ∏ i, (q i * exp (a * w i) + (1 - q i)) ≤ exp ((1+t) * a * ∑ i, q i * w i) := by
  rw [mul_sum, exp_sum]
  apply prod_le_prod₀
  · exact fun i _ => add_nonneg (mul_nonneg (hq i).1 (exp_pos _).le) (sub_nonneg.mpr (hq i).2)
  intro i _
  refine le_trans ?_ (add_one_le_exp _)
  have h := abs_le.mp (abs_exp_sub_one_sub_id_le (x := a * w i)
    (by rw [abs_of_nonneg (hw i).1]; exact (hw i).2.trans ht))
  have hh : exp (a * w i) - 1 ≤ (1 + t) * (a * w i) := by
    nlinarith [h.2, mul_le_mul_of_nonneg_right (hw i).2 (hw i).1]
  linarith only [mul_le_mul_of_nonneg_left hh (hq i).1]

theorem solution : Audit.A3378.claim_6 := by
  intro η hη
  let t := min 1 (η / 2)
  have ht : 0 < t := lt_min zero_lt_one (by positivity)
  refine ⟨t/2, by positivity, ?_⟩
  intro m w q z μ l hw hq hμ hl
  have hm : 0 ≤ μ := hμ.symm ▸ sum_nonneg (fun i _ => mul_nonneg (hq i).1 (hw i).1)
  have hl0 := le_trans (mul_nonneg hη.le hm) hl
  by_cases hz : 0 < z
  · let a := t / z
    have ha : 0 < a := div_pos ht hz
    have hw' : ∀ i, 0 ≤ a * w i ∧ a * w i ≤ t := by
      intro i
      refine ⟨mul_nonneg ha.le (hw i).1, ?_⟩
      exact (mul_le_mul_of_nonneg_left (hw i).2 ha.le).trans_eq (div_mul_cancel₀ _ hz.ne')
    apply lt_of_mul_lt_mul_right _ (exp_pos (a * (μ+l))).le
    refine lt_of_lt_of_le (o4mark q w μ l a ha hq) ?_
    refine le_trans (o4mgf q w a t (min_le_left _ _) hw' hq) ?_
    rw [← hμ, ← exp_add, exp_le_exp]
    have hh : t * μ ≤ l / 2 := by
      linarith [mul_le_mul_of_nonneg_right (show t ≤ η/2 from min_le_right _ _) hm]
    have he : -(t/2) * l / z = -(a * (l/2)) := by unfold a; ring
    rw [he]
    linarith only [mul_le_mul_of_nonneg_left hh ha.le]
  · have hzero : ∀ s : Finset (Fin m), ¬ μ + l < ∑ i ∈ s, w i := by
      intro s
      exact not_lt.mpr ((sum_nonpos fun i _ => (hw i).2.trans (le_of_not_gt hz)).trans
        (add_nonneg hm hl0))
    simp only [wBernProb, if_neg (hzero _), sum_const_zero]
    exact exp_pos _

end Sub.S9710
