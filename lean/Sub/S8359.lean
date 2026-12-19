import Mathlib
import Audit.A7056

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S8359

lemma A7056_Hf_one (y : ℝ) : Audit.A7056.Hf 1 y = (1 - y)⁻¹ := by
  simp [Audit.A7056.Hf]

lemma A7056_Hf_neg_one (y : ℝ) : Audit.A7056.Hf (-1) y = (1 + y)⁻¹ := by
  simp [Audit.A7056.Hf]

lemma A7056_H_nil (x : ℝ) : Audit.A7056.H [] x = 1 := by
  simp [Audit.A7056.H]

lemma A7056_H_cons (a : ℝ) (ha : a ≠ 0) (rest : List ℝ) (x : ℝ) :
    Audit.A7056.H (a :: rest) x
      = intervalIntegral (fun y => Audit.A7056.Hf a y * Audit.A7056.H rest y) 0 x MeasureTheory.volume := by
  simp [Audit.A7056.H, ha]

lemma A7056_not_integrableOn_inv_sub (c : ℝ) (hc : 3 / 2 ≤ c) :
    ¬ MeasureTheory.IntegrableOn (fun y : ℝ => (1 - y)⁻¹) (Set.Ioc 0 c) MeasureTheory.volume := by
  intro h
  have h2 : MeasureTheory.IntegrableOn (fun y : ℝ => (1 - y)⁻¹) (Set.Ioo 1 (3 / 2)) MeasureTheory.volume := by
    apply h.mono_set
    intro y hy
    simp only [Set.mem_Ioo] at hy
    simp only [Set.mem_Ioc]
    exact ⟨by linarith, by linarith⟩
  have h3 : MeasureTheory.IntegrableOn (fun u : ℝ => ((1:ℝ) - (u + 1))⁻¹) (Set.Ioo 0 (1 / 2)) MeasureTheory.volume := by
    rw [← MeasureTheory.integrable_indicator_iff measurableSet_Ioo] at h2 ⊢
    have h4 := h2.comp_add_right (1 : ℝ)
    convert h4 using 1
    ext u
    by_cases hu : u ∈ Set.Ioo (0:ℝ) (1 / 2)
    · have hu1 : u + 1 ∈ Set.Ioo (1:ℝ) (3 / 2) := by
        simp only [Set.mem_Ioo] at hu ⊢
        constructor <;> linarith
      simp only [Set.indicator_of_mem hu, Set.indicator_of_mem hu1]
    · have hu1 : u + 1 ∉ Set.Ioo (1:ℝ) (3 / 2) := by
        intro hmem
        apply hu
        simp only [Set.mem_Ioo] at hmem ⊢
        constructor <;> linarith
      simp only [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu1]
  have h5 : MeasureTheory.IntegrableOn (fun u : ℝ => u⁻¹) (Set.Ioo 0 (1 / 2)) MeasureTheory.volume := by
    have heq : (fun u : ℝ => ((1:ℝ) - (u + 1))⁻¹) = fun u => -(u⁻¹) := by
      funext u
      have h6 : (1:ℝ) - (u + 1) = -u := by ring
      rw [h6, inv_neg]
    rw [heq] at h3
    simpa using h3.neg
  have h6 : MeasureTheory.IntegrableOn (fun u : ℝ => u ^ (-1:ℝ)) (Set.Ioo 0 (1 / 2)) MeasureTheory.volume := by
    simpa only [← Real.rpow_neg_one] using h5
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff (show (0:ℝ) < 1 / 2 by norm_num)] at h6
  norm_num at h6

lemma A7056_H_one_eq_zero (c : ℝ) (hc : 3 / 2 ≤ c) : Audit.A7056.H [1] c = 0 := by
  rw [A7056_H_cons 1 one_ne_zero [] c]
  simp only [A7056_H_nil, A7056_Hf_one, mul_one]
  rw [intervalIntegral.integral_of_le (by linarith : (0:ℝ) ≤ c)]
  exact MeasureTheory.integral_undef (A7056_not_integrableOn_inv_sub c (by linarith))

lemma A7056_H_neg_one_half : Audit.A7056.H [-1] (1 / 2) = Real.log (3 / 2) := by
  rw [A7056_H_cons (-1) (by norm_num) [] (1 / 2)]
  simp only [A7056_H_nil, A7056_Hf_neg_one, mul_one]
  rw [intervalIntegral.integral_comp_add_left (fun u : ℝ => u⁻¹) (1:ℝ)]
  rw [integral_inv]
  · norm_num
  · simp [Set.uIcc]

lemma A7056_hdef_one :
    Audit.A7056.HDefined (1 :: List.replicate (1 - 1) 0) ((1:ℝ) / 2 + 2) := by
  refine ⟨by norm_num, Or.inr (Or.inr ⟨[], [], rfl, by simp, ENNReal.ofReal_lt_top⟩)⟩

theorem refute_claim_10 : ¬ Audit.A7056.claim_10 := by
  intro h
  obtain ⟨-, h2⟩ := h 1 2 (1 / 2) (by norm_num) (by norm_num) A7056_hdef_one
  have heq := h2 (by norm_num : (1:ℝ) ≤ 2)
  have hsum : (Finset.Icc 1 (1 - 1)).sum (fun j => Audit.A7056.H (((1 :: List.replicate (1 - 1) 0).take j).map (fun a => a - 2)) (1 / 2) * Audit.A7056.H ((1 :: List.replicate (1 - 1) 0).drop j) 2) = 0 := by
    rw [Finset.Icc_eq_empty (by norm_num : ¬ (1:ℕ) ≤ 1 - 1), Finset.sum_empty]
  have hmap : (1 :: List.replicate (1 - 1) 0).map (fun a => a - (2:ℝ)) = [-1] := by
    simp only [Nat.sub_self, List.replicate_zero, List.map_cons, List.map_nil]
    norm_num
  rw [hsum, hmap] at heq
  have e1 : Audit.A7056.H (1 :: List.replicate (1 - 1) 0) (1 / 2 + 2) = 0 :=
    A7056_H_one_eq_zero (1 / 2 + 2) (by norm_num)
  have e2 : Audit.A7056.H (1 :: List.replicate (1 - 1) 0) 2 = 0 :=
    A7056_H_one_eq_zero (2 : ℝ) (by norm_num)
  rw [e1, e2, A7056_H_neg_one_half] at heq
  have hlog : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  linarith

end Sub.S8359
