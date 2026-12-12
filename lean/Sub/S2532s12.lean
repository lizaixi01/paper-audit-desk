import Mathlib
import Audit.A2532
import Audit.A2532s12

set_option autoImplicit false

namespace Sub.S2532s12

theorem s12_aux_poly2 :
    (∏ i ∈ Finset.range 2, (Polynomial.X - Polynomial.C ((i : ℤ)))) =
      Polynomial.X ^ 2 - Polynomial.X := by
  have hrange : Finset.range 2 = {0, 1} := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [hrange]
  simp [Finset.prod_insert, Finset.prod_singleton] <;> ring

theorem s12_aux_s1_1 : Audit.A2532s12.S1sig 1 1 = 1 := by
  simp [Audit.A2532s12.S1sig]

theorem s12_aux_s1_2_1 : Audit.A2532s12.S1sig 2 1 = -1 := by
  unfold Audit.A2532s12.S1sig
  rw [s12_aux_poly2]
  simp [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X]

theorem s12_aux_s1_2_2 : Audit.A2532s12.S1sig 2 2 = 1 := by
  unfold Audit.A2532s12.S1sig
  rw [s12_aux_poly2]
  simp [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X]

theorem s12_aux_dlam0 : Audit.A2532s12.Dlam 0 1 = 1 := by
  have hIcc : Finset.Icc 1 1 = {1} := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_singleton]
    omega
  norm_num [Audit.A2532s12.Dlam, hIcc, s12_aux_s1_1]

theorem s12_aux_dlam1 : Audit.A2532s12.Dlam 1 1 = 0 := by
  have hIcc : Finset.Icc 1 2 = {1, 2} := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    omega
  norm_num [Audit.A2532s12.Dlam, hIcc, s12_aux_s1_2_1, s12_aux_s1_2_2]

theorem s12_aux_dorder0 : Audit.A2532s12.Dorder 0 2 1 = 1 := by
  simp [Audit.A2532s12.Dorder, Audit.A2532s12.sumTuples,
    Audit.A2532s12.multCoeff, s12_aux_dlam0, Fin.prod_univ_two, Fin.sum_univ_two]

theorem s12_aux_sum1 :
    Audit.A2532s12.sumTuples 1 2
      (fun l => Audit.A2532s12.multCoeff 0 l *
        ∏ i, Audit.A2532s12.Dlam (l i) 1) = 0 := by
  unfold Audit.A2532s12.sumTuples
  apply Finset.sum_eq_zero
  intro l _
  by_cases hsum : (∑ i, (l i).val) = 1
  · rw [if_pos hsum]
    rw [Fin.sum_univ_two] at hsum
    have hlt0 : (l 0).val < 2 := (l 0).isLt
    have hlt1 : (l 1).val < 2 := (l 1).isLt
    have hcase : (l 0).val = 1 ∨ (l 1).val = 1 := by omega
    rcases hcase with hc | hc
    · simp only [Fin.prod_univ_two, hc, s12_aux_dlam1, zero_mul, mul_zero]
    · simp only [Fin.prod_univ_two, hc, s12_aux_dlam1, zero_mul, mul_zero]
  · rw [if_neg hsum]

theorem s12_aux_not_claim1 : ¬ Audit.A2532s12.claim_1 := by
  intro h
  have hh := (h 0 1 2 1).1
  rw [s12_aux_dorder0, s12_aux_sum1] at hh
  exact one_ne_zero hh

theorem solution : Audit.A2532.claim_12 ↔ Audit.A2532s12.claim_1 := by
  constructor
  · intro h
    exfalso
    exact Audit.A2532.refute_claim_12 h
  · intro h
    exfalso
    exact s12_aux_not_claim1 h

end Sub.S2532s12
