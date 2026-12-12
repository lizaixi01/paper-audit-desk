import Mathlib
import Audit.A2389
import Audit.A2389s1

set_option autoImplicit false

namespace Sub.S2389s1

theorem solution : Audit.A2389.claim_1 ↔ Audit.A2389s1.claim_1 := by
  have h1 : ¬ Audit.A2389.claim_1 := by
    intro h
    unfold Audit.A2389.claim_1 at h
    have ht : |(-(1 / 10 : ℝ))| ≤ 1 / 10 := by norm_num
    have hle := h (-(1 / 10 : ℝ)) ht
    unfold Audit.A2389.remainderLower at hle
    have ha : (0 : ℝ) ≤ 1 + (-(1 / 10 : ℝ)) / 2 - (-(1 / 10 : ℝ)) ^ 2 / 8 := by norm_num
    have hmul := mul_le_mul hle hle ha (Real.sqrt_nonneg _)
    have hsq : Real.sqrt (1 + -(1 / 10 : ℝ)) * Real.sqrt (1 + -(1 / 10 : ℝ)) = 1 + -(1 / 10 : ℝ) := Real.mul_self_sqrt (by norm_num)
    rw [hsq] at hmul
    norm_num at hmul
  have h2 : ¬ Audit.A2389s1.claim_1 := by
    intro h
    unfold Audit.A2389s1.claim_1 at h
    obtain ⟨R, hR⟩ := h
    have hd : (0.1 : ℝ) = 1 / 10 := by norm_num
    have ht : |(-(1 / 10 : ℝ))| ≤ 0.1 := by
      rw [hd]
      norm_num
    have hle := (hR (-(1 / 10 : ℝ)) ht).2
    have hbase : (1 : ℝ) + -(1 / 10 : ℝ) = 9 / 10 := by norm_num
    rw [hbase] at hle
    have ha : (0 : ℝ) ≤ 1 + (-(1 / 10 : ℝ)) / 2 - (-(1 / 10 : ℝ)) ^ 2 / 8 := by norm_num
    have hb : (0 : ℝ) ≤ (9 / 10 : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_nonneg (show (0 : ℝ) ≤ 9 / 10 by norm_num) _
    have hmul := mul_le_mul hle hle ha hb
    have hr : ((9 / 10 : ℝ) ^ ((1 : ℝ) / 2)) * ((9 / 10 : ℝ) ^ ((1 : ℝ) / 2)) = 9 / 10 := by
      rw [← Real.rpow_add (show (0 : ℝ) < 9 / 10 by norm_num)]
      have hexp : (1 : ℝ) / 2 + 1 / 2 = 1 := by norm_num
      rw [hexp, Real.rpow_one]
    rw [hr] at hmul
    norm_num at hmul
  constructor
  · intro h
    exact (h1 h).elim
  · intro h
    exact (h2 h).elim

end Sub.S2389s1
