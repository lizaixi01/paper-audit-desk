import Mathlib
import Audit.A9084

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9451

open Audit.A9084

theorem prove_claim_8 : claim_8 := by
  intro θ hθ
  refine ⟨θ * 100000000 + 1, by positivity, ?_⟩
  intro A hA L S k d hL hS hk hSbound hd
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS
  have hkr : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hApos : (0 : ℝ) < A := by linarith
  have hAsq : θ * 100000000 < A ^ 2 := by
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ A - 1 by linarith)
      (show (0 : ℝ) ≤ A by linarith)]
  have hS1 : A * (L : ℝ) ^ ((3 : ℝ) / 2) / (k : ℝ) ^ 2 ≤ S :=
    le_trans (le_add_of_nonneg_right (by positivity)) hSbound
  have hmul : A * (L : ℝ) ^ ((3 : ℝ) / 2) ≤ S * (k : ℝ) ^ 2 := by
    rw [div_le_iff₀ (by positivity)] at hS1
    exact hS1
  have hpow : ((L : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = (L : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast ((L : ℝ) ^ ((3 : ℝ) / 2)) 2,
      ← Real.rpow_mul hLr.le]
    norm_num [Real.rpow_natCast]
  have hsq : A ^ 2 * (L : ℝ) ^ 3 ≤ (S : ℝ) ^ 2 * (k : ℝ) ^ 4 := by
    have h := pow_le_pow_left₀ (by positivity) hmul 2
    rw [mul_pow, mul_pow, hpow] at h
    have e : (k : ℝ) ^ 4 = ((k : ℝ) ^ 2) ^ 2 := by ring
    rw [e]
    exact h
  apply lt_of_le_of_lt hd
  apply (div_lt_iff₀ (by positivity : (0 : ℝ) < (S : ℝ) * (k : ℝ) ^ 3)).mpr
  rw [div_mul_eq_mul_div, lt_div_iff₀ hLr]
  have hprod := mul_lt_mul_of_pos_right hAsq (pow_pos hLr 3)
  nlinarith [hprod, hsq]

end Sub.S9451
