import Mathlib
import Audit.A1636

set_option autoImplicit false

namespace Sub.S2024

theorem solution : Audit.A1636.claim_10 := by
  have h10lt : (10 : ℝ) < (2 : ℝ) ^ ((10 : ℝ) / 3) := by
    have hcube : ((2 : ℝ) ^ ((10 : ℝ) / 3)) ^ 3 = 1024 := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ ((10 : ℝ) / 3)) 3,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hexp : (10 : ℝ) / 3 * ((3 : ℕ) : ℝ) = ((10 : ℕ) : ℝ) := by norm_num
      rw [hexp, Real.rpow_natCast]
      norm_num
    have hypos : 0 ≤ (2 : ℝ) ^ ((10 : ℝ) / 3) := Real.rpow_nonneg (by norm_num) _
    by_contra hle
    push_neg at hle
    have hle3 : ((2 : ℝ) ^ ((10 : ℝ) / 3)) ^ 3 ≤ (10 : ℝ) ^ 3 :=
      pow_le_pow_left₀ hypos hle 3
    rw [hcube] at hle3
    norm_num at hle3
  have hlog : Real.logb 2 10 < 10 / 3 := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]
    exact h10lt
  have hnat : ∀ n : ℕ, 2 ≤ n → 10 * (n + 1) ≤ 3 * 10 ^ (n - 1) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      have h1 : n + 1 - 1 = n := by omega
      rw [h1]
      have hpowstep : (10 : ℕ) ^ n = 10 ^ (n - 1) * 10 := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega]
        rw [pow_succ]
      rw [hpowstep]
      have hge1 : 1 ≤ 10 ^ (n - 1) := Nat.one_le_pow _ _ (by norm_num)
      omega
  intro n hn
  have hcast : (10 : ℝ) * ((n : ℝ) + 1) ≤ 3 * (10 : ℝ) ^ (n - 1) := by
    have h := hnat n hn
    have h' : ((10 * (n + 1) : ℕ) : ℝ) ≤ ((3 * 10 ^ (n - 1) : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at h'
    exact h'
  have hexp : ((n : ℝ) - 1) = (((n - 1 : ℕ)) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  calc ((n : ℝ) + 1) * Real.logb 2 10
      < ((n : ℝ) + 1) * (10 / 3) := by
        apply mul_lt_mul_of_pos_left hlog
        positivity
    _ ≤ (10 : ℝ) ^ ((n : ℝ) - 1) := by
        rw [hexp, Real.rpow_natCast]
        linarith [hcast]

end Sub.S2024
