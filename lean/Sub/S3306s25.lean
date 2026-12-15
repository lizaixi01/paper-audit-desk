import Mathlib
import Audit.A3306
import Audit.A3306s25

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3306s25

theorem solution : Audit.A3306.claim_25 ↔ Audit.A3306s25.claim_1 := by
  have hs2 : (Complex.I * (Real.sqrt 3 : ℂ)) ^ 2 = -3 := by
    rw [mul_pow, Complex.I_sq]
    have hsqrt : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by
      exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    rw [hsqrt]
    norm_num
  have hw2 : Audit.A3306.omegaL ^ 2 + Audit.A3306.omegaL + 1 = 0 := by
    have heq : Audit.A3306.omegaL ^ 2 + Audit.A3306.omegaL + 1 =
        ((Complex.I * (Real.sqrt 3 : ℂ)) ^ 2 + 3) / 4 := by
      simp only [Audit.A3306.omegaL, Audit.A3306.D3L]
      ring
    rw [heq, hs2]
    norm_num
  have hw3 : Audit.A3306.omegaL ^ 3 = 1 := by
    have hfact : Audit.A3306.omegaL ^ 3 - 1 =
        (Audit.A3306.omegaL - 1) * (Audit.A3306.omegaL ^ 2 + Audit.A3306.omegaL + 1) := by
      ring
    rw [hw2, mul_zero] at hfact
    exact sub_eq_zero.mp hfact
  have hwne : Audit.A3306.omegaL ≠ 1 := by
    intro h1
    rw [h1] at hw2
    norm_num at hw2
  have hL : ∀ n x, Audit.A3306.filteredL (3 * n) 1 x =
      ∑ k ∈ Finset.range n, ((Nat.choose (3 * n) (3 * k + 1) : ℂ) * x ^ (3 * k + 1)) := by
    intro n x
    unfold Audit.A3306.filteredL
    have hdiv : 3 * n / 3 + 1 = n + 1 := by omega
    rw [hdiv, Finset.sum_range_succ]
    have hterm : ((Nat.choose (3 * n) (3 * n + 1) : ℂ) * x ^ (3 * n + 1)) = 0 := by
      rw [Nat.choose_eq_zero_of_lt (show 3 * n < 3 * n + 1 by omega)]
      simp
    rw [hterm, add_zero]
  have hRw : ∀ n, Audit.A3306.complexMeanL (3 * n) 1 1 =
      (1 / 3 : ℂ) * ∑ j ∈ Finset.range 3,
        Audit.A3306.omegaL ^ (2 * j) * (1 + Audit.A3306.omegaL ^ j) ^ (3 * n) := by
    intro n
    unfold Audit.A3306.complexMeanL
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    have hpow : (Audit.A3306.omegaL ^ j) ^ (3 - 1) = Audit.A3306.omegaL ^ (2 * j) := by
      rw [show 3 - 1 = 2 by norm_num, ← pow_mul, mul_comm j 2]
    rw [hpow, mul_one]
  have hexpand : ∀ n u, u ^ 3 = 1 →
      (1 / 3 : ℂ) * ∑ j ∈ Finset.range 3, u ^ (2 * j) * (1 + u ^ j) ^ (3 * n) =
      (1 / 3 : ℂ) * ((2 : ℂ) ^ (3 * n) + u ^ 2 * (1 + u) ^ (3 * n) +
        u * (1 + u ^ 2) ^ (3 * n)) := by
    intro n u hu
    have hu4 : u ^ (2 * 2) = u := by
      rw [show 2 * 2 = 3 + 1 by norm_num, pow_succ, hu, one_mul]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, mul_zero,
      mul_one, one_mul, add_zero, hu4]
    ring
  have hR : ∀ n ω, ω ^ 3 = 1 → ω ≠ 1 →
      (1 / 3 : ℂ) * ∑ j ∈ Finset.range 3, ω ^ (2 * j) * (1 + ω ^ j) ^ (3 * n) =
      (1 / 3 : ℂ) * ∑ j ∈ Finset.range 3,
        Audit.A3306.omegaL ^ (2 * j) * (1 + Audit.A3306.omegaL ^ j) ^ (3 * n) := by
    intro n ω hω3 hωne
    have hω2 : ω ^ 2 + ω + 1 = 0 := by
      have hfact : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by
        have he : (ω - 1) * (ω ^ 2 + ω + 1) = ω ^ 3 - 1 := by ring
        rw [he, hω3, sub_self]
      rcases mul_eq_zero.mp hfact with h | h
      · have hcontra : ω = 1 := sub_eq_zero.mp h
        contradiction
      · exact h
    have hprod : (ω - Audit.A3306.omegaL) * (ω - Audit.A3306.omegaL ^ 2) = 0 := by
      linear_combination hω2 - ω * hw2 + hw3
    rcases mul_eq_zero.mp hprod with h | h
    · have hωeq : ω = Audit.A3306.omegaL := sub_eq_zero.mp h
      rw [hωeq]
    · have hωeq : ω = Audit.A3306.omegaL ^ 2 := sub_eq_zero.mp h
      have hw23 : (Audit.A3306.omegaL ^ 2) ^ 3 = 1 := by
        rw [← pow_mul, mul_comm 2 3, pow_mul, hw3, one_pow]
      have hw4val : (Audit.A3306.omegaL ^ 2) ^ 2 = Audit.A3306.omegaL := by
        rw [← pow_mul, show 2 * 2 = 3 + 1 by norm_num, pow_succ, hw3, one_mul]
      rw [hωeq, hexpand n (Audit.A3306.omegaL ^ 2) hw23, hexpand n Audit.A3306.omegaL hw3,
        hw4val]
      ring
  constructor
  · intro h n x ω hω3 hωne
    have h25 := h n x
    rw [hL n x, hRw n] at h25
    rw [hR n ω hω3 hωne]
    exact h25
  · intro h n x
    have h1 := h n x Audit.A3306.omegaL hw3 hwne
    rw [hL n x, hRw n]
    exact h1

end Sub.S3306s25
