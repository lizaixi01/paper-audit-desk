import Mathlib
import Audit.A8939

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S9620

lemma aux8939_inv (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : ∀ k : ℕ,
    0 ≤ Audit.A8939.R k x ∧ Audit.A8939.R k x ≤ (1 / 4 : ℝ) ^ k ∧
      x * (1 - x) - ∑ i ∈ Finset.range k, Audit.A8939.R (i + 1) x =
        Audit.A8939.R k x - 4 ^ k * (Audit.A8939.R k x) ^ 2 := by
  intro k
  induction k with
  | zero =>
    have hR0 : Audit.A8939.R 0 x = x := rfl
    refine ⟨by rw [hR0]; exact hx0, by rw [hR0]; simpa using hx1, ?_⟩
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, one_mul, hR0]
    ring
  | succ k ih =>
    obtain ⟨hy0, hy1, hid⟩ := ih
    set y := Audit.A8939.R k x with hy
    have hthr : Real.rpow 2 (1 - 2 * ((k + 1 : ℕ) : ℝ)) = (1 / 2) * (1 / 4 : ℝ) ^ k := by
      have hexp : (1 : ℝ) - 2 * ((k + 1 : ℕ) : ℝ) = -((2 * k + 1 : ℕ) : ℝ) := by
        push_cast
        ring
      rw [hexp]
      show (2 : ℝ) ^ (-((2 * k + 1 : ℕ) : ℝ)) = _
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast,
        pow_succ, pow_mul]
      norm_num [div_pow, one_pow]
    have hR : Audit.A8939.R (k + 1) x =
        max (y / 2) 0 - max (y - (1 / 2) * (1 / 4 : ℝ) ^ k) 0 := by
      show Audit.A8939.T (k + 1) (Audit.A8939.R k x) = _
      unfold Audit.A8939.T
      rw [hthr]
    have hsum : x * (1 - x) - ∑ i ∈ Finset.range (k + 1), Audit.A8939.R (i + 1) x =
        (y - 4 ^ k * y ^ 2) - Audit.A8939.R (k + 1) x := by
      rw [Finset.sum_range_succ]
      linarith [hid]
    have htpos : (0 : ℝ) < (1 / 4 : ℝ) ^ k := by positivity
    by_cases hcase : y ≤ (1 / 2) * (1 / 4 : ℝ) ^ k
    · have hR' : Audit.A8939.R (k + 1) x = y / 2 := by
        rw [hR, max_eq_left (by linarith), max_eq_right (by linarith)]
        ring
      refine ⟨by rw [hR']; linarith, ?_, ?_⟩
      · rw [hR', pow_succ]
        linarith
      · rw [hsum, hR', pow_succ]
        ring
    · push_neg at hcase
      have hR' : Audit.A8939.R (k + 1) x = (1 / 2) * (1 / 4 : ℝ) ^ k - y / 2 := by
        rw [hR, max_eq_left (by linarith), max_eq_left (by linarith)]
        ring
      refine ⟨by rw [hR']; linarith, ?_, ?_⟩
      · rw [hR', pow_succ]
        linarith
      · rw [hsum, hR', show (4 : ℝ) ^ (k + 1) = 4 ^ k * 4 from pow_succ 4 k]
        have h4t : (4 : ℝ) ^ k * ((1 / 4 : ℝ) ^ k) = 1 := by
          rw [← mul_pow]
          norm_num
        have h4t2 : (4 : ℝ) ^ k * ((1 / 4 : ℝ) ^ k) ^ 2 = (1 / 4 : ℝ) ^ k := by
          rw [pow_two, ← mul_assoc, h4t, one_mul]
        have hexp : (4 : ℝ) ^ k * 4 * ((1 / 2) * (1 / 4 : ℝ) ^ k - y / 2) ^ 2 =
            (1 / 4 : ℝ) ^ k - 2 * y + 4 ^ k * y ^ 2 := by
          linear_combination h4t2 - 2 * y * h4t
        linarith [hexp]

theorem prove_claim_1 : Audit.A8939.claim_1 := by
  intro m _hm x hx0 hx1
  obtain ⟨hy0, hy1, hid⟩ := aux8939_inv x hx0 hx1 m
  set y := Audit.A8939.R m x with hy
  have h4y : (4 : ℝ) ^ m * y ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hy1 (by positivity : (0 : ℝ) ≤ 4 ^ m)
    rw [← mul_pow] at h
    norm_num at h
    exact h
  have he0 : 0 ≤ x * (1 - x) - ∑ k ∈ Finset.range m, Audit.A8939.R (k + 1) x := by
    rw [hid]
    have : (4 : ℝ) ^ m * y ^ 2 ≤ y := by
      have h := mul_le_mul_of_nonneg_right h4y hy0
      calc (4 : ℝ) ^ m * y ^ 2 = ((4 : ℝ) ^ m * y) * y := by ring
        _ ≤ 1 * y := h
        _ = y := one_mul y
    linarith
  have hele : x * (1 - x) - ∑ k ∈ Finset.range m, Audit.A8939.R (k + 1) x ≤
      (1 / 4 : ℝ) ^ m := by
    rw [hid]
    have hnn : (0 : ℝ) ≤ 4 ^ m * y ^ 2 := by positivity
    linarith
  have hbound : (1 / 4 : ℝ) ^ m ≤ Real.rpow 2 (-(m : ℝ)) := by
    show (1 / 4 : ℝ) ^ m ≤ (2 : ℝ) ^ (-(m : ℝ))
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    rw [div_pow, one_pow, one_div]
    gcongr
    norm_num
  rw [abs_of_nonneg he0]
  linarith

end Sub.S9620
