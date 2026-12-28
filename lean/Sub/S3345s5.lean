import Mathlib
import Audit.A3345
import Audit.A3345s5

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3345s5

open Audit.A3345 Audit.A3345s5

theorem solution : Audit.A3345.claim_5 ↔ Audit.A3345s5.claim_1 := by
  have plus (m : ℕ) : 1 + jacQ ^ m ≠ 0 := by
    have inj := FaithfulSMul.algebraMap_injective (Polynomial ℚ) (RatFunc ℚ)
    intro e
    have h : (1 + Polynomial.X ^ m : Polynomial ℚ) = 0 := by
      apply inj
      simpa only [map_add, map_one, map_pow, RatFunc.algebraMap_X, map_zero, jacQ] using e
    have h' := congrArg (fun p : Polynomial ℚ => p.eval 1) h
    norm_num at h'
  have hp (k : ℤ) : 1 + jacQ ^ k ≠ 0 := by
    have qne : jacQ ≠ 0 := RatFunc.X_ne_zero
    by_cases h : 0 ≤ k
    · rw [← Int.toNat_of_nonneg h, zpow_natCast]
      exact plus _
    · have ha : 1 + jacQ ^ (-k) ≠ 0 := by
        rw [← Int.toNat_of_nonneg (show 0 ≤ -k by omega), zpow_natCast]
        exact plus _
      have nz := zpow_ne_zero (-k) qne
      rw [show 1 + jacQ ^ k = (1 + jacQ ^ (-k)) / jacQ ^ (-k) by
        rw [add_div, div_self nz, one_div, zpow_neg, inv_inv, add_comm]]
      exact div_ne_zero ha nz
  have hs (m : ℕ) :
      jacH (m + 1) = jacH m * ((1 + jacQ ^ (m + 1)) / (1 - jacQ ^ (m + 1))) := by
    unfold jacH
    rw [Finset.prod_range_succ]
  have hf (n : ℕ) (k : ℤ) : jacF₁z n k = F1 n k := by
    unfold jacF₁z F1 jacHz
    by_cases H : -(n : ℤ) ≤ k ∧ k ≤ n
    · rw [ite_eq_left H,ite_eq_left (by omega),ite_eq_left (by omega)]
      rfl
    · rw [ite_eq_right H]
      by_cases h : 0 ≤ (n : ℤ) + k
      · rw [ite_eq_right (show ¬ 0 ≤ (n : ℤ) - k by omega), mul_zero]
      · rw [ite_eq_right h, mul_zero, zero_mul]
  have hg (n : ℕ) (k : ℤ) : jacG₁z n k = G1 n k := by
    have sq : (jacQ ^ ((n : ℤ) + 1)) ^ 2 = jacQ ^ (2 * (n : ℤ) + 2) := by
      rw [show 2 * (n : ℤ) + 2 = ((n : ℤ) + 1) * (2 : ℤ) by ring, zpow_mul, zpow_ofNat]
    have eqQ : qvar = jacQ := rfl
    have eqH : Hn = jacH := rfl
    unfold jacG₁z G1
    simp only [eqQ, eqH, sq]
    by_cases h : k = -(n : ℤ) - 1
    · rw [ite_eq_left h, show (n : ℤ) + k + 1 = 0 by omega,
          show (n : ℤ) - k + 1 = 2 * (n : ℤ) + 2 by omega]
      have H0 : jacHz 0 = 1 := by simp [jacHz, jacH]
      have e : jacHz ((n : ℤ) - k) = jacH (2*n+1) := by
        rw [jacHz, ite_eq_left (by omega), show ((n : ℤ) - k).toNat = 2*n+1 by omega]
      rw [H0, e]
      ring
    rw [ite_eq_right h]
    by_cases H : -(n : ℤ) ≤ k ∧ k ≤ n
    · rw [ite_eq_left H]
      simp only [F1, ite_eq_left H, eqQ, eqH]
      have hh : jacHz ((n : ℤ) + k + 1) = jacH ((n : ℤ) + k).toNat *
          ((1 + jacQ ^ ((n : ℤ) + k + 1)) / (1 - jacQ ^ ((n : ℤ) + k + 1))) := by
        rw [jacHz, ite_eq_left (by omega), show ((n : ℤ) + k + 1).toNat = ((n : ℤ) + k).toNat + 1 by omega, hs]
        rw [show (n : ℤ) + k + 1 = (((((n : ℤ) + k).toNat + 1 : ℕ)) : ℤ) by omega, zpow_natCast]
      rw [hh, jacHz, ite_eq_left (by omega)]
      have cancel := mul_inv_cancel₀ (pow_ne_zero 2 (hp k))
      conv => lhs; rw [← mul_one (_ * _)]; rhs; rw [← cancel]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    · rw [ite_eq_right H]
      unfold jacHz
      by_cases u : 0 ≤ (n : ℤ) + k + 1
      · simp only [ite_eq_right (show ¬ 0 ≤ (n : ℤ) - k by omega), mul_zero, zero_mul]
      · rw [ite_eq_right u, mul_zero, zero_mul, zero_mul]
  unfold Audit.A3345.claim_5 Audit.A3345s5.claim_1
  simp only [hf, hg]

end Sub.S3345s5
