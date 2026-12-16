import Mathlib
import Audit.A3816
import Audit.A3816s70

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3816s70

theorem solution : Audit.A3816.claim_70 ↔ Audit.A3816s70.claim_1 := by
  constructor
  · intro h70 n hn A hdet
    have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet
    have hmul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hunit
    have hmul2 : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hunit
    have hdetinv : (A⁻¹).det = 0 := h70 n A hdet A⁻¹ hmul hmul2
    have hne : (A⁻¹).det ≠ 0 := by
      intro hd
      have hdet1 : A.det * (A⁻¹).det = 1 := by
        have h := congrArg Matrix.det hmul
        simpa [Matrix.det_mul] using h
      rw [hd, mul_zero] at hdet1
      exact zero_ne_one hdet1
    exact ⟨A⁻¹, hdetinv, rfl, (hne hdetinv).elim, fun Y hYdet => (hne hdetinv).elim⟩
  · intro h1 n A hdet X hAX hXA
    by_cases hn : 0 < n
    · obtain ⟨Y, hYdet, hYeq, -, -⟩ := h1 n hn A hdet
      have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet
      have hmul2 : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hunit
      have hXinv : X = A⁻¹ := by
        calc X = 1 * X := (one_mul X).symm
          _ = (A⁻¹ * A) * X := by rw [hmul2]
          _ = A⁻¹ * (A * X) := by rw [Matrix.mul_assoc]
          _ = A⁻¹ * 1 := by rw [hAX]
          _ = A⁻¹ := mul_one A⁻¹
      rw [hXinv, ← hYeq]
      exact hYdet
    · have hn0 : n = 0 := by omega
      subst hn0
      obtain ⟨Y, hYdet, hYeq, -, -⟩ := h1 1 (by norm_num) 1 (by simp)
      have hY : Y.det ≠ 0 := by
        rw [hYeq]
        simp
      exact (hY hYdet).elim

end Sub.S3816s70
