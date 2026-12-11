import Mathlib
import Audit.A1725
import Audit.A1725s1

set_option autoImplicit false

namespace Sub.S1725s1

theorem solution : Audit.A1725.claim_1 ↔ Audit.A1725s1.claim_1 := by
  constructor
  · intro h
    unfold Audit.A1725.claim_1 at h
    obtain ⟨f, hf1, hf2⟩ := h 2 0 (by norm_num)
    obtain ⟨y, hy0, hy2, hyf⟩ := hf1 1 (by norm_num) (by norm_num)
    have hr : Audit.A1725.packingRadicand 2 0 1 = -1 := by
      unfold Audit.A1725.packingRadicand
      norm_num
    rw [hr] at hy2
    exfalso
    have hnn : (0 : ℝ) ≤ y ^ 2 := sq_nonneg y
    linarith
  · intro h
    unfold Audit.A1725s1.claim_1 at h
    have hm1 : (1 / 2 : ℝ) ∈ Set.Icc 0 (((2 : ℕ) : ℝ) - 1) := ⟨by norm_num, by norm_num⟩
    have hm2 : (1 : ℝ) ∈ Set.Icc 0 (((2 : ℕ) : ℝ) - 1) := ⟨by norm_num, by norm_num⟩
    have hle := h 2 0 (by norm_num) hm1 hm2 (by norm_num)
    have h1 : Audit.A1725s1.auxFun 2 0 1 = 0 := by
      unfold Audit.A1725s1.auxFun
      have hs : Real.sqrt (2 * ((0 : ℕ) : ℝ) - ((2 : ℕ) : ℝ) * (1 : ℝ) + (1 + 1) ^ 2 / 4) = 0 :=
        Real.sqrt_eq_zero_of_nonpos (by norm_num)
      rw [hs]
      norm_num
    have h2 : Audit.A1725s1.auxFun 2 0 (1 / 2 : ℝ) = -1 / 4 := by
      unfold Audit.A1725s1.auxFun
      have hs : Real.sqrt (2 * ((0 : ℕ) : ℝ) - ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) + (1 + 1 / 2) ^ 2 / 4) = 0 :=
        Real.sqrt_eq_zero_of_nonpos (by norm_num)
      rw [hs]
      norm_num
    rw [h1, h2] at hle
    exfalso
    linarith

end Sub.S1725s1
