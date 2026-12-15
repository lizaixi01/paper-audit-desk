import Mathlib
import Audit.A3917
import Audit.A3917s19

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3917s19

theorem solution : Audit.A3917.claim_19 ↔ Audit.A3917s19.claim_1 := by
  have hprod : ∀ (l : ℝ) (z : ℂ) (m : ℕ),
      (∏ n ∈ Finset.Icc 1 m,
        (m : ℂ) ^ (-(l : ℂ)⁻¹) * (1 + z / (n : ℂ)) *
          (1 + (((l : ℂ)⁻¹ - z) / (n : ℂ)))) =
      Audit.A3917.prodOne (fun n => (m : ℂ) ^ (-Audit.A3917.param l) *
        Audit.A3917.twoLin l z n) m := by
    intro l z m
    have hset : (Finset.range m).image (fun i : ℕ => i + 1) = Finset.Icc 1 m := by
      ext x
      simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
      constructor
      · rintro ⟨i, hi, rfl⟩
        constructor
        · omega
        · omega
      · rintro ⟨h1, h2⟩
        exact ⟨x - 1, by omega, by omega⟩
    unfold Audit.A3917.prodOne Audit.A3917.twoLin Audit.A3917.linG Audit.A3917.param
    rw [← hset, Finset.prod_image]
    · apply Finset.prod_congr rfl
      intro i _
      simp [mul_assoc]
    · intro x _ y _ hxy
      change x + 1 = y + 1 at hxy
      omega
  constructor
  · intro hA l hl0 hl1 z hz1 hz2
    have hregGp : ∀ k : ℕ, ((l : ℂ)⁻¹ - z) ≠ -(k : ℂ) := by
      intro k hk
      apply hz2 k
      linear_combination -hk
    have hreg : Audit.A3917.regD l z := ⟨hz1, hregGp⟩
    have hlim := hA l ⟨hl0, hl1⟩ z hreg
    have hlC : (l : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hl0
    have hz0 : z ≠ 0 := by
      have h := hz1 0
      simpa using h
    have hpz0 : Audit.A3917.param l - z ≠ 0 := by
      have h := hregGp 0
      simpa [Audit.A3917.param] using h
    have hparam_ne : ∀ k : ℕ, Audit.A3917.param l ≠ -(k : ℂ) := by
      intro k hk
      have hre := congrArg Complex.re hk
      simp [Audit.A3917.param] at hre
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.zero_le k
      have hpos : (0 : ℝ) < l⁻¹ := inv_pos.mpr hl0
      linarith
    have hdcoef_eq : Audit.A3917.dCoef l z =
        (l : ℂ) ^ z * z * ((l : ℂ)⁻¹ - z) * Complex.Gamma ((l : ℂ)⁻¹) := by
      unfold Audit.A3917.dCoef Audit.A3917.param
      ring
    have hd : Audit.A3917.dCoef l z ≠ 0 := by
      rw [hdcoef_eq]
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_
      · rw [Complex.cpow_def_of_ne_zero hlC]
        exact Complex.exp_ne_zero _
      · exact hz0
      · exact hpz0
      · exact Complex.Gamma_ne_zero hparam_ne
    refine ⟨(Audit.A3917.dCoef l z)⁻¹ * (Audit.A3917.dgamma l z)⁻¹, ?_, ?_⟩
    · simp only [hprod]
      have h := Filter.Tendsto.const_mul ((Audit.A3917.dCoef l z)⁻¹) hlim
      simp only [← mul_assoc, inv_mul_cancel₀ hd, one_mul] at h
      exact h
    · have heq1 : (l : ℂ) ^ z * z * ((l : ℂ)⁻¹ - z) * Complex.Gamma ((l : ℂ)⁻¹) *
          ((Audit.A3917.dCoef l z)⁻¹ * (Audit.A3917.dgamma l z)⁻¹) =
          (Audit.A3917.dgamma l z)⁻¹ := by
        rw [← hdcoef_eq]
        exact mul_inv_cancel_left₀ hd _
      rw [heq1]
      simp [Audit.A3917.dgamma, Audit.A3917.param, one_div, mul_assoc]
  · intro hB l hl z hz
    obtain ⟨hl0, hl1⟩ := hl
    obtain ⟨hz1, hz2⟩ := hz
    have hz2a : ∀ n : ℕ, z ≠ (l : ℂ)⁻¹ + (n : ℂ) := by
      intro n hn
      apply hz2 n
      show Audit.A3917.param l - z = -(n : ℂ)
      unfold Audit.A3917.param
      linear_combination -hn
    obtain ⟨L, hlimB, hEq⟩ := hB l hl0 hl1 z hz1 hz2a
    have hdcoef_eq : Audit.A3917.dCoef l z =
        (l : ℂ) ^ z * z * ((l : ℂ)⁻¹ - z) * Complex.Gamma ((l : ℂ)⁻¹) := by
      unfold Audit.A3917.dCoef Audit.A3917.param
      ring
    have htarget : Audit.A3917.dCoef l z * L = (Audit.A3917.dgamma l z)⁻¹ := by
      rw [hdcoef_eq, ← hEq]
      simp [Audit.A3917.dgamma, Audit.A3917.param, one_div, mul_assoc]
    have h := Filter.Tendsto.const_mul (Audit.A3917.dCoef l z) hlimB
    rw [htarget] at h
    simpa only [hprod l z] using h

end Sub.S3917s19
