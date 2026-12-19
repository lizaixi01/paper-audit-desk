import Mathlib
import Audit.A3250
import Audit.A3250s10

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sub.S3250s10

set_option maxHeartbeats 100000 in
theorem solution : Audit.A3250.claim_10 ↔ Audit.A3250s10.claim_1 := by
  have hrel : ∀ k₁ k₂ k₃ : ℝ,
      (1 - Audit.A3250s10.lambdaDiamond k₁ k₂ k₃)⁻¹ =
        (4 / 3 : ℝ) * (1 - Audit.A3250s10.lambdaFcc k₁ k₂ k₃)⁻¹ := by
    intro k₁ k₂ k₃
    unfold Audit.A3250s10.lambdaDiamond Audit.A3250s10.lambdaFcc
    have halg : (1 : ℝ) - (1 / 4 : ℝ) * (1 + (Real.cos k₁ * Real.cos k₂ +
        Real.cos k₂ * Real.cos k₃ + Real.cos k₁ * Real.cos k₃)) =
        (3 / 4 : ℝ) * (1 - (1 / 3 : ℝ) * (Real.cos k₁ * Real.cos k₂ +
          Real.cos k₂ * Real.cos k₃ + Real.cos k₁ * Real.cos k₃)) := by ring
    rw [halg, mul_inv, show ((3 / 4 : ℝ))⁻¹ = (4 / 3 : ℝ) by norm_num]
  have hI : (∫ k₁ in (-Real.pi)..Real.pi, ∫ k₂ in (-Real.pi)..Real.pi,
        ∫ k₃ in (-Real.pi)..Real.pi,
          (1 - Audit.A3250s10.lambdaDiamond k₁ k₂ k₃)⁻¹) =
      (4 / 3 : ℝ) * (∫ k₁ in (-Real.pi)..Real.pi,
        ∫ k₂ in (-Real.pi)..Real.pi, ∫ k₃ in (-Real.pi)..Real.pi,
          (1 - Audit.A3250s10.lambdaFcc k₁ k₂ k₃)⁻¹) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun k₁ _ => ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun k₂ _ => ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun k₃ _ => ?_
    exact hrel k₁ k₂ k₃
  have hsecond : Audit.A3250s10.watsonDiamond =
      4 / 3 * Audit.A3250s10.watsonFcc := by
    unfold Audit.A3250s10.watsonDiamond Audit.A3250s10.watsonFcc
    rw [hI]
    ring
  constructor
  · intro h
    exact ⟨h, hsecond⟩
  · intro h
    exact h.1

end Sub.S3250s10
