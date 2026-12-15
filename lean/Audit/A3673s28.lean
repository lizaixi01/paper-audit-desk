import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3673s28

def claim_1 : Prop :=
  ∀ (N S K R : ℕ) (β σ μ δ D F ηg expectedGradNormSq : ℝ)
    (hQuadratic hVariance hSmoothness hBHD hStrongConvex hWeakConvex : Prop),
    hQuadratic → hVariance → hSmoothness → hBHD → S = N → ηg = 1 →
    ((0 < μ → hStrongConvex →
      ∃ (p : ℕ → ℕ → ℝ) (ηl C : ℝ),
        0 < C ∧
        ηl ≤ min (1 / (10 * β)) (min (1 / (22 * δ * (K : ℝ))) (1 / (10 * μ * (K : ℝ)))) ∧
        max (20 * β / μ) (max ((44 * δ * (K : ℝ) + 20 * μ * (K : ℝ)) / μ) (20 * (K : ℝ))) ≤ (R : ℝ) ∧
        expectedGradNormSq ≤ C * (β * σ ^ 2 / (μ * (R : ℝ) * (K : ℝ) * (N : ℝ)) +
          μ * D ^ 2 * Real.exp (-μ * (R : ℝ) * (K : ℝ) /
            (20 * β + 44 * δ * (K : ℝ) + 20 * μ * (K : ℝ))))) ∧
    (hWeakConvex →
      ∃ (p : ℕ → ℕ → ℝ) (ηl C : ℝ),
        0 < C ∧
        ηl ≤ min (1 / (10 * β)) (1 / (22 * δ * (K : ℝ))) ∧
        1 ≤ R ∧
        expectedGradNormSq ≤ C * (σ * Real.sqrt (β * F) /
          Real.sqrt ((R : ℝ) * (K : ℝ) * (N : ℝ)) +
          (β + δ * (K : ℝ)) * F / ((R : ℝ) * (K : ℝ)))))

end Audit.A3673s28
