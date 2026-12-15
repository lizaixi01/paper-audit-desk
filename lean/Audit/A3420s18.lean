import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3420s18

noncomputable def latticeIntegrand (z x₁ x₂ x₃ x₄ : ℝ) : ℝ :=
  1 / (1 - z * (Real.cos x₁ * Real.cos x₂ * Real.cos x₃ * Real.cos x₄ +
    Real.sin x₁ * Real.sin x₂ * Real.sin x₃ * Real.sin x₄))

noncomputable def latticeIntegral (z : ℝ) : ℝ :=
  (1 / Real.pi ^ 4) *
    ∫ x₁ in (0 : ℝ)..Real.pi,
      ∫ x₂ in (0 : ℝ)..Real.pi,
        ∫ x₃ in (0 : ℝ)..Real.pi,
          ∫ x₄ in (0 : ℝ)..Real.pi, latticeIntegrand z x₁ x₂ x₃ x₄

def latticeCoefficient (n : ℕ) : ℕ :=
  Nat.choose (2 * n) n *
    ∑ j ∈ Finset.range (n + 1),
      Nat.choose n j ^ 2 * Nat.choose (2 * j) j *
        Nat.choose (2 * n - 2 * j) (n - j)

noncomputable def claim_1 : Prop :=
  ∀ z : ℝ,
    latticeIntegral z = ∑' n : ℕ, (latticeCoefficient n : ℝ) * z ^ (2 * n)

end Audit.A3420s18
