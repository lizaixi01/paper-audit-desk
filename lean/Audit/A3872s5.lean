import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3872s5

open MeasureTheory

abbrev EuclidPoint (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def gaussNormalizer (n : ℕ) : ℝ :=
  (Real.rpow (2 * Real.pi) ((n : ℝ) / 2))⁻¹

noncomputable def gaussWeight (n : ℕ) (u : EuclidPoint n) : ℝ :=
  gaussNormalizer n * Real.exp (- (‖u‖ ^ 2 / 2))

noncomputable def gaussianExpectation (n : ℕ) (g : EuclidPoint n → ℝ) : ℝ :=
  ∫ u : EuclidPoint n, g u * gaussWeight n u ∂ volume

noncomputable def smoothed (n : ℕ) (μ : ℝ) (f : EuclidPoint n → ℝ)
    (x : EuclidPoint n) : ℝ :=
  gaussianExpectation n (fun u => f (x + μ • u))

noncomputable def smoothedGradientFormula (n : ℕ) (μ : ℝ)
    (f : EuclidPoint n → ℝ) (x : EuclidPoint n) : EuclidPoint n :=
  gaussNormalizer n • (∫ u : EuclidPoint n,
    (((f (x + μ • u) - f x) / μ) * Real.exp (- (‖u‖ ^ 2 / 2))) • u ∂ volume)

noncomputable def smoothedDiffSecondMoment (n : ℕ) (μ : ℝ)
    (f : EuclidPoint n → ℝ) (x : EuclidPoint n) : ℝ :=
  gaussianExpectation n (fun u => (f (x + μ • u) - f x) ^ 2 * ‖u‖ ^ 2)

def InCL11 (n : ℕ) (L : ℝ) (f : EuclidPoint n → ℝ) : Prop :=
  0 ≤ L ∧ Differentiable ℝ f ∧
    ∀ x y : EuclidPoint n,
      ‖gradient f y - gradient f x‖ ≤ L * ‖y - x‖

def claim_1 : Prop :=
  ∀ (n : ℕ) (L μ : ℝ) (f : EuclidPoint n → ℝ),
    0 < μ → InCL11 n L f →
      (∀ x : EuclidPoint n,
        gradient (smoothed n μ f) x = smoothedGradientFormula n μ f x) ∧
      (∃ Lμ : ℝ, 0 ≤ Lμ ∧ Lμ ≤ L ∧
        ∀ x y : EuclidPoint n,
          ‖gradient (smoothed n μ f) y - gradient (smoothed n μ f) x‖ ≤
            Lμ * ‖y - x‖) ∧
      (∀ x : EuclidPoint n,
        |smoothed n μ f x - f x| ≤ (μ ^ 2 / 2) * L * (n : ℝ)) ∧
      (∀ x : EuclidPoint n,
        ‖gradient (smoothed n μ f) x - gradient f x‖ ≤
          (μ / 2) * L * Real.rpow ((n : ℝ) + 3) (3 / 2 : ℝ)) ∧
      (∀ x : EuclidPoint n,
        (1 / μ ^ 2) * smoothedDiffSecondMoment n μ f x ≤
          (μ ^ 2 / 2) * L ^ 2 * ((n : ℝ) + 6) ^ (3 : ℕ) +
            2 * ((n : ℝ) + 4) * ‖gradient f x‖ ^ 2)

end Audit.A3872s5
