import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3766s12

open MeasureTheory Real

noncomputable def laplaceDensity (lam : ℝ) (x : ℝ) : ℝ :=
  Real.exp (-(|x|) / lam) / (2 * lam)

noncomputable def laplaceMeasure (lam : ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (laplaceDensity lam x))

def claim_1 : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (D : Type) (_ : MeasurableSpace D) (μ : Measure D) [IsProbabilityMeasure μ],
      ∀ ε b τ β : ℝ,
        0 < ε → 0 < b → 0 < τ → τ < 1 → 0 < β → β < 1 →
        ∀ n : ℕ,
          (n : ℝ) ≥ c * (Real.log (1 / β) / Real.log 2 * b ^ 2) / (ε ^ 2 * τ ^ 2) →
          ∀ g : D → ℝ,
            (∀ u : D, |g u| ≤ b) →
            Measurable g →
            let joint : Measure (Fin n → D × ℝ) :=
              Measure.pi (fun _ : Fin n => μ.prod (laplaceMeasure (2 * b / ε)))
            let out : (Fin n → D × ℝ) → ℝ :=
              fun ω => (∑ i : Fin n, (g (ω i).1 + (ω i).2)) / n
            joint {ω | |out ω - ∫ u, g u ∂μ| ≤ τ} ≥ ENNReal.ofReal (1 - β)

end Audit.A3766s12
