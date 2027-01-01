import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10234s6

open MeasureTheory

abbrev Euclid (p : ℕ) := EuclideanSpace ℝ (Fin p)

def finiteFirstMoment {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    {p : ℕ} (X : Ω → Euclid p) : Prop :=
  Integrable (fun ω => ‖X ω‖) μ

noncomputable def coefficient (p : ℕ) : ℝ :=
  Real.rpow Real.pi (((p : ℝ) + 1) / 2) /
    Real.Gamma (((p : ℝ) + 1) / 2)

noncomputable def charFun {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    {p : ℕ} (X : Ω → Euclid p) (t : Euclid p) : ℂ :=
  ∫ ω, Complex.exp (Complex.I * (inner ℝ t (X ω) : ℂ)) ∂μ

noncomputable def jointChar {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    {p : ℕ} (X : Ω → Euclid p) (t s : Euclid p) : ℂ :=
  ∫ ω, Complex.exp
    (Complex.I * ((inner ℝ t (X ω) + inner ℝ s (X ω) : ℝ) : ℂ)) ∂μ

noncomputable def distanceVarianceSq {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) {p : ℕ} (X : Ω → Euclid p) : ℝ :=
  ∫ z,
    ‖jointChar μ X z.1 z.2 -
        charFun μ X z.1 * charFun μ X z.2‖ ^ 2 /
      (coefficient p * coefficient p *
        ‖z.1‖ ^ (p + 1) * ‖z.2‖ ^ (p + 1))
    ∂(volume : Measure (Euclid p × Euclid p))

noncomputable def dVar {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) {p : ℕ} (X : Ω → Euclid p) : ℝ :=
  Real.sqrt (distanceVarianceSq μ X)

def independentVars {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    {p : ℕ} (X Y : Ω → Euclid p) : Prop :=
  ∀ A B : Set (Euclid p),
    MeasurableSet A → MeasurableSet B →
      μ ((X ⁻¹' A) ∩ (Y ⁻¹' B)) = μ (X ⁻¹' A) * μ (Y ⁻¹' B)

def claim_1 : Prop :=
  ∀ (p : ℕ), 0 < p →
  ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω),
    IsProbabilityMeasure μ →
    ∀ (X Y : Ω → Euclid p),
      Measurable X → Measurable Y →
      finiteFirstMoment μ X → finiteFirstMoment μ Y →
      (dVar μ X = 0 →
        μ {ω | X ω ≠ ∫ ω', X ω' ∂μ} = 0) ∧
      (∀ (a : Euclid p) (b : ℝ) (C : Euclid p ≃ₗᵢ[ℝ] Euclid p),
        dVar μ (fun ω => a + b • C (X ω)) = |b| * dVar μ X) ∧
      (independentVars μ X Y →
        dVar μ (fun ω => X ω + Y ω) ≤ dVar μ X + dVar μ Y)

end Audit.A10234s6
