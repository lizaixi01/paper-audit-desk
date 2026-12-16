import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3608s1

noncomputable def motherCDF (μ : ℝ) (t : ℝ) : ℝ :=
  if 1 ≤ t then 1 - Real.exp (-μ * (t - 1)) else 0

noncomputable def overallRuntime {Ω : Type*} {n : ℕ}
    (𝓘 : Set (Finset (Fin n))) (T : Fin n → Ω → ℝ) (ω : Ω) : ℝ :=
  ⨅ I : Finset (Fin n), ⨅ _ : I ∈ 𝓘, ⨆ j : Fin n, ⨆ _ : j ∈ I, T j ω

def claim_1 : Prop :=
  ∀ (n : ℕ), 0 < n →
  ∀ (ℓ : ℕ), 0 < ℓ → ℓ ≤ n →
  ∀ (μ : ℝ), 0 < μ →
  ∀ (Ω : Type*) [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P],
  ∀ (T0 : Ω → ℝ) (T : Fin n → Ω → ℝ),
    Measurable T0 →
    (∀ i : Fin n, Measurable (T i)) →
    (∀ t : ℝ, 1 ≤ t →
      P {ω | T0 ω ≤ t} = ENNReal.ofReal (1 - Real.exp (-μ * (t - 1)))) →
    (∀ i : Fin n, ∀ t : ℝ,
      P {ω | T i ω ≤ t} = ENNReal.ofReal (motherCDF μ ((ℓ : ℝ) * t))) →
    (∀ i j : Fin n, i ≠ j → ProbabilityTheory.IndepFun (T i) (T j) P) →
    ∀ (𝓘 : Set (Finset (Fin n))),
      𝓘.Nonempty →
      (∀ I ∈ 𝓘, I.Nonempty) →
      MeasureTheory.Integrable (overallRuntime 𝓘 T) P →
      (1 : ℝ) / (n : ℝ) ≤ ∫ ω, overallRuntime 𝓘 T ω ∂P

end Audit.A3608s1
