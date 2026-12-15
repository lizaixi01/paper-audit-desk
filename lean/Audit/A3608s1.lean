import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3608s1

noncomputable def motherCDF (mu : ℝ) (t : ℝ) : ℝ :=
  if t ≥ 1 then 1 - Real.exp (-mu * (t - 1)) else 0

noncomputable def subtaskCDF (mu : ℝ) (ℓ : ℝ) (t : ℝ) : ℝ :=
  motherCDF mu (ℓ * t)

def claim_1 : Prop :=
  ∀ (n : ℕ), 0 < n →
    ∀ (mu : ℝ), 0 < mu →
      ∀ (ℓ : ℕ), 0 < ℓ → ℓ ≤ n →
        ∀ (Ω : Type*) [MeasurableSpace Ω] (prob : MeasureTheory.Measure Ω),
          ∀ (T : Fin ℓ → Ω → ℝ),
            (∀ i, Measurable (T i)) →
            (∀ i, ∀ᵐ x ∂prob, 1 / (ℓ : ℝ) ≤ T i x) →
            (∀ i, prob {x | T i x ≤ (1 / (ℓ : ℝ))} = 0) →
            (∀ x, ∃ i : Fin ℓ, ∀ j : Fin ℓ, T i x ≤ T j x) →
            (∃ R : Ω → ℝ, ∀ x, (1 / (ℓ : ℝ)) ≤ R x ∧ R x ≤ ⨆ i : Fin ℓ, T i x) →
            ∀ R : Ω → ℝ,
              (∀ x, (1 / (ℓ : ℝ)) ≤ R x ∧ R x ≤ ⨆ i : Fin ℓ, T i x) →
              (1 / (n : ℝ)) ≤ ∫ x, R x ∂prob

end Audit.A3608s1
