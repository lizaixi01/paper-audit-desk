import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10236s8

noncomputable def stdNormal : MeasureTheory.Measure ℝ :=
  MeasureTheory.Measure.withDensity MeasureTheory.volume (fun x : ℝ =>
    ENNReal.ofReal (Real.exp (-(x ^ 2) / 2) / Real.sqrt (2 * Real.pi)))

noncomputable def chiSqOne : MeasureTheory.Measure ℝ :=
  MeasureTheory.Measure.map (fun x : ℝ => x ^ 2) stdNormal

def MutuallyIndep {Ω : Type} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) {n : ℕ} (ξ : Fin n → Ω → ℝ) : Prop :=
  ∀ S : Fin n → Set ℝ, (∀ i : Fin n, MeasurableSet (S i)) →
    P (⋂ i : Fin n, ξ i ⁻¹' S i) = ∏ i : Fin n, P (ξ i ⁻¹' S i)

noncomputable def modDevA (ε : ℝ) : ℝ :=
  (ε - Real.log (1 + ε)) / 2

noncomputable def modDevB (ε : ℝ) : ℝ :=
  (-ε - Real.log (1 - ε)) / 2

def claim_1 : Prop :=
  ∀ (n : ℕ), 0 < n →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
      [MeasureTheory.IsProbabilityMeasure P] (ξ : Fin n → Ω → ℝ),
      (∀ i : Fin n, Measurable (ξ i)) →
      MutuallyIndep P ξ →
      (∀ i : Fin n, MeasureTheory.Measure.map (ξ i) P = chiSqOne) →
      (∀ ε : ℝ, 0 < ε →
        0 < modDevA ε ∧
        ENNReal.toReal (P {ω : Ω | (n : ℝ)⁻¹ * (∑ i : Fin n, ξ i ω) > 1 + ε}) ≤
          Real.exp (-(modDevA ε * (n : ℝ)))) ∧
      (∀ ε : ℝ, 0 < ε → ε < 1 →
        0 < modDevB ε ∧
        ENNReal.toReal (P {ω : Ω | (n : ℝ)⁻¹ * (∑ i : Fin n, ξ i ω) < 1 - ε}) ≤
          Real.exp (-(modDevB ε * (n : ℝ))))

end Audit.A10236s8
