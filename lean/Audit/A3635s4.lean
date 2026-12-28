import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3635s4

open MeasureTheory

noncomputable def bitValue (b : Bool) : ℝ :=
  if b then 1 else 0

noncomputable def jointIndependentBits {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (μ : MeasureTheory.Measure Ω) (X : Fin m → Ω → ℝ) : Prop :=
  ∀ b : Fin m → Bool,
    (μ {ω : Ω | ∀ i : Fin m, X i ω = bitValue (b i)}).toReal =
      (Finset.univ : Finset (Fin m)).prod
        (fun i : Fin m => (μ {ω : Ω | X i ω = bitValue (b i)}).toReal)

noncomputable def weightedSum {m : ℕ} {Ω : Type*} (c : Fin m → ℝ)
    (X : Fin m → Ω → ℝ) (ω : Ω) : ℝ :=
  (Finset.univ : Finset (Fin m)).sum (fun i : Fin m => c i * X i ω)

noncomputable def coeffMax {m : ℕ} (hm : 0 < m) (c : Fin m → ℝ) : ℝ :=
  (Finset.univ : Finset (Fin m)).sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ c

noncomputable def weightedExpectation {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (μ : MeasureTheory.Measure Ω) (c : Fin m → ℝ)
    (X : Fin m → Ω → ℝ) : ℝ :=
  MeasureTheory.integral μ (weightedSum c X)

noncomputable def claim_1 : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω),
    MeasureTheory.IsProbabilityMeasure μ →
    ∀ (m : ℕ) (hm : 0 < m) (c : Fin m → ℝ),
      (∀ i : Fin m, 0 < c i) →
      ∀ (X : Fin m → Ω → ℝ),
      (∀ i : Fin m, Measurable (X i)) →
      (∀ i : Fin m, ∀ ω : Ω, X i ω = 0 ∨ X i ω = 1) →
      jointIndependentBits μ X →
      ∀ (t : ℝ), 0 ≤ t →
      (μ {ω : Ω |
        (|weightedSum c X ω - weightedExpectation μ c X| ≥ t)}).toReal ≤
        2 * Real.exp (-(t ^ 2) /
          (2 * coeffMax hm c *
            (weightedExpectation μ c X + t / 3)))

end Audit.A3635s4
