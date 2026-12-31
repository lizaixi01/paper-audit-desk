import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10236s57

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable def cmean {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → ℝ) : ℝ :=
  ∫ ω, X ω ∂μ

noncomputable def ccov {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (X Y : Ω → ℝ) : ℝ :=
  ∫ ω, (X ω - cmean μ X) * (Y ω - cmean μ Y) ∂μ

noncomputable def cvar {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → ℝ) : ℝ :=
  ccov μ X X

noncomputable def ccorr {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (X Y : Ω → ℝ) : ℝ :=
  ccov μ X Y / Real.sqrt (cvar μ X * cvar μ Y)

def independentLaw {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (X Y : Ω → ℝ) : Prop :=
  Measure.map (fun ω => (X ω, Y ω)) μ =
    (Measure.map X μ).prod (Measure.map Y μ)

noncomputable def standardNormalLaw {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → ℝ) : Prop :=
  Measure.map X μ = ProbabilityTheory.gaussianReal 0 (1 : NNReal)

noncomputable def centeredGaussianFamily {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℕ → Ω → ℝ) (p : ℕ) : Prop :=
  ∀ a : ℕ → ℝ,
    Measure.map
        (fun ω => ∑ i ∈ Finset.Icc 1 p, a i * X i ω) μ =
      ProbabilityTheory.gaussianReal 0
        (Real.toNNReal
          (∑ i ∈ Finset.Icc 1 p,
            ∑ j ∈ Finset.Icc 1 p,
              a i * a j * ccov μ (X i) (X j)))

def claim_1 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω),
    IsProbabilityMeasure μ →
    ∀ (p : ℕ) (X : ℕ → Ω → ℝ) (ε : Ω → ℝ) (ρ : ℝ),
      (p = 100 ∨ p = 1000) →
      ρ = (1 / 2 : ℝ) →
      (∀ i, 1 ≤ i → i ≤ p → standardNormalLaw μ (X i)) →
      standardNormalLaw μ ε →
      (∀ i, 1 ≤ i → i ≤ p → independentLaw μ ε (X i)) →
      centeredGaussianFamily μ X p →
      (∀ i j,
        1 ≤ i → i ≤ p → 1 ≤ j → j ≤ p → i ≠ j →
        i ≠ 4 → j ≠ 4 → i ≠ 5 → j ≠ 5 →
        ccov μ (X i) (X j) = ρ) →
      (∀ j,
        1 ≤ j → j ≤ p → j ≠ 4 → j ≠ 5 →
        ccov μ (X 4) (X j) = Real.sqrt ρ) →
      (∀ j,
        1 ≤ j → j ≤ p → j ≠ 5 →
        ccov μ (X 5) (X j) = 0) →
      let Y : Ω → ℝ := fun ω =>
        5 * X 1 ω + 5 * X 2 ω + 5 * X 3 ω -
          15 * Real.sqrt ρ * X 4 ω + X 5 ω + ε ω;
      ccov μ (X 4) Y = 0 ∧
      cvar μ (X 5) / cvar μ Y = cvar μ ε / cvar μ Y ∧
      (∀ i, 6 ≤ i → i ≤ p →
        |ccorr μ (X 5) Y| < |ccorr μ (X i) Y|)

end Audit.A10236s57
