import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10234s27

open MeasureTheory

noncomputable def characteristicFun {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    (μ : MeasureTheory.Measure Ω)
    (X : Ω → EuclideanSpace ℝ (Fin p))
    (t : EuclideanSpace ℝ (Fin p)) : ℂ :=
  ∫ ω, Complex.exp (Complex.I * (((inner ℝ t (X ω)) : ℝ) : ℂ)) ∂ μ

noncomputable def jointCharacteristicFun {Ω : Type*} [MeasurableSpace Ω] {p q : ℕ}
    (μ : MeasureTheory.Measure Ω)
    (X : Ω → EuclideanSpace ℝ (Fin p))
    (Y : Ω → EuclideanSpace ℝ (Fin q))
    (t : EuclideanSpace ℝ (Fin p))
    (s : EuclideanSpace ℝ (Fin q)) : ℂ :=
  ∫ ω, Complex.exp (Complex.I * (((inner ℝ t (X ω) + inner ℝ s (Y ω)) : ℝ) : ℂ)) ∂ μ

noncomputable def centeredX {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    (μ : MeasureTheory.Measure Ω)
    (X : Ω → EuclideanSpace ℝ (Fin p))
    (t : EuclideanSpace ℝ (Fin p)) (ω : Ω) : ℂ :=
  Complex.exp (Complex.I * (((inner ℝ t (X ω)) : ℝ) : ℂ)) -
    characteristicFun μ X t

noncomputable def centeredY {Ω : Type*} [MeasurableSpace Ω] {q : ℕ}
    (μ : MeasureTheory.Measure Ω)
    (Y : Ω → EuclideanSpace ℝ (Fin q))
    (s : EuclideanSpace ℝ (Fin q)) (ω : Ω) : ℂ :=
  Complex.exp (Complex.I * (((inner ℝ s (Y ω)) : ℝ) : ℂ)) -
    characteristicFun μ Y s

def finiteFirstMoments {Ω : Type*} [MeasurableSpace Ω] {p q : ℕ}
    (μ : MeasureTheory.Measure Ω)
    (X : Ω → EuclideanSpace ℝ (Fin p))
    (Y : Ω → EuclideanSpace ℝ (Fin q)) : Prop :=
  MeasureTheory.Integrable (fun ω => ‖X ω‖) μ ∧
  MeasureTheory.Integrable (fun ω => ‖Y ω‖) μ

def claim_1 : Prop :=
  ∀ {Ω : Type*} [MeasurableSpace Ω],
    ∀ (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ],
    ∀ (p q : ℕ), 0 < p → 0 < q →
    ∀ (X : Ω → EuclideanSpace ℝ (Fin p))
      (Y : Ω → EuclideanSpace ℝ (Fin q)),
      Measurable X → Measurable Y →
      finiteFirstMoments μ X Y →
      ∀ (t : EuclideanSpace ℝ (Fin p))
        (s : EuclideanSpace ℝ (Fin q)),
        (‖jointCharacteristicFun μ X Y t s -
              characteristicFun μ X t * characteristicFun μ Y s‖ ^ 2 =
            ‖∫ ω, centeredX μ X t ω * centeredY μ Y s ω ∂ μ‖ ^ 2) ∧
        (‖∫ ω, centeredX μ X t ω * centeredY μ Y s ω ∂ μ‖ ^ 2 ≤
            (∫ ω, ‖centeredX μ X t ω‖ * ‖centeredY μ Y s ω‖ ∂ μ) ^ 2) ∧
        ((∫ ω, ‖centeredX μ X t ω‖ * ‖centeredY μ Y s ω‖ ∂ μ) ^ 2 ≤
            ∫ ω, (‖centeredX μ X t ω‖ ^ 2) * (‖centeredY μ Y s ω‖ ^ 2) ∂ μ) ∧
        ((∫ ω, (‖centeredX μ X t ω‖ ^ 2) * (‖centeredY μ Y s ω‖ ^ 2) ∂ μ) =
            (1 - ‖characteristicFun μ X t‖ ^ 2) *
              (1 - ‖characteristicFun μ Y s‖ ^ 2))

end Audit.A10234s27
