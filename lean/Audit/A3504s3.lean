import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3504s3

open MeasureTheory ProbabilityTheory Set Finset

noncomputable def bitFlip {Ω : Type*} (P : Ω → Fin 2) : Ω → Fin 2 :=
  fun ω => if P ω = 0 then 1 else 0

noncomputable def condProbPred {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (P A Y : Ω → Fin 2) (h a y : Fin 2) : ℝ :=
  (μ {ω | P ω = h ∧ A ω = a ∧ Y ω = y} /
    μ {ω | A ω = a ∧ Y ω = y}).toReal

noncomputable def gammaVec {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A Y P : Ω → Fin 2) (a : Fin 2) : ℝ × ℝ :=
  (condProbPred μ P A Y 1 a 0, condProbPred μ P A Y 1 a 1)

noncomputable def polytopePa {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A Y Yhat : Ω → Fin 2) (a : Fin 2) : Set (ℝ × ℝ) :=
  convexHull ℝ {(0, 0), gammaVec μ A Y Yhat a,
    gammaVec μ A Y (bitFlip Yhat) a, (1, 1)}

noncomputable def jointProb {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Yhat A Y : Ω → Fin 2) (h a y : Fin 2) : ℝ :=
  (μ {ω | Yhat ω = h ∧ A ω = a ∧ Y ω = y}).toReal

noncomputable def gammaOfT {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A Y Yhat : Ω → Fin 2) (t : Fin 2 → Fin 2 → ℝ) (a : Fin 2) : ℝ × ℝ :=
  (∑ h : Fin 2, condProbPred μ Yhat A Y h a 0 * t h a,
   ∑ h : Fin 2, condProbPred μ Yhat A Y h a 1 * t h a)

noncomputable def expectedLossOfT {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Yhat A Y : Ω → Fin 2) (ℓ : Fin 2 → Fin 2 → ℝ)
    (t : Fin 2 → Fin 2 → ℝ) : ℝ :=
  ∑ h : Fin 2, ∑ a : Fin 2, ∑ y : Fin 2,
    jointProb μ Yhat A Y h a y *
      (t h a * ℓ 1 y + (1 - t h a) * ℓ 0 y)

noncomputable def coeffOf {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Yhat A Y : Ω → Fin 2) (ℓ : Fin 2 → Fin 2 → ℝ)
    (h a : Fin 2) : ℝ :=
  ∑ y : Fin 2, jointProb μ Yhat A Y h a y * (ℓ 1 y - ℓ 0 y)

noncomputable def constOf {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Yhat A Y : Ω → Fin 2) (ℓ : Fin 2 → Fin 2 → ℝ) : ℝ :=
  ∑ h : Fin 2, ∑ a : Fin 2, ∑ y : Fin 2,
    jointProb μ Yhat A Y h a y * ℓ 0 y

def feasibleT {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Yhat A Y : Ω → Fin 2) (t : Fin 2 → Fin 2 → ℝ) : Prop :=
  (∀ h a, 0 ≤ t h a ∧ t h a ≤ 1) ∧
  (∀ a, gammaOfT μ A Y Yhat t a ∈ polytopePa μ A Y Yhat a) ∧
  gammaOfT μ A Y Yhat t 0 = gammaOfT μ A Y Yhat t 1

def isSolutionT {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Yhat A Y : Ω → Fin 2) (ℓ : Fin 2 → Fin 2 → ℝ)
    (t : Fin 2 → Fin 2 → ℝ) : Prop :=
  feasibleT μ Yhat A Y t ∧
  ∀ s, feasibleT μ Yhat A Y s →
    expectedLossOfT μ Yhat A Y ℓ t ≤ expectedLossOfT μ Yhat A Y ℓ s

noncomputable def derivedPredictor {Ω : Type*} (Yhat A : Ω → Fin 2)
    (t : Fin 2 → Fin 2 → ℝ) : Ω × ℝ → Fin 2 :=
  fun p => if p.2 < t (Yhat p.1) (A p.1) then 1 else 0

def claim_1 : Prop :=
  ∀ {Ω ι : Type*} [MeasurableSpace Ω] [MeasurableSpace ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ι) (A Y Yhat : Ω → Fin 2)
    (hX : Measurable X) (hA : Measurable A)
    (hY : Measurable Y) (hYhat : Measurable Yhat)
    (ℓ : Fin 2 → Fin 2 → ℝ),
    (∀ h a, coeffOf μ Yhat A Y ℓ h a =
      ∑ y : Fin 2, jointProb μ Yhat A Y h a y * (ℓ 1 y - ℓ 0 y)) ∧
    (∀ t : Fin 2 → Fin 2 → ℝ,
      expectedLossOfT μ Yhat A Y ℓ t =
      (∑ h : Fin 2, ∑ a : Fin 2, coeffOf μ Yhat A Y ℓ h a * t h a) +
        constOf μ Yhat A Y ℓ) ∧
    (∀ t : Fin 2 → Fin 2 → ℝ, ∀ a,
      (gammaOfT μ A Y Yhat t a).1 =
        ∑ h : Fin 2, condProbPred μ Yhat A Y h a 0 * t h a) ∧
    (∀ t : Fin 2 → Fin 2 → ℝ, ∀ a,
      (gammaOfT μ A Y Yhat t a).2 =
        ∑ h : Fin 2, condProbPred μ Yhat A Y h a 1 * t h a) ∧
    Fintype.card (Fin 2 × Fin 2) = 4 ∧
    (∃ t, isSolutionT μ Yhat A Y ℓ t ∧
      (∀ s, feasibleT μ Yhat A Y s →
        expectedLossOfT μ Yhat A Y ℓ t ≤ expectedLossOfT μ Yhat A Y ℓ s) ∧
      gammaOfT μ A Y Yhat t 0 = gammaOfT μ A Y Yhat t 1 ∧
      (∀ a, gammaOfT μ A Y Yhat t a ∈ polytopePa μ A Y Yhat a) ∧
      (∀ p : Ω × ℝ, derivedPredictor Yhat A t p =
        if p.2 < t (Yhat p.1) (A p.1) then 1 else 0) ∧
      gammaVec (μ.prod (volume.restrict (Set.Icc (0 : ℝ) 1)))
        (fun p => A p.1) (fun p => Y p.1) (derivedPredictor Yhat A t) 0 =
      gammaVec (μ.prod (volume.restrict (Set.Icc (0 : ℝ) 1)))
        (fun p => A p.1) (fun p => Y p.1) (derivedPredictor Yhat A t) 1 ∧
      (∫ p : Ω × ℝ, ℓ (derivedPredictor Yhat A t p) (Y p.1)
        ∂(μ.prod (volume.restrict (Set.Icc (0 : ℝ) 1)))) =
        expectedLossOfT μ Yhat A Y ℓ t) ∧
    (∀ t, isSolutionT μ Yhat A Y ℓ t →
      gammaOfT μ A Y Yhat t 0 = gammaOfT μ A Y Yhat t 1 ∧
      (∀ s, feasibleT μ Yhat A Y s →
        expectedLossOfT μ Yhat A Y ℓ t ≤ expectedLossOfT μ Yhat A Y ℓ s))

end Audit.A3504s3
