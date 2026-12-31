import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10234s38

open MeasureTheory
open scoped BigOperators

noncomputable def sampleMean {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ k : Fin n, x k

noncomputable def sampleCovariance {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  (1 / (n : ℝ)) *
    ∑ k : Fin n, (x k - sampleMean x) * (y k - sampleMean y)

noncomputable def sampleCorrelation {n : ℕ} (x y : Fin n → ℝ) : ℝ :=
  if 0 < sampleCovariance x x * sampleCovariance y y then
    sampleCovariance x y /
      Real.sqrt (sampleCovariance x x * sampleCovariance y y)
  else 0

noncomputable def squaredDistance {n : ℕ} (x : Fin n → ℝ)
    (k l : Fin n) : ℝ :=
  (x k - x l) ^ 2

noncomputable def squaredDistanceRowMean {n : ℕ} (x : Fin n → ℝ)
    (k : Fin n) : ℝ :=
  (1 / (n : ℝ)) * ∑ l : Fin n, squaredDistance x k l

noncomputable def squaredDistanceColMean {n : ℕ} (x : Fin n → ℝ)
    (l : Fin n) : ℝ :=
  (1 / (n : ℝ)) * ∑ k : Fin n, squaredDistance x k l

noncomputable def squaredDistanceGrandMean {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (1 / (n : ℝ) ^ 2) *
    ∑ k : Fin n, ∑ l : Fin n, squaredDistance x k l

noncomputable def doubleCenteredSquaredDistance {n : ℕ} (x : Fin n → ℝ)
    (k l : Fin n) : ℝ :=
  squaredDistance x k l -
    squaredDistanceRowMean x k -
    squaredDistanceColMean x l +
    squaredDistanceGrandMean x

noncomputable def empiricalDistanceCovSqExp2 {n : ℕ}
    (x y : Fin n → ℝ) : ℝ :=
  (1 / (n : ℝ) ^ 2) *
    ∑ k : Fin n, ∑ l : Fin n,
      doubleCenteredSquaredDistance x k l *
        doubleCenteredSquaredDistance y k l

noncomputable def empiricalDistanceVarSqExp2 {n : ℕ}
    (x : Fin n → ℝ) : ℝ :=
  empiricalDistanceCovSqExp2 x x

noncomputable def empiricalDistanceCovExp2 {n : ℕ}
    (x y : Fin n → ℝ) : ℝ :=
  Real.sqrt (empiricalDistanceCovSqExp2 x y)

noncomputable def empiricalDistanceCorrExp2 {n : ℕ}
    (x y : Fin n → ℝ) : ℝ :=
  if 0 < empiricalDistanceVarSqExp2 x * empiricalDistanceVarSqExp2 y then
    Real.sqrt
      (empiricalDistanceCovSqExp2 x y /
        Real.sqrt
          (empiricalDistanceVarSqExp2 x * empiricalDistanceVarSqExp2 y))
  else 0

noncomputable def populationMean {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → ℝ) : ℝ :=
  ∫ ω, X ω ∂μ

noncomputable def populationCovariance {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X Y : Ω → ℝ) : ℝ :=
  ∫ ω, (X ω - populationMean μ X) * (Y ω - populationMean μ Y) ∂μ

noncomputable def populationVariance {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Ω → ℝ) : ℝ :=
  populationCovariance μ X X

noncomputable def populationCorrelation {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X Y : Ω → ℝ) : ℝ :=
  if 0 < populationVariance μ X * populationVariance μ Y then
    populationCovariance μ X Y /
      Real.sqrt (populationVariance μ X * populationVariance μ Y)
  else 0

noncomputable def populationDistanceCovSqExp2 {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) (X Y : Ω → ℝ) : ℝ :=
  4 * (populationCovariance μ X Y) ^ 2

noncomputable def populationDistanceVarSqExp2 {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℝ) : ℝ :=
  populationDistanceCovSqExp2 μ X X

noncomputable def populationDistanceCorrExp2 {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) (X Y : Ω → ℝ) : ℝ :=
  if 0 < populationDistanceVarSqExp2 μ X *
      populationDistanceVarSqExp2 μ Y then
    Real.sqrt
      (populationDistanceCovSqExp2 μ X Y /
        Real.sqrt
          (populationDistanceVarSqExp2 μ X *
            populationDistanceVarSqExp2 μ Y))
  else 0

def claim_1 : Prop :=
  ∀ (n : ℕ) (_ : 0 < n) (Ω : Type*) [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X Y : Ω → ℝ),
      Integrable (fun ω => (X ω) ^ 2) μ →
      Integrable (fun ω => (Y ω) ^ 2) μ →
      (populationDistanceCorrExp2 μ X Y =
          |populationCorrelation μ X Y|) ∧
      (∀ x y : Fin n → ℝ,
        (empiricalDistanceCorrExp2 x y = |sampleCorrelation x y|) ∧
        (empiricalDistanceCovExp2 x y =
          2 * |sampleCovariance x y|))

end Audit.A10234s38
