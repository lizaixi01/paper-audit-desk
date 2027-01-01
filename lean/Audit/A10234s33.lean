import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10234s33

noncomputable def sampleDistance {n : ℕ} (x : Fin n → ℝ) (k l : Fin n) : ℝ :=
  |x k - x l|

noncomputable def sampleRowMean {n : ℕ} (x : Fin n → ℝ) (k : Fin n) : ℝ :=
  (∑ l : Fin n, sampleDistance x k l) / (n : ℝ)

noncomputable def sampleColumnMean {n : ℕ} (x : Fin n → ℝ) (l : Fin n) : ℝ :=
  (∑ k : Fin n, sampleDistance x k l) / (n : ℝ)

noncomputable def sampleGrandMean {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (∑ k : Fin n, ∑ l : Fin n, sampleDistance x k l) / ((n : ℝ) ^ 2)

noncomputable def sampleDoubleCenter {n : ℕ} (x : Fin n → ℝ) (k l : Fin n) : ℝ :=
  sampleDistance x k l - sampleRowMean x k - sampleColumnMean x l + sampleGrandMean x

noncomputable def empiricalDistanceCovarianceSq {n : ℕ}
    (x y : Fin n → ℝ) : ℝ :=
  (∑ k : Fin n, ∑ l : Fin n,
      sampleDoubleCenter x k l * sampleDoubleCenter y k l) / ((n : ℝ) ^ 2)

noncomputable def empiricalDistanceCorrelationSq {n : ℕ}
    (x y : Fin n → ℝ) : ℝ :=
  if 0 < empiricalDistanceCovarianceSq x x *
      empiricalDistanceCovarianceSq y y then
    empiricalDistanceCovarianceSq x y /
      Real.sqrt (empiricalDistanceCovarianceSq x x *
        empiricalDistanceCovarianceSq y y)
  else
    0

noncomputable def empiricalDistanceCorrelation {n : ℕ}
    (x y : Fin n → ℝ) : ℝ :=
  Real.sqrt (empiricalDistanceCorrelationSq x y)

noncomputable def sampleMean {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, x i) / (n : ℝ)

noncomputable def sampleCovarianceSum {n : ℕ}
    (x y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (x i - sampleMean x) * (y i - sampleMean y)

noncomputable def sampleVarianceSum {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (x i - sampleMean x) ^ 2

noncomputable def sampleProductMomentCorrelation {n : ℕ}
    (x y : Fin n → ℝ) : ℝ :=
  if 0 < sampleVarianceSum x * sampleVarianceSum y then
    sampleCovarianceSum x y /
      Real.sqrt (sampleVarianceSum x * sampleVarianceSum y)
  else
    0

def claim_1 : Prop :=
  ∀ (n : ℕ), 0 < n →
    ∀ (x y : Fin n → ℝ),
      (∀ i : Fin n, x i = 0 ∨ x i = 1) →
      (∀ i : Fin n, y i = 0 ∨ y i = 1) →
      empiricalDistanceCorrelation x y =
        |sampleProductMomentCorrelation x y|

end Audit.A10234s33
