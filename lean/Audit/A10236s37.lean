import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10236s37

open scoped BigOperators
open scoped Classical

noncomputable def featureMean (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, x i) / (n : ℝ)

noncomputable def centeredFeature (n : ℕ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  x i - featureMean n x

noncomputable def sampleSD (n : ℕ) (x : Fin n → ℝ) : ℝ :=
  Real.sqrt
    ((∑ i : Fin n, (centeredFeature n x i) ^ 2) / ((n : ℝ) - 1))

noncomputable def normalizedFeature (n : ℕ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  centeredFeature n x i / sampleSD n x

noncomputable def classCount (n : ℕ) (y : Fin n → ℝ) (a : ℝ) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => y i = a)).card

noncomputable def classMean
    (n p : ℕ) (X : Fin n → Fin p → ℝ) (y : Fin n → ℝ)
    (a : ℝ) (j : Fin p) : ℝ :=
  (∑ i ∈ Finset.univ.filter (fun i : Fin n => y i = a),
      centeredFeature n (fun k : Fin n => X k j) i)
    / (classCount n y a : ℝ)

noncomputable def omegaRegressionComponent
    (n p : ℕ) (X : Fin n → Fin p → ℝ) (y : Fin n → ℝ) (j : Fin p) : ℝ :=
  ∑ i : Fin n,
    normalizedFeature n (fun k : Fin n => X k j) i * y i

noncomputable def omegaClassSumComponent
    (n p : ℕ) (X : Fin n → Fin p → ℝ) (y : Fin n → ℝ) (j : Fin p) : ℝ :=
  (∑ i ∈ Finset.univ.filter (fun i : Fin n => y i = 1),
      normalizedFeature n (fun k : Fin n => X k j) i)
    - (∑ i ∈ Finset.univ.filter (fun i : Fin n => y i = -1),
      normalizedFeature n (fun k : Fin n => X k j) i)

noncomputable def omegaClassMeanComponent
    (n p : ℕ) (X : Fin n → Fin p → ℝ) (y : Fin n → ℝ) (j : Fin p) : ℝ :=
  (((classCount n y 1 : ℝ) * classMean n p X y 1 j
      - (classCount n y (-1) : ℝ) * classMean n p X y (-1) j)
    / sampleSD n (fun i : Fin n => X i j))

def claim_1 : Prop :=
  ∀ (n p : ℕ) (X : Fin n → Fin p → ℝ) (y : Fin n → ℝ),
    2 ≤ n →
    0 < p →
    (∀ i : Fin n, y i = 1 ∨ y i = -1) →
    0 < classCount n y 1 →
    0 < classCount n y (-1) →
    (∀ j : Fin p, 0 < sampleSD n (fun i : Fin n => X i j)) →
    ∀ j : Fin p,
      omegaRegressionComponent n p X y j = omegaClassSumComponent n p X y j ∧
      omegaClassSumComponent n p X y j = omegaClassMeanComponent n p X y j

end Audit.A10236s37
