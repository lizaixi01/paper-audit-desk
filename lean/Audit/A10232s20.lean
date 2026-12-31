import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10232s20

noncomputable def squaredNorm {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ :=
  ∑ i, (v i) ^ 2

noncomputable def vectorErrorSq {ι : Type*} [Fintype ι] (u v : ι → ℝ) : ℝ :=
  ∑ i, (u i - v i) ^ 2

noncomputable def restrictedMatrix (n p : ℕ)
    (X : Matrix (Fin n) (Fin p) ℝ) (I : Finset (Fin p)) :
    Matrix (Fin n) {j : Fin p // j ∈ I} ℝ :=
  fun i j => X i j.1

noncomputable def restrictedIsometryConstant (n p : ℕ)
    (X : Matrix (Fin n) (Fin p) ℝ) (k : ℕ) : ℝ :=
  sInf {δ : ℝ |
    ∀ (T : Finset (Fin p)), T.card ≤ k →
      ∀ c : {j : Fin p // j ∈ T} → ℝ,
        (1 - δ) * squaredNorm c ≤
            squaredNorm (Matrix.mulVec (restrictedMatrix n p X T) c) ∧
          squaredNorm (Matrix.mulVec (restrictedMatrix n p X T) c) ≤
            (1 + δ) * squaredNorm c}

noncomputable def noiseMeasure (n : ℕ) (σ : ℝ) : MeasureTheory.Measure (Fin n → ℝ) :=
  MeasureTheory.Measure.pi
    (fun _ : Fin n =>
      ProbabilityTheory.gaussianReal (0 : ℝ) (Real.toNNReal (σ ^ 2)))

noncomputable def leastSquaresCoefficient (n p : ℕ)
    (X : Matrix (Fin n) (Fin p) ℝ) (β : Fin p → ℝ)
    (I : Finset (Fin p)) (z : Fin n → ℝ) :
    {j : Fin p // j ∈ I} → ℝ :=
  let XI : Matrix (Fin n) {j : Fin p // j ∈ I} ℝ := restrictedMatrix n p X I
  let yvec : Fin n → ℝ := Matrix.mulVec X β + z
  Matrix.mulVec ((Matrix.transpose XI * XI)⁻¹)
    (Matrix.mulVec (Matrix.transpose XI) yvec)

noncomputable def leastSquaresEstimator (n p : ℕ)
    (X : Matrix (Fin n) (Fin p) ℝ) (β : Fin p → ℝ)
    (I : Finset (Fin p)) (z : Fin n → ℝ) : Fin p → ℝ :=
  let c := leastSquaresCoefficient n p X β I z
  fun j => if h : j ∈ I then c ⟨j, h⟩ else 0

noncomputable def truncateVector (p : ℕ) (β : Fin p → ℝ)
    (I : Finset (Fin p)) : Fin p → ℝ :=
  fun j => if j ∈ I then β j else 0

noncomputable def subsetRisk (n p : ℕ)
    (X : Matrix (Fin n) (Fin p) ℝ) (β : Fin p → ℝ)
    (σ : ℝ) (I : Finset (Fin p)) : ℝ :=
  ∫ z : Fin n → ℝ,
    vectorErrorSq (leastSquaresEstimator n p X β I z) β
    ∂noiseMeasure n σ

noncomputable def optimalSubset (n p : ℕ)
    (X : Matrix (Fin n) (Fin p) ℝ) (β : Fin p → ℝ) (σ : ℝ) :
    Finset (Fin p) :=
  if h : ∃ I : Finset (Fin p),
      ∀ J : Finset (Fin p),
        subsetRisk n p X β σ I ≤ subsetRisk n p X β σ J
  then Classical.choose h
  else ∅

noncomputable def idealEstimator (n p : ℕ)
    (X : Matrix (Fin n) (Fin p) ℝ) (β : Fin p → ℝ)
    (σ : ℝ) (z : Fin n → ℝ) : Fin p → ℝ :=
  leastSquaresEstimator n p X β (optimalSubset n p X β σ) z

noncomputable def idealRisk (n p : ℕ)
    (X : Matrix (Fin n) (Fin p) ℝ) (β : Fin p → ℝ) (σ : ℝ) : ℝ :=
  ∫ z : Fin n → ℝ,
    vectorErrorSq (idealEstimator n p X β σ z) β
    ∂noiseMeasure n σ

def subsetProxy (p : ℕ) (β : Fin p → ℝ) (σ : ℝ)
    (I : Finset (Fin p)) : ℝ :=
  (∑ i : Fin p, if i ∈ I then 0 else (β i) ^ 2) +
    (I.card : ℝ) * σ ^ 2

noncomputable def idealProxyMin (p : ℕ) (β : Fin p → ℝ) (σ : ℝ) : ℝ :=
  sInf {x : ℝ | ∃ I : Finset (Fin p), x = subsetProxy p β σ I}

def claim_1 : Prop :=
  ∀ (n p S : ℕ)
    (X : Matrix (Fin n) (Fin p) ℝ)
    (β : Fin p → ℝ)
    (σ : ℝ),
    0 < σ →
    (∀ j : Fin p, (∑ i : Fin n, (X i j) ^ 2) = 1) →
    restrictedIsometryConstant n p X S < 1 →
    (∀ I : Finset (Fin p), I.card ≤ S →
      (∫ z : Fin n → ℝ,
        vectorErrorSq (leastSquaresEstimator n p X β I z)
          (truncateVector p β I)
        ∂noiseMeasure n σ) ≥
        ((I.card : ℝ) * σ ^ 2) /
          (1 + restrictedIsometryConstant n p X I.card)) ∧
    (∀ I : Finset (Fin p), I.card ≤ S →
      subsetRisk n p X β σ I ≥
        (1 / 2 : ℝ) * subsetProxy p β σ I) ∧
    idealRisk n p X β σ ≥
      (1 / 2 : ℝ) * idealProxyMin p β σ ∧
    (1 / 2 : ℝ) * idealProxyMin p β σ =
      (1 / 2 : ℝ) * ∑ i : Fin p, min ((β i) ^ 2) (σ ^ 2)

end Audit.A10232s20
