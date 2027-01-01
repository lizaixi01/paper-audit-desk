import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10232s15

def l2Sq {α : Type*} [Fintype α] (v : α → ℝ) : ℝ :=
  Finset.sum Finset.univ (fun i => v i ^ 2)

def subMatrix {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (T : Finset (Fin p)) : Matrix (Fin n) {j : Fin p // j ∈ T} ℝ :=
  fun i j => X i j.1

def extendVec {p : ℕ} (T : Finset (Fin p))
    (v : {j : Fin p // j ∈ T} → ℝ) : Fin p → ℝ :=
  fun i => if h : i ∈ T then v ⟨i, h⟩ else 0

def RestrictedIsometryBound {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (S : ℕ) (δ : ℝ) : Prop :=
  ∀ (T : Finset (Fin p)) (c : {j : Fin p // j ∈ T} → ℝ),
    T.card ≤ S →
      (1 - δ) * l2Sq c ≤
          l2Sq (Matrix.mulVec (subMatrix X T) c) ∧
        l2Sq (Matrix.mulVec (subMatrix X T) c) ≤
          (1 + δ) * l2Sq c

noncomputable def restrictedIsometryConstant {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (S : ℕ) : ℝ :=
  sInf {δ : ℝ | 0 ≤ δ ∧ RestrictedIsometryBound X S δ}

noncomputable def standardNoiseMeasure (n : ℕ) (σ : ℝ) :
    MeasureTheory.Measure (Fin n → ℝ) :=
  MeasureTheory.Measure.pi
    (fun _ : Fin n =>
      ProbabilityTheory.gaussianReal 0 (Real.toNNReal (σ ^ 2)))

def gramMatrix {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (T : Finset (Fin p)) :
    Matrix {j : Fin p // j ∈ T} {j : Fin p // j ∈ T} ℝ :=
  Matrix.transpose (subMatrix X T) * subMatrix X T

noncomputable def gramInv {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (T : Finset (Fin p)) :
    Matrix {j : Fin p // j ∈ T} {j : Fin p // j ∈ T} ℝ :=
  Inv.inv (gramMatrix X T)

noncomputable def oracleCoeff {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (T : Finset (Fin p)) (y : Fin n → ℝ) :
    {j : Fin p // j ∈ T} → ℝ :=
  Matrix.mulVec (gramInv X T)
    (Matrix.mulVec (Matrix.transpose (subMatrix X T)) y)

noncomputable def oracleEstimator {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (T : Finset (Fin p))
    (y : Fin n → ℝ) : Fin p → ℝ :=
  extendVec T (oracleCoeff X T y)

def modelY {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (β : Fin p → ℝ) (z : Fin n → ℝ) : Fin n → ℝ :=
  fun i => Matrix.mulVec X β i + z i

noncomputable def oracleRisk (n p : ℕ) (σ : ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (β : Fin p → ℝ)
    (T : Finset (Fin p)) : ℝ :=
  MeasureTheory.integral (standardNoiseMeasure n σ)
    (fun z : Fin n → ℝ =>
      l2Sq (fun i : Fin p =>
        oracleEstimator X T (modelY X β z) i - β i))

def claim_1 : Prop :=
  ∀ (n p S : ℕ) (σ : ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) (β : Fin p → ℝ)
    (T0 : Finset (Fin p)),
    (∀ j : Fin p,
      Finset.sum Finset.univ (fun i : Fin n => X i j ^ 2) = 1) →
    (∀ i : Fin p, i ∈ T0 ↔ β i ≠ 0) →
    T0.card = S →
    restrictedIsometryConstant X S < 1 →
    (∀ z : Fin n → ℝ,
      oracleEstimator X T0 (modelY X β z) =
        (fun i : Fin p =>
          β i +
            extendVec T0
              (Matrix.mulVec (gramInv X T0)
                (Matrix.mulVec
                  (Matrix.transpose (subMatrix X T0)) z)) i)) ∧
    oracleRisk n p σ X β T0 =
      σ ^ 2 * Matrix.trace (gramInv X T0) ∧
    oracleRisk n p σ X β T0 ≥
      (1 / (1 + restrictedIsometryConstant X S)) *
        (S : ℝ) * σ ^ 2

end Audit.A10232s15
