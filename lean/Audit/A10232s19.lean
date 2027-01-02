import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A10232s19

def l2sq {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ :=
  Finset.univ.sum (fun i => (v i) ^ 2)

def extendVec {p : ℕ} (I : Finset (Fin p))
    (v : {j : Fin p // j ∈ I} → ℝ) : Fin p → ℝ :=
  fun j => if h : j ∈ I then v ⟨j, h⟩ else 0

def truncVec {p : ℕ} (I : Finset (Fin p))
    (v : Fin p → ℝ) : Fin p → ℝ :=
  fun j => if j ∈ I then v j else 0

def colSubmatrix {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (I : Finset (Fin p)) :
    Matrix (Fin n) {j : Fin p // j ∈ I} ℝ :=
  X.submatrix (fun i => i) (fun j => j.val)

def gram {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (I : Finset (Fin p)) :
    Matrix {j : Fin p // j ∈ I} {j : Fin p // j ∈ I} ℝ :=
  (colSubmatrix X I).transpose * colSubmatrix X I

noncomputable def betaHatSubset {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (I : Finset (Fin p)) : Fin p → ℝ :=
  extendVec I ((gram X I)⁻¹.mulVec ((colSubmatrix X I).transpose.mulVec y))

noncomputable def gaussianVector (n : ℕ) (σ : ℝ) :
    MeasureTheory.Measure (Fin n → ℝ) :=
  MeasureTheory.Measure.pi
    (fun _ : Fin n =>
      ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩)

def claim_1 : Prop :=
  ∀ (n p : ℕ), 0 < n → 0 < p →
  ∀ (σ : ℝ), 0 ≤ σ →
  ∀ (X : Matrix (Fin n) (Fin p) ℝ),
    (∀ j : Fin p, l2sq (fun i : Fin n => X i j) = 1) →
  ∀ (β : Fin p → ℝ),
  ∀ (I : Finset (Fin p)), (gram X I).det ≠ 0 →
    (∀ z : Fin n → ℝ,
      l2sq (betaHatSubset X (X.mulVec β + z) I - β) =
        l2sq (betaHatSubset X (X.mulVec β + z) I - truncVec I β) +
        l2sq (truncVec I β - β) ∧
      betaHatSubset X (X.mulVec β + z) I - truncVec I β =
        extendVec I
          ((gram X I)⁻¹.mulVec
              ((colSubmatrix X I).transpose.mulVec
                (X.mulVec (truncVec (Finset.univ \ I) β))) +
            (gram X I)⁻¹.mulVec ((colSubmatrix X I).transpose.mulVec z))) ∧
    MeasureTheory.integral (gaussianVector n σ)
        (fun z : Fin n → ℝ =>
          l2sq (betaHatSubset X (X.mulVec β + z) I - truncVec I β)) =
      l2sq ((gram X I)⁻¹.mulVec
        ((colSubmatrix X I).transpose.mulVec
          (X.mulVec (truncVec (Finset.univ \ I) β)))) +
      σ ^ 2 * Matrix.trace ((gram X I)⁻¹)

end Audit.A10232s19
