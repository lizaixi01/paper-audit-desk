import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3629s7

def embA (k m : ℕ) : Fin k → Fin (k + m) :=
  Fin.castAdd m

def embB (k m : ℕ) : Fin m → Fin (k + m) :=
  Fin.natAdd k

def adjToL {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i => ∑ j, A i j) - A

def adjToQ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  adjToL A + Matrix.diagonal (fun i => A i i)

def IrrMat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j, Relation.ReflTransGen (fun a b => a ≠ b ∧ M a b ≠ 0) i j

noncomputable def schurRed (k m : ℕ) (M : Matrix (Fin (k + m)) (Fin (k + m)) ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  M.submatrix (embA k m) (embA k m)
    - M.submatrix (embA k m) (embB k m)
      * (M.submatrix (embB k m) (embB k m))⁻¹
      * M.submatrix (embB k m) (embA k m)

noncomputable def accompanyingMat (k m : ℕ) (M : Matrix (Fin (k + m)) (Fin (k + m)) ℝ) :
    Matrix (Fin k) (Fin m) ℝ :=
  - M.submatrix (embA k m) (embB k m)
    * (M.submatrix (embB k m) (embB k m))⁻¹

noncomputable def redAdj (k m : ℕ) (A : Matrix (Fin (k + m)) (Fin (k + m)) ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  - schurRed k m (adjToQ A)
    + Matrix.diagonal
        (fun i => ∑ j, if j ≠ i then schurRed k m (adjToQ A) i j else 0)

def interiorDiag (k m : ℕ) (A : Matrix (Fin (k + m)) (Fin (k + m)) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal (fun j => A (embB k m j) (embB k m j))

noncomputable def interiorFactor (k m : ℕ) (A : Matrix (Fin (k + m)) (Fin (k + m)) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  ((1 : Matrix (Fin m) (Fin m) ℝ)
    + interiorDiag k m A
      * ((adjToL A).submatrix (embB k m) (embB k m))⁻¹)⁻¹

noncomputable def smatMat (k m : ℕ) (A : Matrix (Fin (k + m)) (Fin (k + m)) ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  accompanyingMat k m (adjToL A)
    * interiorFactor k m A
    * interiorDiag k m A
    * (accompanyingMat k m (adjToL A)).transpose

def claim_1 : Prop :=
  ∀ (k m : ℕ) (A : Matrix (Fin (k + m)) (Fin (k + m)) ℝ),
    2 ≤ k →
    1 ≤ m →
    A.IsSymm →
    (∀ i j, 0 ≤ A i j) →
    IrrMat A →
    adjToQ A = adjToL A + Matrix.diagonal (fun i => A i i) ∧
    IrrMat (schurRed k m (adjToQ A)) ∧
    (∀ i j,
      schurRed k m (adjToQ A) i j
        ≤ (adjToQ A).submatrix (embA k m) (embA k m) i j ∧
      A.submatrix (embA k m) (embA k m) i j ≤ redAdj k m A i j) ∧
    (schurRed k m (adjToQ A)
        = schurRed k m (adjToL A)
          + Matrix.diagonal (fun i => A (embA k m i) (embA k m i))
          + smatMat k m A ∧
      (smatMat k m A).IsSymm ∧
      (∀ i j, 0 ≤ smatMat k m A i j) ∧
      ∀ i,
        redAdj k m A i i
          = A (embA k m i) (embA k m i)
            + ∑ j,
                accompanyingMat k m (adjToQ A) i j
                  * A (embB k m j) (embB k m j)) ∧
    ((∀ a b : Fin m,
        Relation.ReflTransGen
          (fun x y => x ≠ y ∧ 0 < A (embB k m x) (embB k m y)) a b) →
     (∀ i : Fin k, ∃ j : Fin m, 0 < A (embA k m i) (embB k m j)) →
     (∃ j : Fin m, 0 < A (embB k m j) (embB k m j)) →
     (∀ i j, 0 < smatMat k m A i j) ∧
     (∀ i j, 0 < accompanyingMat k m (adjToQ A) i j))

end Audit.A3629s7
