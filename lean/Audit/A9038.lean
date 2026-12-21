import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9038

def rowSpace {F : Type*} [Field F] {m : Type*} {ι : Type*} [Fintype m] [Fintype ι]
    (X : Matrix m ι F) : Submodule F (ι → F) :=
  LinearMap.range X.transpose.mulVecLin

def colSubmatrix {F : Type*} [Field F] {n : ℕ} (U : Finset (Fin n)) :
    Matrix (Fin n) (Fin U.card) F :=
  (1 : Matrix (Fin n) (Fin n) F).submatrix id (U.orderEmbOfFin rfl)

def isReduction {F : Type*} [Field F] {N n m : ℕ}
    (A : Matrix (Fin N) (Fin n) F) (y : Matrix (Fin N) (Fin m) F)
    (r : Matrix (Fin n) (Fin m) F) (U : Finset (Fin n))
    (L : Matrix (Fin n) (Fin U.card) F)
    (E : Matrix (Fin (N - A.rank)) (Fin m) F) : Prop :=
  U.card = n - A.rank ∧
  (colSubmatrix U).transpose * r = (0 : Matrix (Fin U.card) (Fin m) F) ∧
  (colSubmatrix U).transpose * L = -(1 : Matrix (Fin U.card) (Fin U.card) F) ∧
  E.rank = N - A.rank ∧
  rowSpace (Matrix.fromRows
    (Matrix.fromCols (1 + L * (colSubmatrix U).transpose) r)
    (Matrix.fromCols (0 : Matrix (Fin (N - A.rank)) (Fin n) F) E)) =
    rowSpace (Matrix.fromCols A y)

def claim_1 : Prop :=
  ∀ (F : Type*) [Field F] [Fintype F] (N n m : ℕ)
    (A : Matrix (Fin N) (Fin n) F) (y : Matrix (Fin N) (Fin m) F),
    (Matrix.fromCols A y).rank = N →
    ∃ (r : Matrix (Fin n) (Fin m) F) (U : Finset (Fin n))
      (L : Matrix (Fin n) (Fin U.card) F)
      (E : Matrix (Fin (N - A.rank)) (Fin m) F),
      isReduction A y r U L E

end Audit.A9038
