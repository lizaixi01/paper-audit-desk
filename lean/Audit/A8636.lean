import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8636

variable {F : Type*} [Field F] [Fintype F]

-- 矩阵的行空间
def rowSpace {m : Type*} {ι : Type*} [Fintype m] [Fintype ι] (X : Matrix m ι F) :
    Submodule F (ι → F) :=
  LinearMap.range X.transpose.mulVecLin

-- 取指标集 U 对应的单位矩阵列子矩阵
def colSubmatrix {n : ℕ} (U : Finset (Fin n)) : Matrix (Fin n) (Fin U.card) F :=
  (1 : Matrix (Fin n) (Fin n) F).submatrix id (U.orderEmbOfFin rfl)

-- 约化，论文定义 4
def IsReduction {n m N : ℕ} (Ahat : Matrix (Fin N) (Fin n) F)
    (y : Matrix (Fin N) (Fin m) F) (r : Matrix (Fin n) (Fin m) F)
    (U : Finset (Fin n)) (Lhat : Matrix (Fin n) (Fin U.card) F)
    (Ehat : Matrix (Fin (N - Ahat.rank)) (Fin m) F) : Prop :=
  U.card = n - Ahat.rank ∧
    (colSubmatrix (F := F) U).transpose * r = 0 ∧
    (colSubmatrix (F := F) U).transpose * Lhat = -1 ∧
    Ehat.rank = N - Ahat.rank ∧
    rowSpace (Matrix.fromRows
      (Matrix.fromCols (1 + Lhat * (colSubmatrix (F := F) U).transpose) r)
      (Matrix.fromCols (0 : Matrix (Fin (N - Ahat.rank)) (Fin n) F) Ehat)) =
      rowSpace (Matrix.fromCols Ahat y)

-- 命题 7 修正版：约化的存在性，补上接收矩阵满行秩假设
-- 命题 7：约化的存在性
def claim_1 : Prop :=
  ∀ {n m N : ℕ} (Ahat : Matrix (Fin N) (Fin n) F) (y : Matrix (Fin N) (Fin m) F),
    (Matrix.fromCols Ahat y).rank = N →
    ∃ (r : Matrix (Fin n) (Fin m) F) (U : Finset (Fin n))
      (Lhat : Matrix (Fin n) (Fin U.card) F)
      (Ehat : Matrix (Fin (N - Ahat.rank)) (Fin m) F),
      IsReduction Ahat y r U Lhat Ehat

end Audit.A8636
