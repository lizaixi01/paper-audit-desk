import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8542

variable {F : Type*} [Field F] [Fintype F]

-- 秩距离，论文定义 1，与原表单一致
noncomputable def rankDist {n m : ℕ} (X Y : Matrix (Fin n) (Fin m) F) : ℕ :=
  (Y - X).rank

-- 矩阵的行空间，与原表单一致
def rowSpace {m : Type*} {ι : Type*} [Fintype m] [Fintype ι] (X : Matrix m ι F) :
    Submodule F (ι → F) :=
  LinearMap.range X.transpose.mulVecLin

-- 秩度量码的最小秩距离，与原表单一致
noncomputable def minRankDist {n m : ℕ} (C : Finset (Matrix (Fin n) (Fin m) F)) : ℕ :=
  sInf {d | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ rankDist x y = d}

-- 纠错能力，与原表单一致
def CorrectsErrata {n m : ℕ} (C : Finset (Matrix (Fin n) (Fin m) F))
    (eps mu delta : ℕ) : Prop :=
  ∀ x ∈ C, ∀ (r : Matrix (Fin n) (Fin m) F)
    (Lhat : Matrix (Fin n) (Fin mu) F) (Ehat : Matrix (Fin delta) (Fin m) F),
    Lhat.rank = mu → Ehat.rank = delta →
    (Matrix.fromBlocks Lhat (r - x) 0 Ehat).rank = mu + delta + eps →
    ∀ x' ∈ C, x' ≠ x →
      (Matrix.fromBlocks Lhat (r - x) 0 Ehat).rank <
        (Matrix.fromBlocks Lhat (r - x') 0 Ehat).rank

-- 定理 11 修正版：纠错能力（主定理）
-- 相对原表单 claim_11 加入 mu ≤ n 与 delta ≤ m 两条假设。
-- 依据：论文中 mu 是 n 个包中的删失数、delta 是偏差数，隐含 mu ≤ n、
-- delta ≤ m；且 rank Lhat = mu 本身要求 mu ≤ n、rank Ehat = delta 要求
-- delta ≤ m。原形式化只有 eps ≤ min (n - mu) (m - delta)，在自然数截断
-- 减法下 mu > n 且 eps = 0 时该条件仍成立，此时 CorrectsErrata 空洞
-- 成立而右端为假（n = m = 1、mu = 2、delta = eps = 0、C = {0, 1} 即为
-- 反例），故原 claim_11 为假，须加此二假设。1 < C.card 与 eps 上界同原表单。
def claim_1 : Prop :=
  ∀ {n m : ℕ} (C : Finset (Matrix (Fin n) (Fin m) F)) (eps mu delta : ℕ),
    1 < C.card →
    mu ≤ n →
    delta ≤ m →
    eps ≤ min (n - mu) (m - delta) →
    (CorrectsErrata C eps mu delta ↔
      2 * eps + mu + delta ≤ minRankDist C - 1)

end Audit.A8542
