import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8528

variable {F : Type*} [Field F] [Fintype F]

-- 秩距离，论文定义 1
noncomputable def rankDist {n m : ℕ} (X Y : Matrix (Fin n) (Fin m) F) : ℕ :=
  (Y - X).rank

-- 矩阵的行空间
def rowSpace {m : Type*} {ι : Type*} [Fintype m] [Fintype ι] (X : Matrix m ι F) :
    Submodule F (ι → F) :=
  LinearMap.range X.transpose.mulVecLin

-- 子空间距离，论文定义 2
noncomputable def subDist {ι : Type*} [Fintype ι] (U V : Submodule F (ι → F)) : ℕ :=
  Module.finrank F ↥(U ⊔ V) - Module.finrank F ↥(U ⊓ V)

-- 矩阵的非零行个数
open Classical in
noncomputable def rowWeight {n m : ℕ} (Z : Matrix (Fin n) (Fin m) F) : ℕ :=
  (Finset.univ.filter (fun i => Z i ≠ 0)).card

-- 秩度量码的最小秩距离
noncomputable def minRankDist {n m : ℕ} (C : Finset (Matrix (Fin n) (Fin m) F)) : ℕ :=
  sInf {d | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ rankDist x y = d}

-- 子空间码的最小子空间距离
noncomputable def minSubDist {ι : Type*} [Fintype ι] (Ω : Finset (Submodule F (ι → F))) : ℕ :=
  sInf {d | ∃ U ∈ Ω, ∃ V ∈ Ω, U ≠ V ∧ subDist U V = d}

-- 提升，论文定义 3
def lift {n m : ℕ} (x : Matrix (Fin n) (Fin m) F) :
    Submodule F (Fin n ⊕ Fin m → F) :=
  rowSpace (Matrix.fromCols (1 : Matrix (Fin n) (Fin n) F) x)

noncomputable def liftCode {n m : ℕ} (C : Finset (Matrix (Fin n) (Fin m) F)) :
    Finset (Submodule F (Fin n ⊕ Fin m → F)) :=
  C.image lift

-- 最大秩距离码：达到秩度量 Singleton 界 (8)
def IsMRD {n m : ℕ} (C : Finset (Matrix (Fin n) (Fin m) F)) : Prop :=
  C.card = Fintype.card F ^ (max n m * (min n m - minRankDist C + 1))

-- 常维码的最大码字数 A_q[M, 2d, n]
noncomputable def maxConstDimCode {ι : Type*} [Fintype ι] (d n : ℕ) : ℕ :=
  sSup {k | ∃ Ω : Finset (Submodule F (ι → F)),
    (∀ U ∈ Ω, Module.finrank F ↥U = n) ∧ 2 * d ≤ minSubDist Ω ∧ Ω.card = k}

-- 常维码的次优度 (15)
noncomputable def subOpt {ι : Type*} [Fintype ι] (Ω : Finset (Submodule F (ι → F))) (n d : ℕ) : ℝ :=
  (Real.logb (Fintype.card F) (maxConstDimCode (F := F) (ι := ι) d n) -
    Real.logb (Fintype.card F) Ω.card) /
    Real.logb (Fintype.card F) (maxConstDimCode (F := F) (ι := ι) d n)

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

-- 纠错能力：码 C 能纠正所有 ε 个错误、μ 个删失与 δ 个偏差的模式
def CorrectsErrata {n m : ℕ} (C : Finset (Matrix (Fin n) (Fin m) F))
    (eps mu delta : ℕ) : Prop :=
  ∀ x ∈ C, ∀ (r : Matrix (Fin n) (Fin m) F)
    (Lhat : Matrix (Fin n) (Fin mu) F) (Ehat : Matrix (Fin delta) (Fin m) F),
    Lhat.rank = mu → Ehat.rank = delta →
    (Matrix.fromBlocks Lhat (r - x) 0 Ehat).rank = mu + delta + eps →
    ∀ x' ∈ C, x' ≠ x →
      (Matrix.fromBlocks Lhat (r - x) 0 Ehat).rank <
        (Matrix.fromBlocks Lhat (r - x') 0 Ehat).rank

-- 定理 1：子空间译码的性能保证
def claim_1 : Prop :=
  ∀ {n M N ℓ : ℕ} (Ω : Finset (Submodule F (Fin M → F)))
    (A : Matrix (Fin N) (Fin n) F) (B : Matrix (Fin N) (Fin ℓ) F)
    (X : Matrix (Fin n) (Fin M) F) (Z : Matrix (Fin ℓ) (Fin M) F) (ρ t : ℕ),
    (∀ V ∈ Ω, Module.finrank F ↥V ≤ n) →
    rowSpace X ∈ Ω →
    n - ρ ≤ A.rank →
    rowWeight Z ≤ t →
    2 * (2 * t + ρ) < minSubDist Ω →
    ∀ V ∈ Ω, V ≠ rowSpace X →
      subDist (rowSpace X) (rowSpace (A * X + B * Z)) <
        subDist V (rowSpace (A * X + B * Z))

-- 命题 2：叠矩阵的秩界
def claim_2 : Prop :=
  ∀ {N M : ℕ} (X Y : Matrix (Fin N) (Fin M) F),
    (Matrix.fromRows X Y).rank ≤ (Y - X).rank + min X.rank Y.rank

-- 推论 3：子空间距离的上界
def claim_3 : Prop :=
  ∀ {N M : ℕ} (X Z : Matrix (Fin N) (Fin M) F),
    subDist (rowSpace X) (rowSpace (X + Z)) ≤
      2 * Z.rank - (max X.rank (X + Z).rank - min X.rank (X + Z).rank)

-- 命题 4：提升保持距离
def claim_4 : Prop :=
  (∀ {n m : ℕ} (x x' : Matrix (Fin n) (Fin m) F),
    subDist (lift x) (lift x') = 2 * rankDist x x') ∧
  (∀ {n m : ℕ} (C : Finset (Matrix (Fin n) (Fin m) F)),
    minSubDist (liftCode C) = 2 * minRankDist C)

-- 命题 5：提升的 MRD 码几乎最优
def claim_5 : Prop :=
  ∀ {n m : ℕ} (C : Finset (Matrix (Fin n) (Fin m) F)) (d : ℕ),
    IsMRD C → minRankDist C = d →
    minSubDist (liftCode C) = 2 * d ∧
    maxConstDimCode (F := F) (ι := Fin n ⊕ Fin m) d n < 4 * (liftCode C).card ∧
    subOpt (liftCode C) n d <
      4 / (((n : ℝ) + m) * Real.logb 2 (Fintype.card F))

-- 命题 6：无删失无偏差时的子空间距离
def claim_6 : Prop :=
  ∀ {n m : ℕ} (x : Matrix (Fin n) (Fin m) F) (Ahat : Matrix (Fin n) (Fin n) F)
    (y : Matrix (Fin n) (Fin m) F),
    Ahat.rank = n →
    subDist (rowSpace (Matrix.fromCols (1 : Matrix (Fin n) (Fin n) F) x))
        (rowSpace (Matrix.fromCols Ahat y)) =
      2 * rankDist x (Ahat⁻¹ * y)

-- 命题 7：约化的存在性
def claim_7 : Prop :=
  ∀ {n m N : ℕ} (Ahat : Matrix (Fin N) (Fin n) F) (y : Matrix (Fin N) (Fin m) F),
    ∃ (r : Matrix (Fin n) (Fin m) F) (U : Finset (Fin n))
      (Lhat : Matrix (Fin n) (Fin U.card) F)
      (Ehat : Matrix (Fin (N - Ahat.rank)) (Fin m) F),
      IsReduction Ahat y r U Lhat Ehat

-- 命题 8：约化的不变性
def claim_8 : Prop :=
  ∀ {n m N : ℕ} (Ahat : Matrix (Fin N) (Fin n) F) (y : Matrix (Fin N) (Fin m) F)
    (r : Matrix (Fin n) (Fin m) F) (U : Finset (Fin n))
    (Lhat : Matrix (Fin n) (Fin U.card) F)
    (Ehat : Matrix (Fin (N - Ahat.rank)) (Fin m) F),
    IsReduction Ahat y r U Lhat Ehat →
    ∀ (S : Finset (Fin n)) (T : Matrix (Fin U.card) (Fin S.card) F)
      (R : Matrix (Fin (N - Ahat.rank)) (Fin (N - Ahat.rank)) F),
      S.card = n - Ahat.rank →
      (colSubmatrix (F := F) S).transpose * r = 0 →
      (colSubmatrix (F := F) S).transpose * (Lhat * T) = -1 →
      (R * Ehat).rank = N - Ahat.rank →
      rowSpace (Matrix.fromRows
        (Matrix.fromCols (1 + (Lhat * T) * (colSubmatrix (F := F) S).transpose) r)
        (Matrix.fromCols (0 : Matrix (Fin (N - Ahat.rank)) (Fin n) F) (R * Ehat))) =
      rowSpace (Matrix.fromRows
        (Matrix.fromCols (1 + Lhat * (colSubmatrix (F := F) U).transpose) r)
        (Matrix.fromCols (0 : Matrix (Fin (N - Ahat.rank)) (Fin n) F) Ehat))

-- 定理 9：约化给出的子空间距离公式
def claim_9 : Prop :=
  ∀ {n m N : ℕ} (x : Matrix (Fin n) (Fin m) F)
    (Ahat : Matrix (Fin N) (Fin n) F) (y : Matrix (Fin N) (Fin m) F)
    (r : Matrix (Fin n) (Fin m) F) (U : Finset (Fin n))
    (Lhat : Matrix (Fin n) (Fin U.card) F)
    (Ehat : Matrix (Fin (N - Ahat.rank)) (Fin m) F),
    IsReduction Ahat y r U Lhat Ehat →
    subDist (rowSpace (Matrix.fromCols (1 : Matrix (Fin n) (Fin n) F) x))
        (rowSpace (Matrix.fromCols Ahat y)) =
      2 * (Matrix.fromBlocks Lhat (r - x) 0 Ehat).rank -
        ((n - Ahat.rank) + (N - Ahat.rank))

-- 命题 10：τ* 的三种刻画等价
def claim_10 : Prop :=
  ∀ {n m : ℕ} (e : Matrix (Fin n) (Fin m) F) {μ δ : ℕ}
    (Lhat : Matrix (Fin n) (Fin μ) F) (Ehat : Matrix (Fin δ) (Fin m) F),
    (Matrix.fromBlocks Lhat e 0 Ehat).rank - μ - δ =
      sInf {k | ∃ E1 : Matrix (Fin μ) (Fin m) F, ∃ L2 : Matrix (Fin n) (Fin δ) F,
        (e - Lhat * E1 - L2 * Ehat).rank = k} ∧
    (Matrix.fromBlocks Lhat e 0 Ehat).rank =
      sInf {τ | ∃ L : Fin τ → (Fin n → F), ∃ E : Fin τ → (Fin m → F),
        e = ∑ j, Matrix.of (fun i k => L j i * E j k) ∧
        (∀ j : Fin μ, ∀ hj : (j : ℕ) < τ, L ⟨j, hj⟩ = Lhat.col j) ∧
        (∀ j : Fin δ, ∀ hj : (μ + j : ℕ) < τ, E ⟨μ + j, hj⟩ = Ehat.row j)}

-- 定理 11：纠错能力（主定理）
def claim_11 : Prop :=
  ∀ {n m : ℕ} (C : Finset (Matrix (Fin n) (Fin m) F)) (eps mu delta : ℕ),
    1 < C.card →
    eps ≤ min (n - mu) (m - delta) →
    (CorrectsErrata C eps mu delta ↔
      2 * eps + mu + delta ≤ minRankDist C - 1)

-- 引理 14：最小秩的两个公式
def claim_12 : Prop :=
  (∀ {n m N : ℕ} (X : Matrix (Fin n) (Fin m) F) (Y : Matrix (Fin N) (Fin m) F),
    sInf {k | ∃ A : Matrix (Fin N) (Fin n) F, (Y - A * X).rank = k} =
      (Matrix.fromRows X Y).rank - X.rank) ∧
  (∀ {n m M : ℕ} (X : Matrix (Fin n) (Fin m) F) (Y : Matrix (Fin n) (Fin M) F),
    sInf {k | ∃ B : Matrix (Fin m) (Fin M) F, (Y - X * B).rank = k} =
      (Matrix.fromCols X Y).rank - X.rank)

end Audit.A8528
