import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8532

variable {F : Type*} [Field F] [Fintype F]

-- 矩阵的行空间，与原表单中的辅助定义一致
def rowSpace {m : Type*} {ι : Type*} [Fintype m] [Fintype ι] (X : Matrix m ι F) :
    Submodule F (ι → F) :=
  LinearMap.range X.transpose.mulVecLin

-- 命题 10 修正版：τ* 的三种刻画
-- 修正一：加入满秩假设 Lhat.rank = μ 与 Ehat.rank = δ。
-- 依据：论文约化方程 (25) 给出 I_U 转置乘 Lhat 等于负单位阵，故 Lhat 列满秩；
-- 方程 (26) 给出 rank Ehat = δ；广义译码问题处亦明写 rank Lhat = μ、rank Ehat = δ。
-- 无此假设时命题为假（取 Lhat = 0、e = 1 即为反例）。
-- 修正二：外积展开的项数 τ 须满足 μ + δ ≤ τ。
-- 依据：原文第 3) 条要求前 μ 个位置等于 Lhat 的列、随后 δ 个值等于 Ehat 的行，
-- 这些指标的存在本身预设 τ 至少为 μ + δ；无此条件时约束空洞，命题为假
-- （取 e = 0、τ = 0 即为反例）。
def claim_1 : Prop :=
  ∀ {n m : ℕ} (e : Matrix (Fin n) (Fin m) F) {μ δ : ℕ}
    (Lhat : Matrix (Fin n) (Fin μ) F) (Ehat : Matrix (Fin δ) (Fin m) F),
    Lhat.rank = μ → Ehat.rank = δ →
    (Matrix.fromBlocks Lhat e 0 Ehat).rank - μ - δ =
      sInf {k | ∃ E1 : Matrix (Fin μ) (Fin m) F, ∃ L2 : Matrix (Fin n) (Fin δ) F,
        (e - Lhat * E1 - L2 * Ehat).rank = k} ∧
    (Matrix.fromBlocks Lhat e 0 Ehat).rank =
      sInf {τ | μ + δ ≤ τ ∧ ∃ L : Fin τ → (Fin n → F), ∃ E : Fin τ → (Fin m → F),
        e = ∑ j, Matrix.of (fun i k => L j i * E j k) ∧
        (∀ j : Fin μ, ∀ hj : (j : ℕ) < τ, L ⟨j, hj⟩ = Lhat.col j) ∧
        (∀ j : Fin δ, ∀ hj : (μ + j : ℕ) < τ, E ⟨μ + j, hj⟩ = Ehat.row j)}

end Audit.A8532
