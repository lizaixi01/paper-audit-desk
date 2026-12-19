import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8518

-- 论文定义 III.1 与注记 III.2 的生成矩阵，按定理 5.3 的码长调整
-- 行指标为 Fin k，列指标为 Fin (2 * k + 1)
-- 前 2 * k 列是 v j 乘以 alpha j 的范德蒙列，最后一列在第 0 行取 v，在第 t 行取 v 乘 eta，其余为 0
def mgrsGen {F : Type} [Field F] (k t : ℕ) (alpha : Fin (2 * k) → F)
    (v : Fin (2 * k + 1) → F) (eta : F) : Matrix (Fin k) (Fin (2 * k + 1)) F :=
  Matrix.of fun i j =>
    if h : j.val < 2 * k then v j * alpha ⟨j.val, h⟩ ^ i.val
    else if i.val = 0 then v j
    else if i.val = t then v j * eta
    else 0

-- 码是生成矩阵的行空间，即 vecMul 的像
def mgrsCode {F : Type} [Field F] {k : ℕ} (G : Matrix (Fin k) (Fin (2 * k + 1)) F) :
    Submodule F (Fin (2 * k + 1) → F) :=
  LinearMap.range (Matrix.vecMulLinear G)

-- 与固定向量作点积的线性映射
def dotLin {F : Type} [Field F] {n : ℕ} (c : Fin n → F) :
    (Fin n → F) →ₗ[F] F where
  toFun y := dotProduct c y
  map_add' y z := by simp only [dotProduct, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r y := by simp only [dotProduct, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
    Finset.mul_sum, mul_left_comm]

-- 正交补：与码中每个向量点积为 0 的向量
def dualSub {F : Type} [Field F] {n : ℕ} (S : Submodule F (Fin n → F)) :
    Submodule F (Fin n → F) :=
  ⨅ c : Fin n → F, ⨅ _ : c ∈ S, LinearMap.ker (dotLin c)

-- 欧氏 hull：码与其正交补的交
def hullSub {F : Type} [Field F] {k : ℕ} (G : Matrix (Fin k) (Fin (2 * k + 1)) F) :
    Submodule F (Fin (2 * k + 1) → F) :=
  mgrsCode G ⊓ dualSub (mgrsCode G)

-- hull 的维数
noncomputable def hullDim {F : Type} [Field F] {k : ℕ} (G : Matrix (Fin k) (Fin (2 * k + 1)) F) : ℕ :=
  Module.finrank F (hullSub G)

-- 论文定理 5.3 照印刷版写
-- 其中 p 表特征，q 表域的元素个数，gam 为乘法群的生成元
-- 块指数用 s 与 u 表示，扭参数仍用 t，以避开印刷版中 t 的双重用法
-- alpha 的前 k 项为 gam 的 s 次乘以 alpha_i，后 k 项为 gam 的 u 次乘以 alpha_i
-- 其中 alpha_i 为 gam 的 ((q - 1) / k * (i + 1)) 次，i 从 0 计起对应论文的 alpha_1 到 alpha_k
-- 记 Delta_2 为 (gam ^ (s * k) + gam ^ (u * k)) * k
-- 印刷版的 1 分支与 0 分支恰好互补，故 0 分支写成 1 分支条件的否定，与定理 5.1 的形式化写法平行
def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F],
  ∀ (q p k t s u : ℕ) (gam : F) (eta : F) (v : Fin (2 * k + 1) → F),
    q = Fintype.card F →
    p = ringChar F →
    Odd q →
    2 ≤ k →
    k ∣ q - 1 →
    2 * k + 1 ≤ q →
    1 ≤ t → t ≤ k - 1 →
    1 ≤ s → s ≤ q - 1 →
    1 ≤ u → u ≤ q - 1 →
    s ≠ u →
    ¬ (((q - 1) / k : ℕ) : ℤ) ∣ (s : ℤ) - (u : ℤ) →
    ((s : ℤ) - (u : ℤ)).natAbs.factorization 2 ≠
      (q - 1).factorization 2 - k.factorization 2 - 1 →
    (∀ y : F, y ≠ 0 → ∃ i : ℕ, i < q - 1 ∧ y = gam ^ i) →
    (∀ j, v j ≠ 0) →
    (hullDim (mgrsGen k t (fun i => if i.val < k then gam ^ s * gam ^ ((q - 1) / k * (i.val + 1))
      else gam ^ u * gam ^ ((q - 1) / k * (i.val - k + 1))) v eta) = 1 ∧
      ((k = 2 * t ∧ ¬ p ∣ 2 * k + 1 ∧
        (gam ^ (s * k) + gam ^ (u * k)) * (k : F) + eta ^ 2 ≠ 0 ∧
        (gam ^ (s * k) + gam ^ (u * k)) * (k : F) +
          (k : F) * eta ^ 2 / (2 * (k : F) + 1) = 0) ∨
       (k ≠ 2 * t ∧ ¬ p ∣ 2 * k + 1))) ∨
    (hullDim (mgrsGen k t (fun i => if i.val < k then gam ^ s * gam ^ ((q - 1) / k * (i.val + 1))
      else gam ^ u * gam ^ ((q - 1) / k * (i.val - k + 1))) v eta) = 0 ∧
      ¬ ((k = 2 * t ∧ ¬ p ∣ 2 * k + 1 ∧
        (gam ^ (s * k) + gam ^ (u * k)) * (k : F) + eta ^ 2 ≠ 0 ∧
        (gam ^ (s * k) + gam ^ (u * k)) * (k : F) +
          (k : F) * eta ^ 2 / (2 * (k : F) + 1) = 0) ∨
       (k ≠ 2 * t ∧ ¬ p ∣ 2 * k + 1)))

end Audit.A8518
