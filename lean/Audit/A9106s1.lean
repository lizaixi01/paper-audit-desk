import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9106s1

open scoped Classical

-- Theorem 4.1：四个充分条件，满足其一时，(+)-twisted GRS 码
-- C_{k-1}(alpha, v, eta_0) 不是自正交的（不 Euclid 自正交）。
-- 这里按论文原文把码写成生成矩阵行向量张成的子空间，自正交写成
-- 任意两个码字的逐坐标乘积之和为零。

-- 由生成矩阵 G 的行向量张成的码
def CodeSpan {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) : Submodule F (Fin n → F) :=
  Submodule.span F (Set.range (fun i => G i))

-- Euclid 自正交：码中任意两个向量的标准内积为 0
def SelfOrtho {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) : Prop :=
  ∀ x ∈ CodeSpan G, ∀ y ∈ CodeSpan G,
    ∑ i : Fin n, x i * y i = 0

-- alpha 诸坐标之和
def CoordSum {F : Type*} [Field F] {n : ℕ}
    (alpha : Fin n → F) : F :=
  ∑ i : Fin n, alpha i

-- U_i = prod_{j != i} (alpha_i - alpha_j)^{-1}
def LagrangeU {F : Type*} [Field F] {n : ℕ}
    (alpha : Fin n → F) (i : Fin n) : F :=
  ∏ j ∈ Finset.univ.erase i, (alpha i - alpha j)⁻¹

-- ell = 0 时的 (+) 扭曲生成矩阵：最后一行把 alpha^{k-1} 换成 alpha^{k-1} + eta0 * alpha^k
def TwistGen {F : Type*} [Field F] {n k : ℕ}
    (alpha v : Fin n → F) (eta0 : F) : Matrix (Fin k) (Fin n) F :=
  fun i j => v j * if i.val = k - 1 then
    alpha j ^ (k - 1) + eta0 * alpha j ^ k
  else alpha j ^ i.val

-- Theorem 4.1：四个条件之一成立时，码非 Euclid 自正交
def claim_1 : Prop :=
  ∀ (p m : ℕ), Nat.Prime p → 0 < m →
  ∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F],
    Fintype.card F = p ^ m →
    ∀ (n k : ℕ) (alpha v : Fin n → F) (eta0 : F),
    2 ≤ k → k < n →
    (∀ i j : Fin n, i ≠ j → alpha i ≠ alpha j) →
    (∀ i : Fin n, v i ≠ 0) → eta0 ≠ 0 →
    ((n = 2 * k ∧ 6 ≤ 2 * k ∧ CoordSum alpha ≠ 0 ∧
        1 + eta0 * CoordSum alpha = 0) ∨
      (n = 2 * k ∧ 6 ≤ 2 * k ∧ CoordSum alpha ≠ 0 ∧
        1 + eta0 * CoordSum alpha ≠ 0 ∧ ringChar F = 2) ∨
      (n = 2 * k ∧ 6 ≤ 2 * k ∧ CoordSum alpha = 0 ∧
        ringChar F ≠ 2) ∨
      (n = 2 * k + 1 ∧
        ∃ lambda : F, lambda ≠ 0 ∧
          ∀ i : Fin n, v i ^ 2 = lambda * LagrangeU alpha i)) →
    ¬ SelfOrtho (TwistGen (n := n) (k := k) alpha v eta0)

end Audit.A9106s1
