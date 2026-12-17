import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5117s17

open Finset

-- 一个集合族是 {1,...,m} 的 p 块非空划分
def IsBlockPartition (m p : ℕ) (s : Finset (Finset (Fin m))) : Prop :=
  s.card = p ∧ (∀ I ∈ s, I.Nonempty) ∧
    (∀ I ∈ s, ∀ J ∈ s, I ≠ J → Disjoint I J) ∧ s.biUnion (fun I => I) = univ

-- 单个块对应的因子
noncomputable def blockPower (m : ℕ) (x : Fin m → ℂ) (I : Finset (Fin m)) : ℂ :=
  (∑ i ∈ I, x i) ^ (I.card - 1)

-- 一个划分上所有块因子的乘积
noncomputable def blockProd (m : ℕ) (x : Fin m → ℂ) (s : Finset (Finset (Fin m))) : ℂ :=
  ∏ I ∈ s, blockPower m x I

-- 所有 p 块非空划分构成的有限集
noncomputable def blockPartitionSet (m p : ℕ) : Finset (Finset (Finset (Fin m))) := by
  classical
  exact (univ : Finset (Finset (Finset (Fin m)))).filter (fun s => IsBlockPartition m p s)

-- 公式中在划分上的求和
noncomputable def partitionSum (m p : ℕ) (x : Fin m → ℂ) : ℂ :=
  ∑ s ∈ blockPartitionSet m p, blockProd m x s

-- 对第 k 个坐标的 d 阶偏导数
noncomputable def partialIterDeriv (m d : ℕ) (k : Fin m) (f : (Fin m → ℂ) → ℂ) : (Fin m → ℂ) → ℂ :=
  fun x => iteratedDeriv d (fun t : ℂ => f (Function.update x k t)) (x k)

-- 公式 (8) 的左边
noncomputable def eq8Lhs (m p n : ℕ) (x : Fin m → ℂ) : ℂ :=
  ∑ k : Fin m, partialIterDeriv m (n - 1) k (partitionSum m p) x

-- 公式 (8) 的右边
noncomputable def eq8Rhs (m p n : ℕ) (x : Fin m → ℂ) : ℂ :=
  ∑ s ∈ blockPartitionSet m p,
    ∑ J ∈ s,
      (∏ I ∈ s.erase J, blockPower m x I) *
        (∑ k ∈ J, partialIterDeriv m (n - 1) k (fun y => blockPower m y J) x)

-- 论文第 6 页公式 (8)
def claim_1 : Prop :=
  ∀ (m p n : ℕ) (x : Fin m → ℂ),
    1 ≤ p → p ≤ m → 2 ≤ n → n ≤ m + 1 - p → eq8Lhs m p n x = eq8Rhs m p n x

end Audit.A5117s17
