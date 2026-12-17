import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5831s1

open scoped BigOperators

-- 论文 2407.07366 Lemma 1.1（basic_property）：
-- 设 n、m 为正整数且 m ≤ n，u 是 S_n 中的一个 m-循环。
-- (1) 若 m 为偶数，则 u² 分裂为两个长度均为 m/2 的不交循环；
-- (2) 若 m 为奇数，则 u² 仍是一个 m-循环。
-- 用 Equiv.Perm.cycleType（置换各循环长度的 multiset）忠实表达：
-- m-循环即 cycleType u = {m}；分裂成两个 m/2-循环即 cycleType (u^2) = {m/2, m/2}。
def claim_1 : Prop :=
  ∀ (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (hmn : m ≤ n)
    (u : Equiv.Perm (Fin n)),
    u.cycleType = ({m} : Multiset ℕ) →
    (m % 2 = 0 → (u ^ 2).cycleType = ({m / 2, m / 2} : Multiset ℕ)) ∧
    (m % 2 = 1 → (u ^ 2).cycleType = ({m} : Multiset ℕ))

end Audit.A5831s1
