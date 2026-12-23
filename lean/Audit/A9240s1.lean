import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A9240s1

open scoped Classical

-- 论文 1211.3128v1, Lemma 2.2 (stars and bars)：
-- 设 n,k,d ∈ ℕ，k ≤ n，dk ≤ n。方程组的解
--     t_1 + ... + t_k = n，且每个 t_i ≥ d（t_i ∈ ℕ）
-- 的个数为 C(n - k(d-1) - 1, k - 1)。

-- 满足约束的解：由于每个 t_i ≤ n，可在 Fin k → Fin (n+1) 上枚举。
-- 把有界取值映射回 ℕ 后过滤。
def Sol2 (n k d : ℕ) : Finset (Fin k → ℕ) :=
  (Finset.univ : Finset (Fin k → Fin (n + 1))).image
    (fun t : Fin k → Fin (n + 1) => fun i : Fin k => (t i).val) |>.filter
    (fun t : Fin k → ℕ => (∑ i : Fin k, t i) = n ∧ ∀ i : Fin k, d ≤ t i)

def claim_1 : Prop :=
  ∀ (n k d : ℕ), k ≤ n → d * k ≤ n →
    (Sol2 n k d).card = Nat.choose (n - k * (d - 1) - 1) (k - 1)

end Audit.A9240s1
