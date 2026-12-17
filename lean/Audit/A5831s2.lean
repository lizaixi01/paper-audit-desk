import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5831s2

open scoped BigOperators

-- 论文 2407.07366 Lemma 1.2 (Necessary Condition)：
-- 设 n 为正整数。若 w 是 S_n 中的完全平方置换（存在 u 使 u^2 = w），
-- 则 w 的偶长度循环个数为偶数。
-- 循环长度多重集用 Equiv.Perm.partition.parts（含不动点对应的 1-循环）忠实表达。

def fullType {n : ℕ} (σ : Equiv.Perm (Fin n)) : Multiset ℕ := σ.partition.parts

def evenCycleCount {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  ((fullType σ).filter (fun k => k % 2 = 0)).card

def claim_1 : Prop :=
  ∀ (n : ℕ) (_hn : 0 < n) (σ : Equiv.Perm (Fin n)),
    (∃ u : Equiv.Perm (Fin n), u ^ 2 = σ) → evenCycleCount σ % 2 = 0

end Audit.A5831s2
