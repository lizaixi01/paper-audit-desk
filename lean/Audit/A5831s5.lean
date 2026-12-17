import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5831s5

open scoped BigOperators

-- 论文 2407.07366 Lemma 3.1：
-- 设 n 为正整数且 n > 1。则 |EE_n| = |OE_n|，
-- 其中 EE_n 为 S_n 中含偶数个偶长度循环的置换集合，
-- OE_n 为 S_n 中含奇数个偶长度循环的置换集合。

def fullType {m : ℕ} (σ : Equiv.Perm (Fin m)) : Multiset ℕ := σ.partition.parts

def evenCycleCount {m : ℕ} (σ : Equiv.Perm (Fin m)) : ℕ :=
  ((fullType σ).filter (fun k => k % 2 = 0)).card

def inEE {m : ℕ} (σ : Equiv.Perm (Fin m)) : Prop := evenCycleCount σ % 2 = 0

def inOE {m : ℕ} (σ : Equiv.Perm (Fin m)) : Prop := evenCycleCount σ % 2 = 1

def claim_1 : Prop :=
  ∀ (n : ℕ) (_hn : 1 < n),
    Nat.card {σ : Equiv.Perm (Fin n) // inEE σ} = Nat.card {σ : Equiv.Perm (Fin n) // inOE σ}

end Audit.A5831s5
