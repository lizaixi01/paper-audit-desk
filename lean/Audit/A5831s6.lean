import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5831s6

open scoped BigOperators

-- 论文 2407.07366 Lemma 3.2：
-- 设 n 为正整数。则 |EE_{2n+1}| = (2n+1) * |EE_{2n}|，
-- 其中 EE_m 为 S_m 中含偶数个偶长度循环的置换集合。

def fullType {m : ℕ} (σ : Equiv.Perm (Fin m)) : Multiset ℕ := σ.partition.parts

def evenCycleCount {m : ℕ} (σ : Equiv.Perm (Fin m)) : ℕ :=
  ((fullType σ).filter (fun k => k % 2 = 0)).card

def inEE {m : ℕ} (σ : Equiv.Perm (Fin m)) : Prop := evenCycleCount σ % 2 = 0

noncomputable def eeCount (m : ℕ) : ℕ := Nat.card {σ : Equiv.Perm (Fin m) // inEE σ}

def claim_1 : Prop :=
  ∀ (n : ℕ) (_hn : 0 < n), eeCount (2 * n + 1) = (2 * n + 1) * eeCount (2 * n)

end Audit.A5831s6
