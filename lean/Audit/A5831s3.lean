import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5831s3

open scoped BigOperators

-- 论文 2407.07366 Theorem 1：
-- 设 n 为正整数，i ∈ {1,2,3}。则 |EE^{(i)}_{2n+1}| = (2n+1) * |EE^{(i)}_{2n}|。
-- 其中 EE^{(i)}_m 是 S_m 中含偶数个偶长度循环、且属于第 i 类的置换集合：
-- 对 m = 2n：Type 1 只含偶循环；Type 2 只含奇循环；Type 3 同时含奇、偶循环。
-- 对 m = 2n+1：Type 1 只含偶循环且恰有一个 1-循环；Type 2 只含奇循环；
--              Type 3 同时含奇、偶循环且不是 Type 1。
-- 循环长度多重集用 Equiv.Perm.partition.parts（含不动点的 1-循环）忠实表达。

def fullType {m : ℕ} (σ : Equiv.Perm (Fin m)) : Multiset ℕ := σ.partition.parts

def evenCycleCount {m : ℕ} (σ : Equiv.Perm (Fin m)) : ℕ :=
  ((fullType σ).filter (fun k => k % 2 = 0)).card

def inEE {m : ℕ} (σ : Equiv.Perm (Fin m)) : Prop := evenCycleCount σ % 2 = 0

def allEven {m : ℕ} (σ : Equiv.Perm (Fin m)) : Prop := ∀ k ∈ fullType σ, k % 2 = 0

def allOdd {m : ℕ} (σ : Equiv.Perm (Fin m)) : Prop := ∀ k ∈ fullType σ, k % 2 = 1

def hasBoth {m : ℕ} (σ : Equiv.Perm (Fin m)) : Prop :=
  (∃ k ∈ fullType σ, k % 2 = 0) ∧ (∃ k ∈ fullType σ, k % 2 = 1)

def oneFixedRestEven {m : ℕ} (σ : Equiv.Perm (Fin m)) : Prop :=
  (fullType σ).count 1 = 1 ∧ ∀ k ∈ fullType σ, k = 1 ∨ k % 2 = 0

def eeType (i m : ℕ) (σ : Equiv.Perm (Fin m)) : Prop :=
  inEE σ ∧
    match i with
    | 1 => if m % 2 = 0 then allEven σ else oneFixedRestEven σ
    | 2 => allOdd σ
    | 3 => hasBoth σ ∧ (m % 2 = 0 ∨ ¬ oneFixedRestEven σ)
    | _ => False

noncomputable def eeCount (m i : ℕ) : ℕ := Nat.card {σ : Equiv.Perm (Fin m) // eeType i m σ}

def claim_1 : Prop :=
  ∀ (n : ℕ) (_hn : 0 < n) (i : ℕ) (_hi : 1 ≤ i) (_hi3 : i ≤ 3),
    eeCount (2 * n + 1) i = (2 * n + 1) * eeCount (2 * n) i

end Audit.A5831s3
