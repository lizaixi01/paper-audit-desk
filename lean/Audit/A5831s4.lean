import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5831s4

open scoped BigOperators

-- 论文 2407.07366 Theorem 2：
-- 设 n 为正整数，i ∈ {1,2,3}。则 |PS^{(i)}_{2n+1}| = (2n+1) * |PS^{(i)}_{2n}|，
-- 其中 PS^{(i)}_m := EE^{(i)}_m ∩ PS_m，PS_m 为 S_m 中的完全平方置换集合。
-- EE^{(i)}_m 的分类与 Theorem 1 中一致。

def fullType {m : ℕ} (σ : Equiv.Perm (Fin m)) : Multiset ℕ := σ.partition.parts

def evenCycleCount {m : ℕ} (σ : Equiv.Perm (Fin m)) : ℕ :=
  ((fullType σ).filter (fun k => k % 2 = 0)).card

def inEE {m : ℕ} (σ : Equiv.Perm (Fin m)) : Prop := evenCycleCount σ % 2 = 0

def inPS {m : ℕ} (σ : Equiv.Perm (Fin m)) : Prop :=
  ∃ u : Equiv.Perm (Fin m), u ^ 2 = σ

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

def psType (i m : ℕ) (σ : Equiv.Perm (Fin m)) : Prop := eeType i m σ ∧ inPS σ

noncomputable def psCount (m i : ℕ) : ℕ := Nat.card {σ : Equiv.Perm (Fin m) // psType i m σ}

def claim_1 : Prop :=
  ∀ (n : ℕ) (_hn : 0 < n) (i : ℕ) (_hi : 1 ≤ i) (_hi3 : i ≤ 3),
    psCount (2 * n + 1) i = (2 * n + 1) * psCount (2 * n) i

end Audit.A5831s4
