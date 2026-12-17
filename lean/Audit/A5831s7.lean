import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5831s7

open scoped BigOperators

-- 论文 2407.07366 Lemma 4.1：
-- 设 n, c 为正整数且 c < n，A 是 [2n+1] 的子集且 |A| = 2c+1。
-- 记 EE^{(3):A}_{2n+1} = {η ∈ EE^{(3)}_{2n+1} : A_η = A}，
-- 其中 A_η 是 η 的所有奇长度循环中元素组成的集合。
-- 则 EE^{(3):A}_{2n+1} ≅ EE^{(1)}_{2n-2c} × EE^{(2)}_{2c+1}。
-- 元素 i 位于奇长度循环中，等价于存在 k 使 η^(2k+1) i = i。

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

noncomputable def oddCycleElems {m : ℕ} (σ : Equiv.Perm (Fin m)) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter (fun i => ∃ k : ℕ, (σ ^ (2 * k + 1)) i = i)

def claim_1 : Prop :=
  ∀ (n c : ℕ) (_hc : 0 < c) (_hcn : c < n) (A : Finset (Fin (2 * n + 1))),
    A.card = 2 * c + 1 →
      Nonempty
        ({η : Equiv.Perm (Fin (2 * n + 1)) // eeType 3 (2 * n + 1) η ∧ oddCycleElems η = A} ≃
          ({σ : Equiv.Perm (Fin (2 * n - 2 * c)) // eeType 1 (2 * n - 2 * c) σ} ×
            {τ : Equiv.Perm (Fin (2 * c + 1)) // eeType 2 (2 * c + 1) τ}))

end Audit.A5831s7
