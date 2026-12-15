import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3755s9

open scoped BigOperators

noncomputable def supportRank {Fq : Type*} [Field Fq] {n k : ℕ}
    (c : Fin n → (Fin k → Fq)) (S : Finset (Fin n)) : ℕ :=
  Module.finrank Fq (Submodule.span Fq {x | ∃ i ∈ S, c i = x})

def hasLocalityR {Fq : Type*} [Field Fq] {n k r : ℕ}
    (c : Fin n → (Fin k → Fq)) : Prop :=
  ∀ i : Fin n, ∃ S : Finset (Fin n), i ∈ S ∧ S.card ≤ r + 1 ∧
    ∃ μ : Fin n → Fq, (∀ j ∈ S, μ j ≠ 0) ∧
      ∑ j ∈ S, μ j • c j = 0

def isLinearCode {Fq : Type*} [Field Fq] {n k d : ℕ}
    (c : Fin n → (Fin k → Fq)) : Prop :=
  supportRank c Finset.univ = k ∧
    ∀ S : Finset (Fin n), supportRank c S ≤ k - 1 → S.card ≤ n - d

def claim_1 : Prop :=
  ∀ (n k r d : ℕ) (Fq : Type*) [Field Fq],
    2 < d → d < r + 3 → r ∣ k → n = k + k / r + d - 2 →
    ∀ c : Fin n → (Fin k → Fq),
      ¬(isLinearCode (d := d) c ∧ hasLocalityR (r := r) c)

end Audit.A3755s9
