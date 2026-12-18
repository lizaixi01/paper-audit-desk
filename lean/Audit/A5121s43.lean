import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5121s43

open Finset
open scoped Classical

private noncomputable def columnSpan {F J : Type} [Field F] {k : ℕ}
    (C : J → Fin k → F) (A : Finset J) : Submodule F (Fin k → F) :=
  Submodule.span F (C '' (A : Set J))

private noncomputable def columnRank {F J : Type} [Field F] {k : ℕ}
    (C : J → Fin k → F) (A : Finset J) : ℕ :=
  Module.finrank F (columnSpan C A)

private noncomputable def encodedWeight {F J : Type} [Field F] [Fintype J] {k : ℕ}
    (C : J → Fin k → F) (v : Fin k → F) : ℕ :=
  (univ.filter fun j => (C j ⬝ᵥ v) ≠ 0).card

private noncomputable def locallyRecoverable {F J : Type} [Field F] [Fintype J] [DecidableEq J] {k : ℕ}
    (C : J → Fin k → F) (r : ℕ) : Finset J :=
  univ.filter fun j => ∃ A : Finset J, j ∉ A ∧ A.card ≤ r ∧ C j ∈ columnSpan C A

private def dependencyEdge {F J : Type} [Field F] {k : ℕ} (C : J → Fin k → F) (r : ℕ)
    (A : Finset J) : Prop :=
  A.card ≤ r + 1 ∧ A.Nonempty ∧
    ∃ c : J → F, (∀ j ∈ A, c j ≠ 0) ∧ (∑ j ∈ A, c j • C j) = 0

private def completeStep {F J : Type} [Field F] [DecidableEq J] {k : ℕ}
    (C : J → Fin k → F) (r : ℕ) (A B E : Finset J) : Prop :=
  columnRank C A + 2 ≤ k ∧ dependencyEdge C r E ∧
    (E \ A).Nonempty ∧ B = A ∪ E ∧ columnRank C B < k

private noncomputable def rankGain {F J : Type} [Field F] {k : ℕ}
    (C : J → Fin k → F) (S : ℕ → Finset J) (i : ℕ) : ℕ :=
  columnRank C (S (i + 1)) - columnRank C (S i)

set_option maxHeartbeats 100000 in
def claim_1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (J : Type) [Fintype J] [DecidableEq J]
    (k d r l : ℕ) (C : J → Fin k → F) (S E : ℕ → Finset J),
    Function.Injective C → 0 < k → 0 < d → columnRank C univ = k →
    (∀ v : Fin k → F, v ≠ 0 → d ≤ encodedWeight C v) →
    (∃ v : Fin k → F, v ≠ 0 ∧ encodedWeight C v = d) →
    0 < r → columnRank C (locallyRecoverable C r) = k →
    S 0 = ∅ → (∀ i : Fin l, completeStep C r (S i.val) (S (i.val + 1)) (E i.val)) →
    columnRank C (S l) + 2 ≤ k → dependencyEdge C r (E l) → ((E l) \ S l).Nonempty →
    columnRank C (S l ∪ E l) = k → (∃ A ⊂ E l, S (l + 1) = S l ∪ A) →
    columnRank C (S (l + 1)) = k - 1 →
      let lower := (∑ i ∈ range l, (rankGain C S i + 1)) + rankGain C S l
      k ⌈/⌉ r ≤ l + 1 ∧
      (∑ i ∈ range (l + 1), ((S (i + 1)).card - (S i).card)) = (S (l + 1)).card ∧
      lower ≤ (S (l + 1)).card ∧ lower = k + k ⌈/⌉ r - 2

end Audit.A5121s43
