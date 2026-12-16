import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s41

def sortedVals {n : ℕ} (A : Finset (Fin n)) : List ℕ :=
  (A.sort (· ≤ ·)).map Fin.val

def precedes {n : ℕ} (A B : Finset (Fin n)) : Prop :=
  A ≠ B ∧ A.card = B.card ∧ ∀ i : ℕ, (sortedVals A).getD i 0 ≤ (sortedVals B).getD i 0

def isInitial {n : ℕ} (Fam : Finset (Finset (Fin n))) : Prop :=
  ∀ B ∈ Fam, ∀ A : Finset (Fin n), precedes A B → A ∈ Fam

def nuAtMost {n : ℕ} (Fam : Finset (Finset (Fin n))) (s : ℕ) : Prop :=
  ∀ M : Finset (Finset (Fin n)), M ⊆ Fam →
    (∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) → M.card ≤ s

def initialSeg (n s : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun x => x.val < s + 1

def famAt {n : ℕ} (Fam : Finset (Finset (Fin n))) (s : ℕ) (S : Finset (Fin n)) :
    Finset (Finset (Fin n)) :=
  (Fam.filter fun A => A ∩ initialSeg n s = S).image fun A => A \ S

def singletonFin (n j : ℕ) : Finset (Fin n) :=
  if h : j < n then {⟨j, h⟩} else ∅

def claim_1 : Prop :=
  ∀ (n k s : ℕ) (Fam : Finset (Finset (Fin n))),
    0 < n → 0 < k → 0 < s → n ≥ k * (s + 1) →
    (∀ A ∈ Fam, A.card = k) →
    isInitial Fam →
    nuAtMost Fam s →
    (Finset.range (s + 1)).sum (fun j => (famAt Fam s (singletonFin n j)).card) +
      (famAt Fam s ∅).card ≤
        s * Nat.choose (n - s - 1) (k - 1)

end Audit.A3526s41
