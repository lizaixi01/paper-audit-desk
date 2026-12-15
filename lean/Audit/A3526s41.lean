import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s41

def orderedElems {n : ℕ} (F : Finset (Fin n)) : List (Fin n) :=
  F.sort (· ≤ ·)

def precedes {n : ℕ} (G F : Finset (Fin n)) : Prop :=
  G ≠ F ∧ List.Forall₂ (· ≤ ·) (orderedElems G) (orderedElems F)

def initialFamily {n : ℕ} (ℱ : Finset (Finset (Fin n))) : Prop :=
  ∀ ⦃G F : Finset (Fin n)⦄, F ∈ ℱ → precedes G F → G ∈ ℱ

def matchingNumberAtMost {n : ℕ} (s : ℕ) (ℱ : Finset (Finset (Fin n))) : Prop :=
  ¬ ∃ A : Fin (s + 1) → Finset (Fin n),
    (∀ i, A i ∈ ℱ) ∧ ∀ i j : Fin (s + 1), i ≠ j → Disjoint (A i) (A j)

def emb {n s : ℕ} (h : s + 1 ≤ n) (S : Finset (Fin (s + 1))) : Finset (Fin n) :=
  S.image (Fin.castLE h)

def initSeg {n s : ℕ} (h : s + 1 ≤ n) : Finset (Fin n) :=
  emb h Finset.univ

def restrictedFamily {n s : ℕ} (h : s + 1 ≤ n)
    (ℱ : Finset (Finset (Fin n))) (S : Finset (Fin (s + 1))) :
    Finset (Finset (Fin n)) :=
  (ℱ.filter fun F => F ∩ initSeg h = emb h S).image fun F => F \ emb h S

def claim_1 : Prop :=
  ∀ n k s : ℕ,
    1 ≤ k ∧ 1 ≤ s ∧ k * (s + 1) ≤ n →
    ∀ ℱ : Finset (Finset (Fin n)),
      initialFamily ℱ →
      matchingNumberAtMost s ℱ →
      ∀ h : s + 1 ≤ n,
        (∑ i : Fin (s + 1), (restrictedFamily h ℱ {i}).card) +
            (restrictedFamily h ℱ ∅).card ≤
          s * (n - s - 1).choose (k - 1)

end Audit.A3526s41
