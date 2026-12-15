import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s7

def ksets (m k : ℕ) : Set (Finset ℕ) :=
  {A | A.card = k ∧ ∀ x ∈ A, 1 ≤ x ∧ x ≤ m}

def precedes (A B : Finset ℕ) : Prop :=
  A ≠ B ∧ List.Forall₂ (· ≤ ·) (A.sort (· ≤ ·)) (B.sort (· ≤ ·))

def isInitial (m k : ℕ) (G : Set (Finset ℕ)) : Prop :=
  G ⊆ ksets m k ∧ ∀ F ∈ G, ∀ g ∈ ksets m k, precedes g F → g ∈ G

def shadow (k : ℕ) (G : Set (Finset ℕ)) : Set (Finset ℕ) :=
  {H | H.card = k - 1 ∧ ∃ g ∈ G, H ⊆ g}

def matchingNumLE (s : ℕ) (G : Set (Finset ℕ)) : Prop :=
  ∀ f : Fin (s + 1) → Finset ℕ, (∀ i, f i ∈ G) →
    (∀ i j, i ≠ j → Disjoint (f i) (f j)) → False

def claim_1 : Prop :=
  ∀ (m k s : ℕ), ∀ G : Set (Finset ℕ),
    isInitial m k G →
    matchingNumLE s (shadow k G) →
    ∀ F ∈ G, ∃ i : ℕ, 1 ≤ i ∧ i < k ∧
      (F ∩ Finset.Icc 1 (i * (s + 1) - 1)).card ≥ i + 1

end Audit.A3526s7
