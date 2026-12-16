import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3526s7

def precedes (A B : Finset ℕ) : Prop :=
  A ≠ B ∧ A.card = B.card ∧ List.Forall₂ (· ≤ ·) (A.sort (· ≤ ·)) (B.sort (· ≤ ·))

def immShadow (k : ℕ) (G : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  G.biUnion fun F => F.powersetCard (k - 1)

def hasMatchingOfCard (F : Finset (Finset ℕ)) (n : ℕ) : Prop :=
  ∃ M : Finset (Finset ℕ), M ⊆ F ∧ (∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) ∧ M.card = n

def matchingNumberLE (F : Finset (Finset ℕ)) (s : ℕ) : Prop :=
  ∀ n, hasMatchingOfCard F n → n ≤ s

def isInitial (m k : ℕ) (G : Finset (Finset ℕ)) : Prop :=
  (∀ F ∈ G, F ⊆ Finset.Icc 1 m ∧ F.card = k) ∧
  (∀ F ∈ G, ∀ A : Finset ℕ, A.card = k → A ⊆ Finset.Icc 1 m → precedes A F → A ∈ G)

def claim_1 : Prop :=
  ∀ m k s : ℕ,
    ∀ G : Finset (Finset ℕ),
      isInitial m k G →
      matchingNumberLE (immShadow k G) s →
      ∀ F ∈ G, ∃ i : ℕ, 1 ≤ i ∧ i < k ∧
        (F ∩ Finset.Icc 1 (i * (s + 1) - 1)).card ≥ i + 1

end Audit.A3526s7
