import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3713s39

def HasLoc {K : Type} [Field K] {k n : ℕ}
    (pts : Fin n → (Fin k → K)) (target : Fin k → K) (l : ℕ) : Prop :=
  ∃ L : Finset (Fin n), L.card = l ∧ ∃ coeff : Fin n → K,
    target = ∑ i ∈ L, coeff i • pts i

def IsLoc {K : Type} [Field K] {k n : ℕ}
    (pts : Fin n → (Fin k → K)) (target : Fin k → K) (l : ℕ) : Prop :=
  HasLoc pts target l ∧ ∀ m : ℕ, HasLoc pts target m → l ≤ m

def claim_1 : Prop :=
  ∀ (K : Type) [Field K] (k n r : ℕ) (pts : Fin n → (Fin k → K))
    (I Cp Cpp : Finset (Fin n)) (R : Fin (k / r) → Finset (Fin n)),
    Disjoint I Cp →
    Disjoint I Cpp →
    Disjoint Cp Cpp →
    (∀ j : Fin (k / r), R j ⊆ I ∪ Cp) →
    (∀ i : Fin n, i ∈ I ∪ Cp → ∃ j : Fin (k / r), i ∈ R j) →
    (∀ j1 j2 : Fin (k / r), j1 ≠ j2 → Disjoint (R j1) (R j2)) →
    ∀ ipp : Fin n, ipp ∈ Cpp → ∀ l : ℕ, IsLoc pts (pts ipp) l →
      ∃ L : Finset (Fin n), L.card = l ∧ ∃ coeff : Fin n → K,
        pts ipp = ∑ i ∈ L, coeff i • pts i

end Audit.A3713s39
