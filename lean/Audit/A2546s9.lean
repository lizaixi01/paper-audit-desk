import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2546s9

def IsCut {m : ℕ} (k : ℕ) (A B : Finset (Fin m)) : Prop :=
  Disjoint A B ∧ A ∪ B = Finset.univ ∧ A.card = 2 * k ∧ B.card = 2 * k

def S {m : ℕ} (A B : Finset (Fin m)) : Finset (Fin m × Fin m) :=
  (A ×ˢ B ∪ B ×ˢ A).filter (fun p => p.1 ≠ p.2)

def claim_1 : Prop :=
  ∀ (k : ℕ), IsPrimePow k →
    ∀ (A B C D : Finset (Fin (4 * k))),
      IsCut k A B → IsCut k C D →
        (S A B ∩ S C D).card = (A ∩ C).card ^ 2 + (2 * k - (A ∩ C).card) ^ 2 ∧
        (∀ (E F : Finset (Fin (4 * k))), IsCut k E F →
          2 * k ^ 2 ≤ (S A B ∩ S C D).card) ∧
        ((A ∩ C).card = k ↔ (S A B ∩ S C D).card = 2 * k ^ 2)

end Audit.A2546s9
