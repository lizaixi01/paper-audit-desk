import Mathlib

set_option autoImplicit false

namespace Audit.A2546s2

def claim_1 : Prop :=
  ∀ (n k t : ℕ) (K : Finset (Finset (Fin n))), 0 < n →
    (∀ A ∈ K, A.card = k) →
    (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card = t) →
    ∃ c : Finset (Fin n) → Fin n,
      ∀ A ∈ K, ∀ B ∈ K, A ≠ B → c A = c B → (A ∩ B).card = t + 1

end Audit.A2546s2
