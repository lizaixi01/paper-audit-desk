import Mathlib

set_option autoImplicit false

namespace Audit.A2546s4

def claim_1 : Prop :=
  ∀ (k n : ℕ), IsPrimePow k → n = 4 * k →
    ∀ (K : Finset (Finset (Fin n))),
      (∀ A ∈ K, A.card = n / 2) →
      (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≠ n / 4) →
      K.card ≤ 2 * Nat.choose (n - 1) (n / 4 - 1)

end Audit.A2546s4
