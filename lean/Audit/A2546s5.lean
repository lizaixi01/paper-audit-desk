import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2546s5

def claim_1 : Prop :=
  ∀ n : ℕ, 0 < n → 4 ∣ n →
    ∀ K : Finset (Finset ℕ),
      (∀ A ∈ K, A ⊆ Finset.Icc 1 n ∧ A.card = n / 2) →
      (∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≠ n / 4) →
      (K.card : ℝ) ≤ (1.99 : ℝ) ^ n

end Audit.A2546s5
