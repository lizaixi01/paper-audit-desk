import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A4259s4

def claim_1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, 0 < N ∧
    ∀ A : Finset (ℕ × ℕ),
      A ⊆ (Finset.Icc 1 N).product (Finset.Icc 1 N) →
      δ * (N : ℝ) ^ 2 ≤ (A.card : ℝ) →
      ∃ x y d : ℕ, 0 < d ∧ (x, y) ∈ A ∧ (x + d, y) ∈ A ∧ (x, y + d) ∈ A

end Audit.A4259s4
