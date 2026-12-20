import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A8936

def claim_1 : Prop :=
  ∃ c K : ℝ, 0 < c ∧ 0 < K ∧
    ∀ (N : ℕ) (A : Finset ℕ), 2 ≤ N → A ⊆ Finset.Icc 1 N →
      (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + y = 2 * z → x = y) →
      (A.card : ℝ) ≤ K * (N : ℝ) / (Real.log (N : ℝ)) ^ (1 + c)

end Audit.A8936
