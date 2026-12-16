import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5277s2

def claim_1: Prop :=
  ∀ (m n : ℕ), 0 < m → 0 < n →
    ∀ (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ) (x1 x2 x : Fin n → ℝ),
      (∀ i j, 0 ≤ A i j ∧ A i j ≤ 1) →
      (∀ i, 0 < b i) →
      (∀ j, 0 ≤ x1 j ∧ x1 j ≤ 1) →
      (∀ j, 0 ≤ x2 j ∧ x2 j ≤ 1) →
      (∀ j, 0 ≤ x j ∧ x j ≤ 1) →
      (∀ i, ∑ j, min (A i j) (x1 j) = b i) →
      (∀ i, ∑ j, min (A i j) (x2 j) = b i) →
      (∀ j, x1 j ≤ x j ∧ x j ≤ x2 j) →
      ∀ i, ∑ j, min (A i j) (x j) = b i

end Audit.A5277s2
