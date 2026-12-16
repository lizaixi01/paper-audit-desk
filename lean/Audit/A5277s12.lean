import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5277s12

def claim_1: Prop :=
  ∀ (m n : ℕ), 0 < m → 0 < n →
    ∀ (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ),
      (∀ i j, 0 ≤ A i j ∧ A i j ≤ 1) →
      (∀ i, 0 < b i) →
      (∃ (x0 : Fin n → ℝ),
        (∀ j, 0 ≤ x0 j ∧ x0 j ≤ 1) ∧
        ∀ i, ∑ j, min (A i j) (x0 j) = b i) →
      ∀ (x : Fin n → ℝ),
        ((∀ j, 0 ≤ x j ∧ x j ≤ 1) ∧
          ∀ i, ∑ j, min (A i j) (x j) = b i) ↔
        ∃ (xMin xMax : Fin n → ℝ),
          (∀ j, 0 ≤ xMin j ∧ xMin j ≤ 1) ∧
          (∀ i, ∑ j, min (A i j) (xMin j) = b i) ∧
          (∀ (y : Fin n → ℝ),
            ((∀ j, 0 ≤ y j ∧ y j ≤ 1) ∧
              ∀ i, ∑ j, min (A i j) (y j) = b i) →
            (∀ j, y j ≤ xMin j) → y = xMin) ∧
          (∀ j, 0 ≤ xMax j ∧ xMax j ≤ 1) ∧
          (∀ i, ∑ j, min (A i j) (xMax j) = b i) ∧
          (∀ (y : Fin n → ℝ),
            ((∀ j, 0 ≤ y j ∧ y j ≤ 1) ∧
              ∀ i, ∑ j, min (A i j) (y j) = b i) →
            (∀ j, xMax j ≤ y j) → y = xMax) ∧
          (∀ j, xMin j ≤ x j ∧ x j ≤ xMax j)

end Audit.A5277s12
