import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5277s17

def claim_1: Prop :=
  ∀ (m n : ℕ), 0 < m → 0 < n →
    ∀ (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ),
      (∀ i j, 0 ≤ A i j ∧ A i j ≤ 1) →
      (∀ i, 0 < b i) →
      (∀ i, ∑ j, min (A i j) (1 : ℝ) = b i) →
      ((0 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 ∧
        (∀ i, ∑ j, min (A i j) (1 : ℝ) = b i) ∧
        ∀ (y : Fin n → ℝ),
          ((∀ j, 0 ≤ y j ∧ y j ≤ 1) ∧
            ∀ i, ∑ j, min (A i j) (y j) = b i) →
          (∀ j, (1 : ℝ) ≤ y j) → y = fun _ => 1) ∧
      ∀ (y : Fin n → ℝ),
        ((∀ j, 0 ≤ y j ∧ y j ≤ 1) ∧
          (∀ i, ∑ j, min (A i j) (y j) = b i) ∧
          ∀ (z : Fin n → ℝ),
            ((∀ j, 0 ≤ z j ∧ z j ≤ 1) ∧
              ∀ i, ∑ j, min (A i j) (z j) = b i) →
            (∀ j, y j ≤ z j) → z = y) →
        y = fun _ => 1

end Audit.A5277s17
