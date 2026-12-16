import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5277s13

def claim_1: Prop :=
  ∀ (m n : ℕ), 0 < m → 0 < n →
    ∀ (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ),
      (∀ i j, 0 ≤ A i j ∧ A i j ≤ 1) →
      (∀ i, 0 < b i) →
      ∀ (alphaHat : Fin n → ℝ),
        (∀ j, (∀ i, A i j ≤ alphaHat j) ∧ ∃ i, A i j = alphaHat j) →
        ∀ (x : Fin n → ℝ),
          (∀ j, 0 ≤ x j ∧ x j ≤ 1) →
          (∀ i, ∑ j, min (A i j) (x j) = b i) →
          (((∀ j, 0 ≤ x j ∧ x j ≤ 1) ∧
            (∀ i, ∑ j, min (A i j) (x j) = b i) ∧
            ∀ (y : Fin n → ℝ),
              ((∀ j, 0 ≤ y j ∧ y j ≤ 1) ∧
                ∀ i, ∑ j, min (A i j) (y j) = b i) →
              (∀ j, y j ≤ x j) → y = x) ↔
          ∀ j, x j ≤ alphaHat j)

end Audit.A5277s13
