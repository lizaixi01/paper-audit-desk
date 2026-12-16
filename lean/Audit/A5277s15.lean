import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5277s15

def claim_1: Prop :=
  ∀ (m n : ℕ), 0 < m → 0 < n →
    ∀ (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ),
      (∀ i j, 0 ≤ A i j ∧ A i j ≤ 1) →
      (∀ i, 0 < b i) →
      ∀ (alphaCheck : Fin n → ℝ),
        (∀ j, 0 ≤ alphaCheck j ∧
          (∀ i, b i - ∑ k ∈ Finset.univ.erase j, A i k ≤ alphaCheck j) ∧
          (alphaCheck j = 0 ∨
            ∃ i, alphaCheck j = b i - ∑ k ∈ Finset.univ.erase j, A i k)) →
        (∀ j, 0 ≤ alphaCheck j ∧ alphaCheck j ≤ 1) →
        (∀ i, ∑ j, min (A i j) (alphaCheck j) = b i) →
        ((∀ j, 0 ≤ alphaCheck j ∧ alphaCheck j ≤ 1) ∧
          (∀ i, ∑ j, min (A i j) (alphaCheck j) = b i) ∧
          ∀ (y : Fin n → ℝ),
            ((∀ j, 0 ≤ y j ∧ y j ≤ 1) ∧
              ∀ i, ∑ j, min (A i j) (y j) = b i) →
            (∀ j, y j ≤ alphaCheck j) → y = alphaCheck) ∧
        ∀ (y : Fin n → ℝ),
          ((∀ j, 0 ≤ y j ∧ y j ≤ 1) ∧
            (∀ i, ∑ j, min (A i j) (y j) = b i) ∧
            ∀ (z : Fin n → ℝ),
              ((∀ j, 0 ≤ z j ∧ z j ≤ 1) ∧
                ∀ i, ∑ j, min (A i j) (z j) = b i) →
              (∀ j, z j ≤ y j) → z = y) →
          y = alphaCheck

end Audit.A5277s15
