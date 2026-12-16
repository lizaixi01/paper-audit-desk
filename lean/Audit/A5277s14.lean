import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5277s14

def claim_1: Prop :=
  ∀ (m n : ℕ), 0 < m → 0 < n →
    ∀ (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ),
      (∀ i j, 0 ≤ A i j ∧ A i j ≤ 1) →
      (∀ i, 0 < b i) →
      ∀ (alphaCheck alphaHat : Fin n → ℝ),
        (∀ j, 0 ≤ alphaCheck j ∧
          (∀ i, b i - ∑ k ∈ Finset.univ.erase j, A i k ≤ alphaCheck j) ∧
          (alphaCheck j = 0 ∨
            ∃ i, alphaCheck j = b i - ∑ k ∈ Finset.univ.erase j, A i k)) →
        (∀ j, (∀ i, A i j ≤ alphaHat j) ∧ ∃ i, A i j = alphaHat j) →
        ∀ (x : Fin n → ℝ),
          (∀ j, 0 ≤ x j ∧ x j ≤ 1) →
          (∀ i, ∑ j, min (A i j) (x j) = b i) →
          (∀ (y : Fin n → ℝ),
            ((∀ j, 0 ≤ y j ∧ y j ≤ 1) ∧
              ∀ i, ∑ j, min (A i j) (y j) = b i) →
            (∀ j, y j ≤ x j) → y = x) →
          ∀ j, alphaCheck j ≤ x j ∧ x j ≤ alphaHat j

end Audit.A5277s14
