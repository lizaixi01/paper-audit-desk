import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5277s18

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
        ∀ (t : Fin n → ℕ) (Q : Fin n → ℕ → ℝ),
          (∀ j, Q j 0 = alphaCheck j) →
          (∀ j, Q j (t j) = alphaHat j) →
          (∀ j k, k < t j → Q j k < Q j (k + 1)) →
          (∀ j k, 1 ≤ k → k ≤ t j → ∃ i, Q j k = A i j) →
          (∀ j, ((Finset.univ.filter fun i => alphaCheck j < A i j).image
            fun i => A i j).card = t j) →
          ∀ (x : Fin n → ℝ),
            (∃ (kf : Fin n → ℕ),
              (∀ j, alphaCheck j = alphaHat j → kf j = 0) ∧
              (∀ j, alphaCheck j ≠ alphaHat j → 1 ≤ kf j ∧ kf j ≤ t j) ∧
              (∀ j, 0 ≤ x j ∧ x j ≤ 1) ∧
              (∀ j, alphaCheck j = alphaHat j → x j = Q j 0) ∧
              (∀ j, alphaCheck j ≠ alphaHat j →
                Q j (kf j - 1) ≤ x j ∧ x j ≤ Q j (kf j)) ∧
              ∀ i, ∑ j, min (A i j) (x j) = b i) ↔
            ((∀ j, 0 ≤ x j ∧ x j ≤ 1) ∧
              (∀ i, ∑ j, min (A i j) (x j) = b i) ∧
              ∀ (y : Fin n → ℝ),
                ((∀ j, 0 ≤ y j ∧ y j ≤ 1) ∧
                  ∀ i, ∑ j, min (A i j) (y j) = b i) →
                (∀ j, y j ≤ x j) → y = x)

end Audit.A5277s18
