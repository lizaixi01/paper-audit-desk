import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5277s16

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
        ∀ j, ∃ (t : ℕ) (Q : ℕ → ℝ),
          Q 0 = alphaCheck j ∧
          Q t = alphaHat j ∧
          (∀ k, k < t → Q k < Q (k + 1)) ∧
          (∀ k, 1 ≤ k → k ≤ t → ∃ i, Q k = A i j) ∧
          ((Finset.univ.filter fun i => alphaCheck j < A i j).image
            fun i => A i j).card = t ∧
          (t = 0 → alphaCheck j = alphaHat j)

end Audit.A5277s16
