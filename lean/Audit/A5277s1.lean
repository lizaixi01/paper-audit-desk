import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A5277s1

def claim_1: Prop :=
  ∀ (m n : ℕ) (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ) (x : Fin n → ℝ),
    (∀ i j, 0 ≤ A i j ∧ A i j ≤ 1) →
    (∀ j, 0 ≤ x j ∧ x j ≤ 1) →
    (∀ i, 0 < b i) →
    (∀ i, ∑ j, min (A i j) (x j) = b i) →
    (∃ j, 0 < x j) ∧
    (∀ i j, x j ≥ b i - ∑ k ∈ Finset.univ.erase j, min (A i k) (x k) ∧
      b i - ∑ k ∈ Finset.univ.erase j, min (A i k) (x k) ≥
        b i - ∑ k ∈ Finset.univ.erase j, A i k) ∧
    (∀ i j, A i j ≥ b i - ∑ k ∈ Finset.univ.erase j, min (A i k) (x k) ∧
      b i - ∑ k ∈ Finset.univ.erase j, min (A i k) (x k) ≥
        b i - ∑ k ∈ Finset.univ.erase j, A i k)

end Audit.A5277s1
