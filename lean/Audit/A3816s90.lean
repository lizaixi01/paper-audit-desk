import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3816s90

open scoped BigOperators

def diagonalTensor {n : ℕ} (A : Fin n → Fin n → ℝ)
    (i j k l : Fin n) : ℝ := if i=k ∧ j=l then A i j else 0
def claim_1 : Prop :=
  ∀ (n : ℕ) (A : Fin n → Fin n → ℝ),
    (∀ i j, A i j = A j i) →
    ((∀ x : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, ∑ k, ∑ l, diagonalTensor A i j k l*x i*x j*x k*x l) ↔
      ∀ y : Fin n → ℝ, (∀ i, 0 ≤ y i) → 0 ≤ ∑ i, ∑ j, A i j*y i*y j)

end Audit.A3816s90
