import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3816s99

open scoped BigOperators

def claim_1 : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ),
    A.det = 0 ↔ ∃ x y : Fin n → ℂ, x ≠ 0 ∧ y ≠ 0 ∧
      Matrix.vecMul x A = 0 ∧ Matrix.mulVec A y = 0

end Audit.A3816s99
