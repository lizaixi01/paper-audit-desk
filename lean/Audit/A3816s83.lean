import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3816s83

open scoped BigOperators

def claim_1 : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ),
    (∃ k : ℕ, 0 < k ∧ A ^ k = 0) ↔ IsNilpotent A

end Audit.A3816s83
