import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3816s87

open scoped BigOperators

def claim_1 : Prop :=
  ∀ n : ℕ, ∀ S : (Fin n → ℤ) → Prop,
    (∃ x, S x ∧ ∀ i, 0 < x i) ↔
      ∃ (x a b c d : Fin n → ℤ), S x ∧ ∀ i, x i=(a i)^2+(b i)^2+(c i)^2+(d i)^2+1

end Audit.A3816s87
