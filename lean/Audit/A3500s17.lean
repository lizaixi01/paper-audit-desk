import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3500s17

open scoped BigOperators Matrix

def claim_1 : Prop :=
  ∀ n : ℕ, Nat.card (Fin n → Bool) = 2^n

end Audit.A3500s17
