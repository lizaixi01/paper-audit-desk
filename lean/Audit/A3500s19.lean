import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3500s19

open scoped BigOperators Matrix

def coordinateVariation {n : ℕ} (U : Set (Fin n → Bool)) : Set (Fin n) :=
  {i | ∃ u ∈ U, ∃ v ∈ U, u i ≠ v i}
def claim_1 : Prop :=
  ∀ n : ℕ, ∀ u v : Fin n → Bool,
    coordinateVariation ({u,v} : Set (Fin n → Bool)) = {i | u i ≠ v i}

end Audit.A3500s19
