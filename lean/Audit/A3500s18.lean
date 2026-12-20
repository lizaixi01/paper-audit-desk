import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3500s18

open scoped BigOperators

def changed {n : ℕ} (x y : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun j => x j ≠ y j)
def claim_1 : Prop :=
  ∀ (n : ℕ) (v : Fin n → Bool) (i : Fin n),
    changed v (Function.update v i (!v i)) = {i}

end Audit.A3500s18
