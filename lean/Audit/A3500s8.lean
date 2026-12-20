import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3500s8

open scoped BigOperators

def difference {n : ℕ} (x y : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun i => x i ≠ y i)
def claim_1 : Prop :=
  ∀ (n : ℕ) (a b c : Fin n → Bool),
    difference a c = symmDiff (difference a b) (difference b c)

end Audit.A3500s8
