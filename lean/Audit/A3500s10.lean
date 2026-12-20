import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3500s10

open scoped BigOperators

def varied {n : ℕ} (S : Finset (Fin n → Bool)) : Finset (Fin n) :=
  Finset.univ.filter (fun i => ∃ u ∈ S, ∃ v ∈ S, u i ≠ v i)
def claim_1 : Prop :=
  ∀ n : ℕ, Monotone (varied (n:=n))

end Audit.A3500s10
