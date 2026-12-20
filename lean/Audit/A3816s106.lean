import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3816s106

open scoped BigOperators

def secondOrder (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  ∑ p : Equiv.Perm (Fin n), (↑(Equiv.Perm.sign p) : ℤ) • ∏ i, A i (p i)
def claim_1 : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ), secondOrder n A = A.det

end Audit.A3816s106
