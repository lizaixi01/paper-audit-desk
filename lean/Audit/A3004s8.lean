import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3004s8

def claim_1 : Prop :=
  ∀ (k : ℕ) (R : Type*) [CommRing R]
    (f : MvPolynomial (Fin k) R),
  let A := ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : R) • MvPolynomial.rename σ f
  ∀ τ : Equiv.Perm (Fin k), MvPolynomial.rename τ A = (Equiv.Perm.sign τ : R) • A

end Audit.A3004s8
