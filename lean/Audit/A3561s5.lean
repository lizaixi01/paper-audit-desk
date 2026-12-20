import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3561s5

open scoped BigOperators

def monomialIdeal {V K : Type} [Field K] (I : Ideal (MvPolynomial V K)) : Prop :=
  ∃ E : Set (V →₀ ℕ), I = Ideal.span ((fun a => MvPolynomial.monomial a (1:K)) '' E)
def claim_1 : Prop := ∀ (V : Type) [Fintype V] [DecidableEq V] (K : Type) [Field K] (I : Ideal (MvPolynomial V K)) (t : ℕ),
  monomialIdeal I → 1≤t →
  associatedPrimes (MvPolynomial V K) ((I^(t-1):Ideal (MvPolynomial V K)) ⧸ (Submodule.comap (Submodule.subtype (I^(t-1))) (I^t))) =
    associatedPrimes (MvPolynomial V K) (MvPolynomial V K ⧸ I^t)

end Audit.A3561s5
