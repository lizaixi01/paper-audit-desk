import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3561s5

def IsMonomialPoly {n : ℕ} {K : Type*} [Field K]
    (p : MvPolynomial (Fin n) K) : Prop :=
  ∃ (s : Fin n →₀ ℕ) (a : K), p = MvPolynomial.monomial s a

def IsMonomialIdeal {n : ℕ} {K : Type*} [Field K]
    (I : Ideal (MvPolynomial (Fin n) K)) : Prop :=
  ∃ S : Set (MvPolynomial (Fin n) K),
    (∀ p ∈ S, IsMonomialPoly p) ∧ I = Ideal.span S

def associatedPrimesSet (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] :
    Set (Ideal R) :=
  {p | p.IsPrime ∧ ∃ m : M, {r : R | r • m = 0} = (p : Set R)}

abbrev powerQuotientModule (R : Type*) [CommRing R] (I : Ideal R) (t : ℕ) : Type _ :=
  ((I ^ (t - 1) : Ideal R) : Submodule R R) ⧸
    Submodule.comap ((I ^ (t - 1) : Ideal R) : Submodule R R).subtype
      ((I ^ t : Ideal R) : Submodule R R)

def claim_1 : Prop :=
  ∀ (K : Type*) [Field K] (n : ℕ) (I : Ideal (MvPolynomial (Fin n) K)),
    IsMonomialIdeal I →
    ∀ t : ℕ,
      associatedPrimesSet (MvPolynomial (Fin n) K)
        (powerQuotientModule (MvPolynomial (Fin n) K) I t) =
      associatedPrimesSet (MvPolynomial (Fin n) K)
        (MvPolynomial (Fin n) K ⧸ (I ^ t : Ideal (MvPolynomial (Fin n) K)))

end Audit.A3561s5
