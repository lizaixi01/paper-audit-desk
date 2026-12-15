import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A3561s5

def IsMonomialIdeal {K : Type*} {n : ℕ} [Field K]
    (I : Ideal (MvPolynomial (Fin n) K)) : Prop :=
  ∃ s : Fin n →₀ ℕ, I = Ideal.span {MvPolynomial.monomial s 1}

def AssociatedOfQuotient {R : Type*} [CommRing R]
    (A B : Ideal R) : Set (Ideal R) :=
  {p | p.IsPrime ∧ B ≤ p ∧ ∃ c : R, ∀ x : R, x ∈ p ↔ x * c ∈ A}

def claim_1 : Prop :=
  ∀ (K : Type*) [Field K] (n : ℕ)
    (I : Ideal (MvPolynomial (Fin n) K)),
    IsMonomialIdeal I →
      ∀ t : ℕ,
        AssociatedOfQuotient (I ^ (t - 1)) (I ^ t) =
          AssociatedOfQuotient (I ^ t) (I ^ t)

end Audit.A3561s5
