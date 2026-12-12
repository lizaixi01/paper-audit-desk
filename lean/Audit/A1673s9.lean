import Mathlib

set_option autoImplicit false

namespace Audit.A1673s9

noncomputable def monomialPrimeIdeal {n : Nat} {K : Type*} [Field K] (A : Finset (Fin n)) :
    Ideal (MvPolynomial (Fin n) K) :=
  Ideal.span ((MvPolynomial.X : Fin n → MvPolynomial (Fin n) K) '' (A : Set (Fin n)))

noncomputable def associatedPrimeSet {n : Nat} {K : Type*} [Field K]
    (I : Ideal (MvPolynomial (Fin n) K)) : Set (Ideal (MvPolynomial (Fin n) K)) :=
  { P | P.IsPrime ∧ ∃ a : MvPolynomial (Fin n) K, a ∉ I ∧ ∀ b : MvPolynomial (Fin n) K, b * a ∈ I ↔ b ∈ P }

def isTransversalPolymatroidalIdeal {n : Nat} {K : Type*} [Field K]
    (I : Ideal (MvPolynomial (Fin n) K)) : Prop :=
  ∃ (r : Nat) (F : Fin r → Finset (Fin n)),
    0 < r ∧ (∀ i : Fin r, F i ≠ ∅) ∧ I = ∏ i : Fin r, monomialPrimeIdeal (F i)

def claim_1 : Prop :=
  ∀ (n : Nat) (K : Type*) [Field K] (Fam : Set (Finset (Fin n))),
    (∅ : Finset (Fin n)) ∉ Fam →
    (∀ A : Finset (Fin n), A ∈ Fam → ∀ B : Finset (Fin n), B ∈ Fam →
      A ∩ B ≠ ∅ → A ∪ B ∈ Fam) →
    ((∃ I : Ideal (MvPolynomial (Fin n) K),
        isTransversalPolymatroidalIdeal I ∧
        associatedPrimeSet I =
          { P | ∃ A : Finset (Fin n), A ∈ Fam ∧ P = monomialPrimeIdeal A }) ∧
     (∀ I : Ideal (MvPolynomial (Fin n) K),
        isTransversalPolymatroidalIdeal I →
        ∀ A : Finset (Fin n), ∀ B : Finset (Fin n),
          monomialPrimeIdeal A ∈ associatedPrimeSet I →
          monomialPrimeIdeal B ∈ associatedPrimeSet I →
          A ∩ B ≠ ∅ → monomialPrimeIdeal (A ∪ B) ∈ associatedPrimeSet I))

end Audit.A1673s9
