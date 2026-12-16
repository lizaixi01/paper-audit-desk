import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Audit.A2185s9

noncomputable def monomialPrime (K : Type*) [Field K] (n : ℕ) (F : Set (Fin n)) :
    Ideal (MvPolynomial (Fin n) K) :=
  Ideal.span {MvPolynomial.X i | i ∈ F}

noncomputable def transversalPolymatroidalIdeal (K : Type*) [Field K] (n : ℕ)
    (I : Ideal (MvPolynomial (Fin n) K)) : Prop :=
  ∃ (r : ℕ) (F : Fin r → Set (Fin n)),
    1 ≤ r ∧ (∀ i, F i ≠ ∅) ∧
      I = Finset.univ.prod (fun i => monomialPrime K n (F i))

noncomputable def associatedPrimes (K : Type*) [Field K] (n : ℕ)
    (I : Ideal (MvPolynomial (Fin n) K)) :
    Set (Ideal (MvPolynomial (Fin n) K)) :=
  {P | P.IsPrime ∧ ∃ x : MvPolynomial (Fin n) K ⧸ I,
    ∀ r : MvPolynomial (Fin n) K, r ∈ P ↔ r • x = 0}

def claim_1 : Prop :=
  ∀ (K : Type*) [Field K] (n : ℕ) (MF : Set (Set (Fin n))),
    (∅ : Set (Fin n)) ∉ MF →
    (∀ A B : Set (Fin n), A ∈ MF → B ∈ MF → A ∩ B ≠ ∅ → A ∪ B ∈ MF) →
    ((∃ I : Ideal (MvPolynomial (Fin n) K),
        transversalPolymatroidalIdeal K n I ∧
          associatedPrimes K n I = monomialPrime K n '' MF) ∧
      (∀ I : Ideal (MvPolynomial (Fin n) K),
        transversalPolymatroidalIdeal K n I →
        ∀ A B : Set (Fin n),
          monomialPrime K n A ∈ associatedPrimes K n I →
          monomialPrime K n B ∈ associatedPrimes K n I →
          A ∩ B ≠ ∅ →
          monomialPrime K n (A ∪ B) ∈ associatedPrimes K n I))

end Audit.A2185s9
