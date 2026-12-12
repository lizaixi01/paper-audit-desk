import Mathlib

set_option autoImplicit false

namespace Audit.A2185s9

noncomputable def monomialPrimeIdeal (n : ℕ) (K : Type) [Field K] (A : Finset (Fin n)) :
    Ideal (MvPolynomial (Fin n) K) :=
  Ideal.span {x | ∃ i ∈ A, x = MvPolynomial.X i}

noncomputable def IsTransversalPolymatroidalIdeal (n : ℕ) (K : Type) [Field K]
    (I : Ideal (MvPolynomial (Fin n) K)) : Prop :=
  ∃ r : ℕ, ∃ F : Fin r → Finset (Fin n),
    1 ≤ r ∧ (∀ i, F i ≠ ∅) ∧
    I = ∏ i, monomialPrimeIdeal n K (F i)

noncomputable def IsAssociatedPrimeIdeal (n : ℕ) (K : Type) [Field K]
    (I : Ideal (MvPolynomial (Fin n) K))
    (P : Ideal (MvPolynomial (Fin n) K)) : Prop :=
  P.IsPrime ∧ ∃ a : MvPolynomial (Fin n) K, a ∉ I ∧
    ∀ r : MvPolynomial (Fin n) K, r ∈ P ↔ r * a ∈ I

noncomputable def claim_1 : Prop :=
  ∀ (n : ℕ) (K : Type) [Field K] (Fam : Set (Finset (Fin n))),
    ∅ ∉ Fam →
    (∀ A ∈ Fam, ∀ B ∈ Fam, A ∩ B ≠ ∅ → A ∪ B ∈ Fam) →
    (∃ I : Ideal (MvPolynomial (Fin n) K),
      IsTransversalPolymatroidalIdeal n K I ∧
      ∀ P : Ideal (MvPolynomial (Fin n) K),
        IsAssociatedPrimeIdeal n K I P ↔
          ∃ A ∈ Fam, P = monomialPrimeIdeal n K A) ∧
    (∀ I : Ideal (MvPolynomial (Fin n) K),
      IsTransversalPolymatroidalIdeal n K I →
      ∀ A : Finset (Fin n), ∀ B : Finset (Fin n),
        IsAssociatedPrimeIdeal n K I (monomialPrimeIdeal n K A) →
        IsAssociatedPrimeIdeal n K I (monomialPrimeIdeal n K B) →
        A ∩ B ≠ ∅ →
        IsAssociatedPrimeIdeal n K I (monomialPrimeIdeal n K (A ∪ B)))

end Audit.A2185s9
